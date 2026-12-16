-- Prove2me | solution 1 for MayersQKD.ratio_bound
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T02:11:53.139659+00:00
-- url     : https://prove2.me/submissions/2b1a7a70-9239-4432-b49c-5391ac1a1fdc

import Mathlib
import Definitions.hex_7f.hex_b7.Def_MayersQKD_Attack
import Definitions.hex_b5.hex_02.Def_MayersQKD_testEffect
import Theorems.hex_09.hex_3d.Thm_MayersQKD_sampling_bound
import Theorems.hex_a0.hex_7e.Thm_MayersQKD_trace_formulas

open MayersQKD MayersBC Classical
open scoped ComplexConjugate
variable {n r m : ℕ}
private lemma orthoBit (t : Bool) (a b : ZMod 2) :
    ∑ x, bb84Amp t b x * conj (bb84Amp t a x) = if a = b then (1:ℂ) else 0 := by
  rw [← (ZMod.finEquiv 2).toEquiv.sum_comp, Fin.sum_univ_two]
  have z : (ZMod.finEquiv 2).toEquiv 0 = 0 := rfl
  have o : (ZMod.finEquiv 2).toEquiv 1 = 1 := rfl
  rw [z,o]
  have sq : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have nz : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  have bit (i : ZMod 2) : i = 0 ∨ i = 1 := by revert i; decide
  rcases bit a with rfl|rfl <;> rcases bit b with rfl|rfl <;> cases t <;>
    simp [bb84Amp] <;> field_simp <;> ring_nf <;> norm_num [sq, show (1 : ZMod 2).val = 1 by rfl]

variable {N : ℕ}

private lemma orthoState (θ : Bases N) (a b : Bits N) :
    inner ℂ (bb84State θ a) (bb84State θ b) = if a = b then (1:ℂ) else 0 := by
  rw [PiLp.inner_apply]
  change ∑ x : Bits N, (∏ i, bb84Amp (θ i) (b i) (x i)) *
    conj (∏ i, bb84Amp (θ i) (a i) (x i)) = _
  simp only [map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => bb84Amp (θ i) (b i) x * conj (bb84Amp (θ i) (a i) x))]
  simp_rw [orthoBit]
  rw [Finset.prod_ite_zero]
  simp [funext_iff]

private lemma diagonal (φ : Bases n) (a w : Bits n) (E : Finset (Fin n)) (τ : ℝ) (j : Bool) :
    proj j φ w E τ (bb84State φ a) =
      if ((posDist E a w : ℝ) ≤ τ ↔ j = true) then bb84State φ a else 0 := by
  let K := Lsub j φ w E τ
  change K.starProjection _ = _
  have iff : ((posDist E a w : ℝ) ≤ τ ↔ j = true) ↔
      (if j then (posDist E a w : ℝ) ≤ τ else τ < (posDist E a w : ℝ)) := by
    cases j <;> simp
  split
  · next h =>
      have hm : bb84State φ a ∈ K := Submodule.subset_span ⟨a,rfl,iff.mp h⟩
      exact Submodule.starProjection_eq_self_iff.mpr hm
  next h =>
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K.zero_mem)
    intro x hx
    rw [sub_zero]
    unfold K Lsub at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b,rfl,hb⟩ := hx
      rw [orthoState,if_neg (show a ≠ b from fun he => h (iff.mpr (he.symm ▸ hb)))]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right,hx,hy,add_zero]
    | smul c x _ hx => rw [inner_smul_right,hx,mul_zero]

private noncomputable def projected (A : Attack n r m) (δ ε : ℝ) (s : A.Seed) (c : Bool)
    (θ : Bases n) (R : Finset (Fin n)) (w : Bits n) : ℝ :=
  (1/8:ℝ)^n * ∑ a : Bits n, ‖A.M s w (proj true (A.commit s) w
    (T0 θ (A.commit s) ∩ R) (δ*n) (P0 A ε s w R θ c (bb84State (A.commit s) a)))‖^2

private lemma totalBound (δ ε γ : ℝ) (hδ : 0 ≤ δ) (hδε : δ < ε) (hγ : 0 < γ)
    (h6 : 6*γ ≤ (ε-δ)^2) (A : Attack n r m) (s : A.Seed) (c : Bool) :
    (∑ θ, ∑ R, ∑ w, projected A δ ε s c θ R w) ≤ (2:ℝ)^(-(4*γ*n)) := by
  refine le_trans ?_ (sampling_bound δ ε γ hδ hδε hγ h6 A s c)
  unfold mass
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  apply le_of_eq
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [projected, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [P0,diagonal,alphaWeight,J, Bool.false_eq_true, iff_false]
  by_cases h : (posDist (EcOf A s w R θ c) a w : ℝ) ≤ ε * n
  · simp [h]
  by_cases ht : (posDist (T0 θ (A.commit s) ∩ R) a w : ℝ) ≤ δ*n <;> simp [h,ht,diagonal]

private lemma singleBound (A : Attack n r m) (δ ε : ℝ) (s : A.Seed) (c : Bool)
    (θ : Bases n) (R : Finset (Fin n)) (w : Bits n) :
    outcomeProb A δ s true θ R w * ratioR A δ ε s c true θ R w ≤
      projected A δ ε s c θ R w := by
  obtain ⟨ht,_,hp⟩ := trace_formulas A δ ε s c true θ R w
  unfold ratioR
  rw [ht,hp]
  change outcomeProb A δ s true θ R w *
      ((projected A δ ε s c θ R w : ℂ) / (outcomeProb A δ s true θ R w : ℂ)).re ≤ _
  rw [← Complex.ofReal_div, Complex.ofReal_re]
  by_cases h : outcomeProb A δ s true θ R w = 0
  · rw [h,zero_mul]
    unfold projected
    positivity
  rw [mul_div_cancel₀ _ h]

theorem solution {n r m : ℕ} (δ ε γ : ℝ) (hδ : 0 ≤ δ) (hδε : δ < ε) (hγ : 0 < γ)
    (h6 : 6 * γ ≤ (ε - δ) ^ 2) (A : Attack n r m) (s : A.Seed) (c : Bool)
    (hP : (2 : ℝ) ^ (-(2 * γ * n)) <
      ∑ θ : Bases n, ∑ R : Finset (Fin n), ∑ what : Bits n, outcomeProb A δ s true θ R what) :
    (∑ θ : Bases n, ∑ R : Finset (Fin n), ∑ what : Bits n,
        outcomeProb A δ s true θ R what * ratioR A δ ε s c true θ R what) /
      (∑ θ : Bases n, ∑ R : Finset (Fin n), ∑ what : Bits n, outcomeProb A δ s true θ R what) ≤
    (2 : ℝ) ^ (-(2 * γ * n)) := by
  have hpos : 0 < (2:ℝ)^(-(2*γ*n)) := by positivity
  rw [div_le_iff₀ (hpos.trans hP)]
  refine le_trans (Finset.sum_le_sum fun θ _ => Finset.sum_le_sum fun R _ =>
    Finset.sum_le_sum fun w _ => singleBound A δ ε s c θ R w) ?_
  refine (totalBound δ ε γ hδ hδε hγ h6 A s c).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hP.le hpos.le)
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  exact le_of_eq (congrArg (fun x : ℝ => (2:ℝ)^x) (by ring))
