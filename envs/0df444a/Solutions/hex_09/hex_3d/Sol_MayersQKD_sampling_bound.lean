-- Prove2me | solution 1 for MayersQKD.sampling_bound
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T01:34:30.596079+00:00
-- url     : https://prove2.me/submissions/d3595385-488f-42e9-a695-a3021f726cab

import Mathlib
import Definitions.hex_2a.hex_cc.Def_MayersQKD_condLaw
import Definitions.hex_74.hex_32.Def_MayersQKD_T0
import Definitions.hex_7f.hex_b7.Def_MayersQKD_Attack
import Definitions.hex_1e.hex_5d.Def_MayersQKD_Lsub
import Definitions.hex_b5.hex_02.Def_MayersQKD_testEffect

open MayersQKD MayersBC Classical
open scoped ComplexConjugate

variable {n r m : ℕ}

private def labels (n : ℕ) : (Bases n × Finset (Fin n)) ≃ (Fin n → Bool × Bool) where
  toFun x i := (x.1 i, decide (i ∈ x.2))
  invFun z := (fun i => (z i).1, Finset.univ.filter fun i => (z i).2 = true)
  left_inv := by rintro ⟨a,R⟩; simp
  right_inv := by intro z; funext i; simp

private def score (c t : Bool) (x y : ZMod 2) (p : Bool × Bool) : ℝ :=
  (if (if c then p.1 ≠ t else p.1 = t) ∧ p.2 = false ∧ x ≠ y then 1 else 0) -
  (if p.1 = t ∧ p.2 = true ∧ x ≠ y then 1 else 0)

private lemma oneStep (c t : Bool) (x y : ZMod 2) (d : ℝ) :
    ∑ p, Real.exp (d * score c t x y p) ≤ 4 * Real.exp (d^2 / 2) := by
  have he : 1 ≤ Real.exp (d^2/2) := Real.one_le_exp (by positivity)
  have hc := Real.cosh_le_exp_half_sq d
  rw [Real.cosh_eq] at hc
  rw [Fintype.sum_prod_type]
  by_cases h : x = y
  · simp [score,h]; linarith
  cases c <;> cases t <;> simp [score,h] <;> linarith

private lemma large (A : Attack n r m) (s : A.Seed) (c : Bool)
    (a w : Bits n) (θ : Bases n) (R : Finset (Fin n)) (δ ε : ℝ)
    (h : ¬ J (EcOf A s w R θ c) (ε*n) a w ∧ J (T0 θ (A.commit s) ∩ R) (δ*n) a w) :
    (ε-δ)*n ≤ ∑ i, score c (A.commit s i) (a i) (w i) (labels n (θ,R) i) := by
  let S := if c then T1 θ (A.commit s) else T0 θ (A.commit s)
  have hsub : EcOf A s w R θ c ⊆ S \ R := by
    have hv := A.sel_valid s w R θ
    unfold EcOf
    cases hs : A.sel s w R θ with
    | none => exact Finset.empty_subset _
    | some E =>
      rw [hs] at hv
      change IsValidPair θ (A.commit s) R E.1 E.2 at hv
      cases c
      · exact hv.1
      · exact hv.2.1
  have le : posDist (EcOf A s w R θ c) a w ≤ posDist (S \ R) a w :=
    Finset.card_le_card (Finset.filter_subset_filter _ hsub)
  have eq : ∑ i, score c (A.commit s i) (a i) (w i) (labels n (θ,R) i) =
      (posDist (S \ R) a w : ℝ) - posDist (T0 θ (A.commit s) ∩ R) a w := by
    unfold posDist
    rw [← Finset.sum_boole, ← Finset.sum_boole]
    simp only [score,Finset.sum_sub_distrib]
    congr 1
    · rw [← Finset.sum_filter, ← Finset.sum_filter]
      have hh : (Finset.univ.filter fun i => (if c then (labels n (θ,R) i).1 ≠ A.commit s i
          else (labels n (θ,R) i).1 = A.commit s i) ∧ (labels n (θ,R) i).2 = false ∧ a i ≠ w i) =
          (S \ R).filter fun i => a i ≠ w i := by
        ext i; cases c <;> simp [labels,S,T0,T1,and_assoc]
      rw [hh]
    · rw [← Finset.sum_filter, ← Finset.sum_filter]
      congr 1
      ext i; simp [labels,T0,and_assoc]
  rw [eq]
  unfold J at h
  linarith [show (posDist (EcOf A s w R θ c) a w : ℝ) ≤ posDist (S \ R) a w by exact_mod_cast le,
    lt_of_not_ge h.1,h.2]

private def bad (A : Attack n r m) (s : A.Seed) (c : Bool) (δ ε : ℝ)
    (a w : Bits n) (p : Bases n × Finset (Fin n)) : Prop :=
  ¬ J (EcOf A s w p.2 p.1 c) (ε*n) a w ∧ J (T0 p.1 (A.commit s) ∩ p.2) (δ*n) a w

private lemma countBound (A : Attack n r m) (s : A.Seed) (c : Bool) (a w : Bits n)
    (δ ε γ : ℝ) (hδε : δ < ε) (hγ : 0 < γ) (h6 : 6 * γ ≤ (ε - δ)^2) :
    (∑ p, if bad A s c δ ε a w p then (1:ℝ) else 0) ≤
      4^n * (2:ℝ)^(-(4 * γ * n)) := by
  let d := ε-δ
  have hd : 0 < d := sub_pos.mpr hδε
  let F := fun (i : Fin n) (p : Bool × Bool) =>
    Real.exp (d * score c (A.commit s i) (a i) (w i) p)
  apply le_of_mul_le_mul_right _ (Real.exp_pos (d*(d*n)))
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ p, ∏ i, F i (labels n p i) := by
      apply Finset.sum_le_sum
      intro p _
      unfold F
      rw [← Real.exp_sum, ← Finset.mul_sum]
      split
      · next hp =>
        rw [one_mul]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (large A s c a w p.1 p.2 δ ε hp) hd.le)
      rw [zero_mul]
      exact (Real.exp_pos _).le
    _ = ∏ i, ∑ p, F i p := by
      rw [Fintype.prod_sum]
      exact Equiv.sum_comp (labels n) (fun z => ∏ i, F i (z i))
    _ ≤ ∏ _i : Fin n, 4 * Real.exp (d^2/2) :=
      Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
        (fun i _ => oneStep c (A.commit s i) (a i) (w i) d)
    _ ≤ _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow,
        ← Real.exp_nat_mul, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
        mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hlog : 4 * γ * Real.log 2 ≤ d^2 / 2 := by
        have hx : Real.log 2 ≤ 3/4 := by linarith [Real.log_two_lt_d9]
        unfold d
        nlinarith
      linarith [mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α := ℝ) n)]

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

private lemma measureSum (A : Attack n r m) (s : A.Seed) (a : Bits n) :
    ∑ w, ‖A.M s w (bb84State (A.commit s) a)‖^2 = 1 := by
  let ψ := bb84State (A.commit s) a
  have complete := A.M_complete s
  unfold IsMeasurement at complete
  have he : ∑ w, inner ℂ (A.M s w ψ) (A.M s w ψ) = 1 := by
    simp_rw [← LinearMap.adjoint_inner_right]
    change ∑ w, inner ℂ ψ ((LinearMap.adjoint (A.M s w) ∘ₗ A.M s w) ψ) = _
    rw [← inner_sum, ← LinearMap.sum_apply, complete, LinearMap.id_apply, orthoState, if_pos rfl]
  have hx (x : EuclideanSpace ℂ A.Mem) : (inner ℂ x x).re = ‖x‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  simpa only [Complex.re_sum,hx,Complex.one_re] using congrArg Complex.re he

private def reorder (n : ℕ) : (Bits n × Bits n × (Bases n × Finset (Fin n))) ≃
    (Bases n × Finset (Fin n) × Bits n × Bits n) where
  toFun x := (x.2.2.1,x.2.2.2,x.2.1,x.1)
  invFun x := (x.2.2.2,x.2.2.1,x.1,x.2.1)
  left_inv := by intro; rfl
  right_inv := by intro; rfl

theorem solution {n r m : ℕ} (δ ε γ : ℝ) (_hδ : 0 ≤ δ) (hδε : δ < ε) (hγ : 0 < γ)
    (h6 : 6 * γ ≤ (ε - δ) ^ 2) (A : Attack n r m) (s : A.Seed) (c : Bool) :
    mass (alphaWeight A s) (fun x =>
        ¬ J (EcOf A s x.2.2.1 x.2.1 x.1 c) (ε * n) x.2.2.2 x.2.2.1 ∧
        J (T0 x.1 (A.commit s) ∩ x.2.1) (δ * n) x.2.2.2 x.2.2.1) ≤
      (2 : ℝ) ^ (-(4 * γ * n)) := by
  let B := (2:ℝ)^(-(4 * γ * n))
  let wt := fun a w => (1/8:ℝ)^n * ‖A.M s w (bb84State (A.commit s) a)‖^2
  unfold mass
  rw [Finset.sum_filter, ← Equiv.sum_comp (reorder n), Fintype.sum_prod_type]
  refine le_trans (b := ∑ _a : Bits n, (1/8:ℝ)^n * (4^n * B)) ?_ ?_
  · apply Finset.sum_le_sum
    intro a _
    rw [Fintype.sum_prod_type]
    have hnorm : ∑ w, wt a w = (1/8:ℝ)^n := by
      unfold wt
      rw [← Finset.mul_sum, measureSum, mul_one]
    conv_rhs => rw [← hnorm, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro w _
    have hwt : 0 ≤ wt a w := by unfold wt; positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (countBound A s c a w δ ε γ hδε hγ h6) hwt)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    change (if bad A s c δ ε a w p then wt a w else 0) ≤ _
    split <;> simp
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : (Fintype.card (Bits n) : ℝ) = 2^n := by simp [Bits,ZMod.card]
    rw [hc, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow]
    norm_num [B]
