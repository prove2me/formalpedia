-- Prove2me | solution 1 for MayersUSQC.lemma_6
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T06:01:53.523003+00:00
-- url     : https://prove2.me/submissions/770e81ac-4b2b-4eae-95dd-b4f0468de198
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_95.hex_b9.Def_MayersUSQC_Modified
import Definitions.hex_76.hex_37.Def_MayersUSQC_Sampling
import Theorems.hex_ee.hex_73.Thm_MayersUSQC_lemma_2
import Theorems.hex_d5.hex_33.Thm_MayersUSQC_projected_fictive_bound

open MayersUSQC Matrix
open scoped ComplexOrder

private lemma unitBB {N : ℕ} (x : Fin N → ZMod 2) (bt : Fin N → Bool) :
    star (bb84 x bt) ⬝ᵥ bb84 x bt = 1 := by
  have hu (b : ZMod 2) (a : Bool) :
      ∑ y, star (qubitState b a y) * qubitState b a y = 1 := by
    rw [← Equiv.sum_comp (ZMod.finEquiv 2).toEquiv _, Fin.sum_univ_two]
    have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
    have h0 : (ZMod.finEquiv 2).toEquiv 0 = 0 := rfl
    have h1 : (ZMod.finEquiv 2).toEquiv 1 = 1 := rfl
    rw [h0,h1]
    have h : b = 0 ∨ b = 1 := by revert b; decide
    rcases h with rfl | rfl <;> cases a <;> simp [qubitState] <;>
      field_simp <;> ring_nf <;> simp [hs]
  unfold dotProduct bb84
  simp only [Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i y => star (qubitState (x i) (bt i) y) * qubitState (x i) (bt i) y)]
  exact Finset.prod_eq_one fun i _ => hu _ _

private lemma mass {N : ℕ} {rule : CodeRule N} {J : Type} [Fintype J]
    (A : EveBobAttack N rule J) (bt : Fin N → Bool) (x : Fin N → ZMod 2) :
    ∑ h, (expectation (bb84 x bt) (A.Mh bt h)).re = 1 := by
  unfold expectation
  rw [← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, (A.Mh_povm bt).2,
    Matrix.one_mulVec, unitBB, Complex.one_re]

private lemma sample (P : Params) (hδ : 0 < P.δ) (hpT : 0 < P.pT)
    (hpT1 : P.pT ≤ 1) (hε : 0 < P.ε) {D : Type} [Fintype D] [DecidableEq D]
    (e : D → ZMod 2) :
    (if P.nOmin ≤ Fintype.card D then
      ∑ ℓ : D → Label,
        if (labelErrors e ℓ .inT : ℝ) < P.δ * P.pT * Fintype.card D ∧
           ¬ ((labelErrors e ℓ .inE : ℝ) < (P.δ + P.ε) * (1-P.pT) * Fintype.card D)
        then labellingProb P.pT (1-P.pT) ℓ else 0
     else 0) ≤ fictiveMu P.δ P.pT (1-P.pT) P.ε P.nOmin := by
  split
  · rename_i h
    refine (lemma_2 e P.pT (1-P.pT) P.δ P.ε hpT.le (sub_nonneg.mpr hpT1)
      (by linarith) hε).trans ?_
    apply Real.exp_le_exp.mpr
    refine add_le_add ?_ le_rfl
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast h)
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (le_min (sq_nonneg _) (sq_nonneg _))) (by positivity))
  · exact (Real.exp_pos _).le

private lemma eventSum {V : Type} [Fintype V] {m : V → ℕ}
    (p : KeyView V m → ℝ) (E : V → Prop) [DecidablePred E] :
    probEvent p (fun x => E x.1) = ∑ v, if E v then probView p v else 0 := by
  classical
  unfold probEvent
  rw [tsum_fintype, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : E v <;> simp [h, probView]

private lemma finitePre (N : ℕ) : Finite (ModPre N) := by
  apply Finite.of_injective (fun q : ModPre N => (q.bt, q.a, q.R, q.h, q.gEbar))
  rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩
  simp

theorem solution (N : ℕ) (P : Params) (hδ : 0 < P.δ) (hpT : 0 < P.pT) (hpT1 : P.pT ≤ 1)
    (hε : 0 < P.ε) (rule : CodeRule N) {J : Type} [Fintype J] (A : EveBobAttack N rule J) :
    let γ := Real.sqrt (fictiveMu P.δ P.pT (1 - P.pT) P.ε P.nOmin)
    probEvent (modLaw P rule A) (fun x =>
        PT P x.1.1.1.toPub ∧ P.nOmin ≤ x.1.1.1.toPub.nOmega ∧
          ¬ SmallSphere P rule A γ (dPlus P P.ε x.1.1.1.toPub) x.1) ≤ γ := by
  classical
  let : Fintype (ModPre N) := @Fintype.ofFinite _ (finitePre N)
  let μ := fictiveMu P.δ P.pT (1-P.pT) P.ε P.nOmin
  have hm : 0 < μ := Real.exp_pos _
  let γ := Real.sqrt μ
  have hg : 0 < γ := Real.sqrt_pos.mpr hm
  let p := modLaw P rule A
  let bad := fun v : ModView N rule J => PT P v.1.1.toPub ∧
    P.nOmin ≤ v.1.1.toPub.nOmega ∧ ¬ SmallSphere P rule A γ (dPlus P P.ε v.1.1.toPub) v
  let S := Finset.univ.filter fun v => bad v ∧ 0 < probView p v
  have hs (v) (h : v ∈ S) : 0 < probView p v ∧ PT P v.1.1.toPub ∧
      P.nOmin ≤ v.1.1.toPub.nOmega := by
    obtain ⟨hv,hp⟩ := (Finset.mem_filter.mp h).2
    exact ⟨hp,hv.1,hv.2.1⟩
  have ht := projected_fictive_bound N P hδ hpT hpT1 hε rule A S hs
  change probEvent p (fun x => bad x.1) ≤ γ
  rw [eventSum p bad]
  apply le_of_mul_le_mul_left _ hg
  rw [show γ * γ = μ by exact Real.mul_self_sqrt hm.le]
  refine le_trans (b := γ * ∑ v ∈ S, probView p v) ?_ (le_trans ?_ (ht.trans ?_))
  · apply mul_le_mul_of_nonneg_left _ hg.le
    unfold S
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro v _
    by_cases h : bad v
    · by_cases hp : 0 < probView p v
      · simp [h,hp]
      · simpa [h,hp] using le_of_not_gt hp
    · simp [h]
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v hv
    exact (lt_of_not_ge (Finset.mem_filter.mp hv).2.1.2.2).le
  · rw [inv_mul_le_iff₀ (by positivity : (0:ℝ) < 2^(3*N))]
    refine le_trans (b := ∑ _bt : Fin N → Bool, ∑ _x : Fin N → ZMod 2,
      ∑ _z : Fin N → Bool, μ) ?_ ?_
    · refine Finset.sum_le_sum fun bt _ => Finset.sum_le_sum fun x _ =>
        Finset.sum_le_sum fun z _ => ?_
      have he : μ = (∑ h, (expectation (bb84 x bt) (A.Mh bt h)).re) * μ := by
        rw [mass, one_mul]
      conv_rhs => rw [he, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro h _
      apply mul_le_mul_of_nonneg_left (sample P hδ hpT hpT1 hε _)
      exact ((A.Mh_povm bt).1 h |>.dotProduct_mulVec_nonneg (bb84 x bt)).1
    · simp [ZMod.card, show (3:ℕ)*N = N+N+N by omega, pow_add, mul_assoc]
