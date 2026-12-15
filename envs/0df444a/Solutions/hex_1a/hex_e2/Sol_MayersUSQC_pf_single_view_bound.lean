-- Prove2me | solution 1 for MayersUSQC.pf_single_view_bound
-- status  : ACCEPTED   (disprove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T18:12:54.638244+00:00
-- url     : https://prove2.me/submissions/ab684ada-1dcb-48de-9df7-41a63188423b

import Mathlib
import Definitions.hex_95.hex_b9.Def_MayersUSQC_Modified
import Definitions.hex_76.hex_37.Def_MayersUSQC_Sampling

open MayersUSQC Matrix
open scoped ComplexOrder

private def params0 : Params := ⟨1,1,1,1,0,0,0⟩
private def rule0 : CodeRule 0 := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩
private def pre0 : ModPre 0 :=
  ⟨Fin.elim0, Fin.elim0, ∅, Fin.elim0, Fin.elim0⟩
private def view0 : ModView 0 rule0 Unit := (⟨pre0,0,0⟩,())
private noncomputable def attack0 : EveBobAttack 0 rule0 Unit where
  M := fun _ _ => 1
  Mh := fun _ _ => 1
  Mh_povm := by
    intro _
    exact ⟨fun _ => Matrix.PosSemidef.one, by simp [Outcome]⟩
  M_psd := fun _ _ => Matrix.PosSemidef.one
  marginal := by intros; simp

private lemma pure0 (g : Fin 0 → ZMod 2) (bt : Fin 0 → Bool) :
    pureState (bb84 g bt) = 1 := by
  ext i j
  rw [Subsingleton.elim i j]
  simp [pureState, Matrix.vecMulVec, bb84]

private lemma proj0 : piZero pre0.toPub.keySet pre0.bt pre0.h
    (dPlus params0 params0.ε pre0.toPub) = 1 := by
  have hd : dPlus params0 params0.ε pre0.toPub = 0 := by
    norm_num [dPlus, Params.pE, params0]
  rw [hd]
  simp [piZero, pure0]

private lemma rho0 : rhoCQMod params0 rule0 view0 = 1 := by
  unfold rhoCQMod
  dsimp only
  simp only [show view0.1.1 = pre0 from rfl, pure0]
  simp [tapePrior, pre0, rule0]
  rw [if_pos (Subsingleton.elim _ _)]
  norm_num

open Classical in
theorem solution : ¬ (∀ (N : ℕ) (P : Params) (_hδ : 0 < P.δ) (_hpT : 0 < P.pT)
    (_hpT1 : P.pT ≤ 1) (_hε : 0 < P.ε) (rule : CodeRule N) {J : Type} [Fintype J]
    (A : EveBobAttack N rule J) (v : ModView N rule J),
    (trace (A.M v.1 v.2 *
        piZero v.1.1.toPub.keySet v.1.1.bt v.1.1.h (dPlus P P.ε v.1.1.toPub) *
        rhoCQMod P rule v *
        piZero v.1.1.toPub.keySet v.1.1.bt v.1.1.h (dPlus P P.ε v.1.1.toPub))).re ≤
    probView (modLaw P rule A) v *
      ((2 : ℝ) ^ (3*N))⁻¹ * (∑ bt : Fin N → Bool, ∑ x : Fin N → ZMod 2,
        ∑ z : Fin N → Bool, ∑ h : Outcome N,
          let D := (detectedSet h).filter (fun i => z i = true)
          let e : D → ZMod 2 := fun i => x i.1 - (h i.1).getD 0
          (expectation (bb84 x bt) (A.Mh bt h)).re *
            (if P.nOmin ≤ Fintype.card D then
              ∑ ℓ : D → Label,
                if (labelErrors e ℓ .inT : ℝ) < P.δ * P.pT * Fintype.card D ∧
                   ¬ ((labelErrors e ℓ .inE : ℝ) < (P.δ + P.ε) * (1-P.pT) * Fintype.card D)
                then labellingProb P.pT (1-P.pT) ℓ else 0
             else 0))) := by
  intro H
  have h := H 0 params0 (by norm_num [params0]) (by norm_num [params0])
    (by norm_num [params0]) (by norm_num [params0]) rule0 attack0 view0
  have hc (D : Finset (Fin 0)) : Fintype.card D = 0 := by
    have he : D = ∅ := Subsingleton.elim _ _
    simp [he]
  have ht (k : ℕ) : ¬ ((k:ℝ) < 0) := not_lt_of_ge (Nat.cast_nonneg _)
  simp only [hc, Nat.cast_zero, mul_zero, ht, false_and, if_false, Finset.sum_const_zero,
    ite_self, rho0, show view0.1.1 = pre0 from rfl, proj0,
    show attack0.M view0.1 view0.2 = 1 from rfl, Matrix.one_mul] at h
  norm_num [Matrix.trace] at h
