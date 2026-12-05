-- Prove2me | solution 1 for GlobalTheory.SteepMult.TLie.isKLieAct_tAct
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:34:37.490029+00:00
-- url     : https://prove2.me/submissions/61fcf155-65ff-4993-8870-5a5f60c881f3

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_6c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorActionIsLieAction
import Theorems.hex_e5.hex_89.Thm_GlobalTheory_SteepMult_TLie_factorOp_comm_of_ne
import Theorems.hex_b4.hex_39.Thm_GlobalTheory_SteepMult_TLie_factorOp_commutator
import Theorems.hex_8a.hex_c9.Thm_GlobalTheory_SteepMult_TLie_ptOp_comm_factorOp
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_SteepMult_TLie_tAct_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.TLie
variable {R S : ℕ}
variable {W : Type} [AddCommGroup W] [Module ℂ W]
theorem solution (R S k : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W]
    (actW : Mat R S →ₗ[ℂ] Module.End ℂ W) (h : IsKLieAct actW) : IsKLieAct (tAct k actW) := by
  intro Y Z hY hZ
  have hp : (ptOp k (actW (Y * Z - Z * Y)) : Module.End ℂ ((Fin k → NC R S) → W)) =
      ptOp k (actW Y) * ptOp k (actW Z) - ptOp k (actW Z) * ptOp k (actW Y) := by
    rw [h Y Z hY hZ]
    refine LinearMap.ext fun Ψ => funext fun g => ?_
    simp [ptOp]
  have hs : (∑ i, factorOp k i (Y * Z - Z * Y) : Module.End ℂ ((Fin k → NC R S) → W)) =
      (∑ i, factorOp k i Y) * (∑ i, factorOp k i Z) - (∑ i, factorOp k i Z) * (∑ i, factorOp k i Y) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum,
      Finset.sum_comm (f := fun i j => (factorOp k i Z * factorOp k j Y :
        Module.End ℂ ((Fin k → NC R S) → W))), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i, factorOp_commutator k i hY hZ]
    · intro j _ hj
      rw [factorOp_comm_of_ne k hj.symm, sub_self]
    · simp
  have hc : ∀ (A : Module.End ℂ W) (X : Mat R S),
      (ptOp k A * (∑ i, factorOp k i X) : Module.End ℂ ((Fin k → NC R S) → W)) =
        (∑ i, factorOp k i X) * ptOp k A := by
    intro A X
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => ptOp_comm_factorOp k i A X
  rw [tAct_eq, tAct_eq, tAct_eq, hp, hs]
  simp only [add_mul, mul_add, hc]
  abel
