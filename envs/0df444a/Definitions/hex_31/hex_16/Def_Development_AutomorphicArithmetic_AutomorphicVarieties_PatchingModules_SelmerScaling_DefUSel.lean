-- Prove2me | Definitions.hex_31.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_DefUSel
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_DefUSel
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T14:07:21.803977+00:00
-- url     : https://prove2.me/theorems/31167622-f237-5573-9cc2-ba851fd97d0d
-- title:
--   Def USel
-- statement:
--   Definitions and structural lemmas for Def USel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SelmerScaling/DefUSel.lean

import Definitions.hex_ab.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_EpC
import Definitions.hex_99.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_LocLemma
import Definitions.hex_77.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_OddDiag
import Definitions.hex_1a.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_HomBasic
import Definitions.hex_30.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_BndOps
import Mathlib.Algebra.DualNumber
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa
namespace UpperTheory.V.Pa
section SlopeTestRemainingChoices
variable {F R : Type} [CommRing F] [CommRing R] {n : ℕ}
def toDual (a : R →+* F) (d : R →+ F) (hd : ∀ y z, d (y * z) = a y * d z + d y * a z) (h1 : d 1 = 0) :
    R →+* DualNumber F where
  toFun y := TrivSqZeroExt.inl (a y) + TrivSqZeroExt.inr (d y)
  map_one' := by ext <;> simp [h1]
  map_zero' := by ext <;> simp
  map_add' y z := by ext <;> simp
  map_mul' y z := by ext <;> simp [hd, mul_comm]
def evE (F : Type) [CommRing F] {n : ℕ} (p : Fin n → Prop) (b : Prop) :
    Subalgebra F (Matrix (Fin n) (Fin n) (DualNumber F)) where
  carrier := {Z | ∀ i j, (¬ (p i ↔ p j) → (Z i j).fst = 0) ∧ (((p i ↔ p j) ↔ b) → (Z i j).snd = 0)}
  mul_mem' := by
    intro Y Z hY hZ i j
    refine ⟨fun hij => ?_, fun hij => ?_⟩
    · rw [mul_apply, TrivSqZeroExt.fst_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [TrivSqZeroExt.fst_mul]
      by_cases hk : p i ↔ p k
      · rw [(hZ k j).1 (by tauto), mul_zero]
      · rw [(hY i k).1 hk, zero_mul]
    · rw [mul_apply, TrivSqZeroExt.snd_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [DualNumber.snd_mul]
      have e1 : (Y i k).fst * (Z k j).snd = 0 := by
        by_cases hk : p i ↔ p k
        · rw [(hZ k j).2 (by tauto), mul_zero]
        · rw [(hY i k).1 hk, zero_mul]
      have e2 : (Y i k).snd * (Z k j).fst = 0 := by
        by_cases hk : p k ↔ p j
        · rw [(hY i k).2 (by tauto), zero_mul]
        · rw [(hZ k j).1 hk, mul_zero]
      rw [e1, e2, add_zero]
  add_mem' := by
    intro Y Z hY hZ i j
    exact ⟨fun hij => by simp [(hY i j).1 hij, (hZ i j).1 hij], fun hij => by simp [(hY i j).2 hij, (hZ i j).2 hij]⟩
  algebraMap_mem' := by
    intro r i j
    rw [Matrix.algebraMap_matrix_apply]
    refine ⟨fun hij => ?_, fun _ => ?_⟩
    · rw [if_neg (by rintro rfl; exact hij Iff.rfl)]; rfl
    · split_ifs
      · simp [TrivSqZeroExt.algebraMap_eq_inl]
      · rfl
end SlopeTestRemainingChoices
end UpperTheory.V.Pa


