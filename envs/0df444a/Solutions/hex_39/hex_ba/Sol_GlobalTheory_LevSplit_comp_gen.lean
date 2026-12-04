-- Prove2me | solution 1 for GlobalTheory.LevSplit.comp_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:19:22.525017+00:00
-- url     : https://prove2.me/submissions/f09937c5-fff8-4493-bb3c-1cd61e339bc6

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LevSplit
open Formalism.IndefR.Lev Formalism.L2.DIV
variable {D : D7}
namespace GlobalTheory.LevSplit
theorem _root_.solution {R : Type} [CommRing R] {S : Subring R} {n : ℕ} (H : Submodule S (Fin n → R)) (u : S)
    (hu : (u : R) * u = u) (A B K : Matrix (Fin n) (Fin n) R) (hA : (u : R) • (A - 1) = A - 1)
    (hB : (1 - (u : R)) • (B - 1) = B - 1) (hK : K = A * B ∨ K = B * A) (h : ∀ y ∈ H, K *ᵥ y ∈ H) :
    ∀ y ∈ H, A *ᵥ y ∈ H := by
  have e1 : (u : R) • B = (u : R) • 1 := by
    rw [← sub_eq_zero, ← smul_sub, ← hB, smul_smul, mul_sub, mul_one, hu, sub_self, zero_smul]
  have e2 : (u : R) • K = (u : R) • A := by
    rcases hK with rfl | rfl
    · rw [← Matrix.mul_smul, e1, Matrix.mul_smul, Matrix.mul_one]
    · rw [← Matrix.smul_mul, e1, Matrix.smul_mul, Matrix.one_mul]
  have e3 : A = 1 + (u : R) • (K - 1) := by
    rw [smul_sub, e2, ← smul_sub, hA]; abel
  intro y hy
  rw [e3, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  exact H.add_mem hy (H.smul_mem u (H.sub_mem (h y hy) hy))
end GlobalTheory.LevSplit
