-- Prove2me | Definitions.hex_61.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTensSpanOfKilled
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTensSpanOfKilled
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:36:35.615244+00:00
-- url     : https://prove2.me/theorems/6182d955-2093-5160-9c76-cc79cd7575e5
-- title:
--   Mem Tens Span Of Killed
-- statement:
--   Definitions and structural lemmas for Mem Tens Span Of Killed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemTensSpanOfKilled.lean

import Mathlib
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelReal
import Definitions.hex_a6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPartTensorSpan
import Definitions.hex_be.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentInvariant
import Definitions.hex_27.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarmonicHighestWeight
import Definitions.hex_2c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirLtAddRoot
import Definitions.hex_19.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonIrreducibleQuotient
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Definitions.hex_00.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicHomogeneousOfKType
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Definitions.hex_d4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStable
import Theorems.hex_00.hex_30.Thm_GlobalTheory_CCRFock_atPl_add
import Theorems.hex_44.hex_1c.Thm_GlobalTheory_CCRFock_atPl_smul
import Theorems.hex_57.hex_73.Thm_GlobalTheory_RealLift_Main_atPl_add
import Theorems.hex_88.hex_36.Thm_GlobalTheory_RealLift_Main_atPl_smul
import Theorems.hex_d5.hex_2e.Thm_GlobalTheory_TensIrr_atPl_add
import Theorems.hex_0b.hex_0a.Thm_GlobalTheory_TensIrr_atPl_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.RealLift GlobalTheory.KFixIrr GlobalTheory.FockAlg
namespace GlobalTheory.DegKeep
section Lift
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
end Lift
section Tensor
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} [AddCommGroup V] [Module ℂ V]
def actAt {p q : ℕ} (a : Mat p q →ₗ[ℂ] Module.End ℂ V) (w : ι) : Mat p q →ₗ[ℂ] Module.End ℂ (⨂[ℂ] _ : ι, V) where
  toFun Z := atPl (V := fun _ : ι => V) w (a Z)
  map_add' Z Z' := by rw [map_add, GlobalTheory.RealLift.Main.atPl_add]
  map_smul' c Z := by rw [map_smul, GlobalTheory.RealLift.Main.atPl_smul]; rfl
def intersection_update_fsHerm_neg_one (f : ι → V) (w : ι) : V →ₗ[ℂ] ⨂[ℂ] _ : ι, V := (PiTensorProduct.tprod ℂ (s := fun _ : ι => V)).toLinearMap f w
end Tensor
section Fock
open MvPolynomial
variable {P Q R S : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {Z : Type} [AddCommGroup Z] [Module ℂ Z]
end Fock
end GlobalTheory.DegKeep
end


