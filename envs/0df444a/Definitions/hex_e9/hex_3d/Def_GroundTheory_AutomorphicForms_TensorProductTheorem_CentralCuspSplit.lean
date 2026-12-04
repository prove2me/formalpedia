-- Prove2me | Definitions.hex_e9.hex_3d.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCuspSplit
-- name    : GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCuspSplit
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T09:30:27.185057+00:00
-- url     : https://prove2.me/theorems/e93d2027-2442-5e44-9b81-1bc85cb65a0e
-- title:
--   Central Cusp Split
-- statement:
--   Definitions and structural lemmas for Central Cusp Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CentralCuspSplit.lean

import Mathlib
import Definitions.hex_52.hex_e7.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCusp
import Definitions.hex_5f.hex_86.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_PeterssonComplement
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Definitions.hex_7b.hex_9a.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspCentral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GroundTheory.Automorphic
namespace AutomorphicForm
open NumberField MeasureTheory Filter Topology CuspidalSpectrum Polynomial UnitaryAdmissible
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
section Relative
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]
def orthRel (ι : M →ₗ[ℂ] H) (Vc U : Submodule ℂ M) : Submodule ℂ M where
  carrier := {v | v ∈ Vc ∧ ∀ u ∈ U, inner ℂ (ι u) (ι v) = 0}
  zero_mem' := ⟨Vc.zero_mem, fun u _ => by rw [map_zero, inner_zero_right]⟩
  add_mem' {v w} hv hw := ⟨Vc.add_mem hv.1 hw.1, fun u hu => by
    rw [map_add, inner_add_right, hv.2 u hu, hw.2 u hu, add_zero]⟩
  smul_mem' c v hv := ⟨Vc.smul_mem c hv.1, fun u hu => by
    rw [map_smul, inner_smul_right, hv.2 u hu, mul_zero]⟩
end Relative
end AutomorphicForm
end GroundTheory.Automorphic


