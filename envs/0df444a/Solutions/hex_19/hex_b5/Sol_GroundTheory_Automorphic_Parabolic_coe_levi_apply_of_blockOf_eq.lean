-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.coe_levi_apply_of_blockOf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:18:46.461275+00:00
-- url     : https://prove2.me/submissions/eaccee8a-2f0c-4bf8-b0be-56f78f659bc2

import Mathlib
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_2f.hex_e1.Def_GroundTheory_AutomorphicForms_CuspidalSplitting
import Definitions.hex_8f.hex_72.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviBlock
import Theorems.hex_b8.hex_40.Thm_GroundTheory_Automorphic_Parabolic_leviEquivPi_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {δ : Fin n → ℕ}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (x : levi F n δ) {i j : Fin n}
    (hij : blockOf δ j = blockOf δ i) :
    ((x : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j =
      ((leviEquivPi F δ x (blockOf δ i) : GL (Fin (blockSize δ (blockOf δ i))) F) :
        Matrix _ _ F) ((fiberFin δ (blockOf δ i)).symm ⟨i, rfl⟩)
          ((fiberFin δ (blockOf δ i)).symm ⟨j, hij⟩) := by
  rw [leviEquivPi_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
end GroundTheory.Automorphic.Parabolic
