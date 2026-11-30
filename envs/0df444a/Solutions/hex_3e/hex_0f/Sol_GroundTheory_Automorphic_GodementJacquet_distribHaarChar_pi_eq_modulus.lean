-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.distribHaarChar_pi_eq_modulus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:17:31.930126+00:00
-- url     : https://prove2.me/submissions/cec827b7-a092-4cce-b81d-59199680de6e

import Mathlib
import Definitions.hex_27.hex_06.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedInv
import Definitions.hex_a7.hex_4a.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedChar
import Theorems.hex_ad.hex_3e.Thm_GroundTheory_Automorphic_Measures_distribHaarChar_pi_eq
import Theorems.hex_02.hex_dd.Thm_GroundTheory_LocalField_distribHaarChar_eq_modulus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Measures MeasureTheory
open scoped NNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] (L : (ι → F) ≃ₗ[F] (ι → F)) :
    (distribHaarChar (ι → F) L : ℝ≥0) = LocalField.modulus (LinearEquiv.det L : F) := by
  rw [distribHaarChar_pi_eq, GroundTheory.LocalField.distribHaarChar_eq_modulus]
end GroundTheory.Automorphic.GodementJacquet
