-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.localField_modulus_eq_modulus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:22:51.776979+00:00
-- url     : https://prove2.me/submissions/e0960aae-c5ed-419e-a4ad-a62380a22c1a

import Mathlib
import Definitions.hex_27.hex_06.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedInv
import Definitions.hex_a7.hex_4a.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedChar
import Theorems.hex_07.hex_f1.Thm_GroundTheory_Automorphic_Measures_modulus_units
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
theorem _root_.solution {x : F} (hx : x ≠ 0) :
    LocalField.modulus x = Measures.modulus x := by
  rw [show x = ((Units.mk0 x hx : Fˣ) : F) from rfl, Measures.modulus_units,
    GroundTheory.LocalField.distribHaarChar_eq_modulus]
end GroundTheory.Automorphic.GodementJacquet
