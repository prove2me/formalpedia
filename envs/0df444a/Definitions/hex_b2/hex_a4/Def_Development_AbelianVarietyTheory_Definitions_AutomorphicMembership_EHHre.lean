-- Prove2me | Definitions.hex_b2.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EHHre
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EHHre
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T02:11:35.985604+00:00
-- url     : https://prove2.me/theorems/b2a4e9be-7dff-5f26-a30d-fc56360f345b
-- title:
--   EHHre
-- statement:
--   Definitions and structural lemmas for EHHre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EHHre.lean

import Mathlib
import Definitions.hex_99.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RedivisionStructureEq
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Mem.SRe
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict Formalism.L2.Forms Formalism.L2.SG.TermOp Formalism.L2.SG.Full
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (Z : New D)
set_option maxHeartbeats 4000000 in

def reTR {X : HidaSetting D} (T : TypedRed X) : TypedRed (reX Z X) := { T with }
set_option maxHeartbeats 4000000 in

def reCS {X : HidaSetting D} {u : D.what₂.Word} {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)} (c : ColSys X u what₂) :
    ColSys (reX Z X) u what₂ := { c with }
set_option maxHeartbeats 4000000 in

def eHHre (X : HidaSetting D) : HHX X ≃ₗᵢ[ℂ] HHX (reX Z X) := LinearIsometryEquiv.refl ℂ (HHX X)
end GlobalTheory.Mem.SRe
end


