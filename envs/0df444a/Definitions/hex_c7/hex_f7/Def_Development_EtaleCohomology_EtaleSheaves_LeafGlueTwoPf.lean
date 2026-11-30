-- Prove2me | Definitions.hex_c7.hex_f7.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueTwoPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafGlueTwoPf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T20:06:06.893639+00:00
-- url     : https://prove2.me/theorems/c7f746e8-1267-453c-b438-c7408341d24b
-- title:
--   Leaf Glue Two Pf
-- statement:
--   Definitions and structural lemmas for Leaf Glue Two Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueTwoPf.lean

import Definitions.hex_74.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_LeafObjGluePf
import Definitions.hex_0f.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GlueModelsOverSubfield
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendFPPf
  LateralTheory.E.LeafObjFPPf LateralTheory.E.LeafObjGluePf GlobalTheory.GlueModels
namespace LateralTheory.E.LeafGlueTwoPf
def LeafPushoutFP : Prop := ∀ {DW DU DV S : Scheme.{0}} (φU : DW ⟶ DU) (φV : DW ⟶ DV) [IsOpenImmersion φU]
    [IsOpenImmersion φV] (qU : DU ⟶ S) (qV : DV ⟶ S) (h : φU ≫ qU = φV ≫ qV), IsAffine S →
    FP qU → FP qV → FP (φU ≫ qU) → FP (pushout.desc qU qV h)
end LateralTheory.E.LeafGlueTwoPf
end


