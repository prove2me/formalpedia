-- Prove2me | Definitions.hex_dc.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValFCrdResM
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValFCrdResM
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T00:21:48.823248+00:00
-- url     : https://prove2.me/theorems/dc91e68f-b053-5373-a8d8-bde5ccb0b264
-- title:
--   Val FCrd Res M
-- statement:
--   Definitions and structural lemmas for Val FCrd Res M, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValFCrdResM.lean

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_c9.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSectionsFormFrame
import Definitions.hex_3e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameBaseChangeRingHom
import Definitions.hex_b1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitSectionOfLocalValues
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CechPic GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory.Twist (resM resM_resM)
open GlobalTheory.GroupBplus (AffOp Kbar genPt)
open GlobalTheory.OmegaHT (crd ToOpen)
namespace GlobalTheory.ChainPts.SysB.FormRes
attribute [local instance] Over.cartesianMonoidalCategory
end GlobalTheory.ChainPts.SysB.FormRes
end


