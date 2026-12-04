-- Prove2me | Definitions.hex_b0.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelDimGeomConnectedDescendFieldExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelDimGeomConnectedDescendFieldExtension
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T18:19:15.878808+00:00
-- url     : https://prove2.me/theorems/b0293489-fc5d-579f-8645-20dea4a57de8
-- title:
--   Smooth Of Rel Dim Geom Connected Descend Field Extension
-- statement:
--   Definitions and structural lemmas for Smooth Of Rel Dim Geom Connected Descend Field Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothOfRelDimGeomConnectedDescendFieldExtension.lean

import Mathlib
import Definitions.hex_b5.hex_76.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__KawamataViehweg_a8796e91b38fe205
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_d1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianSchemeDescentSmoothDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CechPic GlobalTheory.QCoh
namespace GlobalTheory.FieldDescentSm
end GlobalTheory.FieldDescentSm


