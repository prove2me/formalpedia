-- Prove2me | Definitions.hex_96.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoOfGenericSemiAbelianCompleteDVR
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoOfGenericSemiAbelianCompleteDVR
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:20:21.220052+00:00
-- url     : https://prove2.me/theorems/969b3e0b-b5ba-5fae-949a-8c25dbd844db
-- title:
--   Line Bundle Iso Of Generic Semi Abelian Complete DVR
-- statement:
--   Definitions and structural lemmas for Line Bundle Iso Of Generic Semi Abelian Complete DVR, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleIsoOfGenericSemiAbelianCompleteDVR.lean

import Mathlib
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_87.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LineBundleIsoOfGenericIsoNormalLocalBase
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_e7.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaPointShapePrimitivityNearGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open GlobalTheory
attribute [local instance] Over.cartesianMonoidalCategory
open Classical


