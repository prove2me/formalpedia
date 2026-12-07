-- Prove2me | Definitions.hex_e0.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerRelationLinearHomsCmSignatureType
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerRelationLinearHomsCmSignatureType
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T11:02:42.019848+00:00
-- url     : https://prove2.me/theorems/e0a46c78-f265-583e-8511-79496e917f78
-- title:
--   Exists Integer Relation Linear Homs Cm Signature Type
-- statement:
--   Definitions and structural lemmas for Exists Integer Relation Linear Homs Cm Signature Type, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegerRelationLinearHomsCmSignatureType.lean

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_1e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilPairingEqCmIntegerOfPureType
import Definitions.hex_cd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsHomFamilyOfPureTypeComplexTriple
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory GlobalTheory.CM
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.CM.PureHom
open PureTriple
end GlobalTheory.CM.PureHom
end


