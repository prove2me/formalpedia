-- Prove2me | Definitions.hex_73.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNhdThetaMapOnNormalCharZeroAffineStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNhdThetaMapOnNormalCharZeroAffineStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:40:02.444542+00:00
-- url     : https://prove2.me/theorems/736acd5d-8446-5766-92a5-b603b22dfaa8
-- title:
--   Exists Nhd Theta Map On Normal Char Zero Affine Statement
-- statement:
--   Definitions and structural lemmas for Exists Nhd Theta Map On Normal Char Zero Affine Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNhdThetaMapOnNormalCharZeroAffineStatement.lean

import Mathlib
import Definitions.hex_bf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNhdThetaMapOnNormalCharZeroAffine
import Mathlib
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_6b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasicOpenGeneratingSectionAllFibresStatement
import Definitions.hex_3b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaMapAffineNormalBaseUniversalGeneratorStatement
import Definitions.hex_86.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueProjectiveSpaceMapsOfAgreeGeometricPointsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


