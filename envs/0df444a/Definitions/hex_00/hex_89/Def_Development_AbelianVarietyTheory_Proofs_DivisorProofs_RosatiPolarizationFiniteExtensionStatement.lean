-- Prove2me | Definitions.hex_00.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiPolarizationFiniteExtensionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiPolarizationFiniteExtensionStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:53:34.749504+00:00
-- url     : https://prove2.me/theorems/00891dea-697d-551b-b3ae-14b5b24b9acf
-- title:
--   Rosati Polarization Finite Extension Statement
-- statement:
--   Definitions and structural lemmas for Rosati Polarization Finite Extension Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RosatiPolarizationFiniteExtensionStatement.lean

import Mathlib
import Definitions.hex_da.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiPolarizationFiniteExtension
import Mathlib
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKerTorusExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.NeronCurve GlobalTheory.SS GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TorusPart


