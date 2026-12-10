-- Prove2me | Definitions.hex_63.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearSectionValueAbelianPowerStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearSectionValueAbelianPowerStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T06:13:51.924829+00:00
-- url     : https://prove2.me/theorems/63587739-3d72-583a-b716-51fb0c086443
-- title:
--   Exists Linear Section Value Abelian Power Statement
-- statement:
--   Definitions and structural lemmas for Exists Linear Section Value Abelian Power Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearSectionValueAbelianPowerStatement.lean

import Mathlib
import Definitions.hex_34.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearSectionValueAbelianPower
import Definitions.hex_95.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KeyPBIff
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_bc.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PsiScal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU


