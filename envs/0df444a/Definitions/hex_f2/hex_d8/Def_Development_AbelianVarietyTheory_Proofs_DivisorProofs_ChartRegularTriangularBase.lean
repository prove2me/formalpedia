-- Prove2me | Definitions.hex_f2.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartRegularTriangularBase
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartRegularTriangularBase
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T16:10:55.538802+00:00
-- url     : https://prove2.me/theorems/f2d85ff7-ba57-594d-b0bd-5471e025a900
-- title:
--   Chart Regular Triangular Base
-- statement:
--   Definitions and structural lemmas for Chart Regular Triangular Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartRegularTriangularBase.lean

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_fa.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FnEquivApply
import Definitions.hex_5f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartRegularMinorNormsStatement
import Definitions.hex_8b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorBoundsOnChartOpenStatement
import Definitions.hex_91.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularChartMinorComparisonStatement
import Definitions.hex_ce.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftInverseRegularOfRegularStatement
import Definitions.hex_5b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularChartMinorBoundStatement
import Definitions.hex_d4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularChartMinorEqualityStatement
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularChartMinorLimitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat GlobalTheory.WholeFlag.Glue GlobalTheory.ConstLat.CramerFrame
open scoped Classical
set_option autoImplicit false
namespace GlobalTheory.ConstLat.CramerFrame
end GlobalTheory.ConstLat.CramerFrame


