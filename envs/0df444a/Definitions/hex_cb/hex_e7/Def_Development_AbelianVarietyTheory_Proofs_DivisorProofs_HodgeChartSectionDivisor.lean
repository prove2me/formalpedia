-- Prove2me | Definitions.hex_cb.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartSectionDivisor
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartSectionDivisor
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T15:00:51.239997+00:00
-- url     : https://prove2.me/theorems/cbe7be39-457e-5f46-ae9d-d095cbba6d02
-- title:
--   Hodge Chart Section Divisor
-- statement:
--   Definitions and structural lemmas for Hodge Chart Section Divisor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeChartSectionDivisor.lean

import Mathlib
import Definitions.hex_65.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorAtMulTriangular
import Definitions.hex_84.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CramerTriBlockTriangular
import Definitions.hex_19.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameGram
import Definitions.hex_36.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorsTriangularChangeInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open MvPolynomial Formalism.BasicNotions.DV
open GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag
open GlobalTheory.Cartier GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.WholeFlag
open IsDedekindDomain GlobalTheory.WholeFlag.Glue GlobalTheory.WholeFlag.GlueProof
open scoped Matrix
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.WholeFlag.GlueProof.TestPt
end GlobalTheory.WholeFlag.GlueProof.TestPt
namespace GlobalTheory.WholeFlag.GlueProof
end GlobalTheory.WholeFlag.GlueProof
end


