-- Prove2me | Definitions.hex_0f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleArithmeticMetricSetup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleArithmeticMetricSetup
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T14:03:13.655482+00:00
-- url     : https://prove2.me/theorems/0f388851-b205-5f4e-bb85-5db4984e4857
-- title:
--   Flag Bundle Arithmetic Metric Setup
-- statement:
--   Definitions and structural lemmas for Flag Bundle Arithmetic Metric Setup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleArithmeticMetricSetup.lean

import Mathlib
import Definitions.hex_2b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingHomOfGeneric
import Definitions.hex_3e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagInduces
import Definitions.hex_0a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLieFrames
import Definitions.hex_d2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieBaseIff
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_88.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticBundleFrameAssignmentStatement
import Definitions.hex_ee.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticBundleHeightLimit
import Definitions.hex_d1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticBundleRankComparisonStatement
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
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar
open scoped Classical
open CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FlagCovCore
end GlobalTheory.FlagCovCore


