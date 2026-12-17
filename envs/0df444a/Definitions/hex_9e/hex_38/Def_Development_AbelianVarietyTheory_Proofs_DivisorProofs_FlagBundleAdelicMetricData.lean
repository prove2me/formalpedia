-- Prove2me | Definitions.hex_9e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleAdelicMetricData
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleAdelicMetricData
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:32:25.336399+00:00
-- url     : https://prove2.me/theorems/9e386314-9026-5a86-b622-9e044af8d4d9
-- title:
--   Flag Bundle Adelic Metric Data
-- statement:
--   Definitions and structural lemmas for Flag Bundle Adelic Metric Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleAdelicMetricData.lean

import Mathlib
import Definitions.hex_3e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagInduces
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_e1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackIdFlagPieceIsoStatement
import Definitions.hex_0d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPiecePullbackCompIsoStatement
import Definitions.hex_6f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPullbackPieceIsoFactorStatement
import Definitions.hex_62.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalArithModelGenericPointMapStatement
import Definitions.hex_4e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedMetricOfIsometricStatement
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
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FlagTransport
end GlobalTheory.FlagTransport
namespace GlobalTheory.FlagInd
end GlobalTheory.FlagInd
end


