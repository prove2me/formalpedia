-- Prove2me | Definitions.hex_81.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleExistsArithmeticVariety
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleExistsArithmeticVariety
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-17T23:21:50.095609+00:00
-- url     : https://prove2.me/theorems/811362c6-dc17-528d-a105-ccc61f2d781d
-- title:
--   Flag Bundle Exists Arithmetic Variety
-- statement:
--   Definitions and structural lemmas for Flag Bundle Exists Arithmetic Variety, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleExistsArithmeticVariety.lean

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRegularCoverOfAlterationStatement
import Definitions.hex_55.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFlag
import Definitions.hex_b6.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularCoversCommonRefinementStatement
import Definitions.hex_19.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundlePullbackCoverIntegralStatement
import Definitions.hex_e9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackCoverGenericPointStatement
import Definitions.hex_42.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleBaseChangeStatement
import Definitions.hex_50.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedMetricPullbackIsometricAltBis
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
namespace GlobalTheory.FlagReduce
end GlobalTheory.FlagReduce


