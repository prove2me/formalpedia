-- Prove2me | Definitions.hex_49.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackCoverGenericPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackCoverGenericPoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:15:36.416961+00:00
-- url     : https://prove2.me/theorems/49f490ef-b765-593b-b8a3-e189aefbfb2d
-- title:
--   Pullback Cover Generic Point
-- statement:
--   Definitions and structural lemmas for Pullback Cover Generic Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackCoverGenericPoint.lean

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRegularCoverOfAlterationStatement
import Definitions.hex_55.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFlag
import Definitions.hex_ec.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecTensorPreimmersionStatement
import Definitions.hex_f3.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFieldOfUniquePrimeStalkStatement
import Definitions.hex_98.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointPullbackResidueFieldStatement
import Definitions.hex_b3.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeFstEqFinrankStatement
import Definitions.hex_ae.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankTensorResidueDegreeStatement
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
namespace GlobalTheory.GenericBaseChange
end GlobalTheory.GenericBaseChange


