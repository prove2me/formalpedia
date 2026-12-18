-- Prove2me | Definitions.hex_21.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapIdentityFromRegularBase
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapIdentityFromRegularBase
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-17T22:35:07.649115+00:00
-- url     : https://prove2.me/theorems/21ac6633-adf3-53b5-bf50-89f07926ee19
-- title:
--   Swap Identity From Regular Base
-- statement:
--   Definitions and structural lemmas for Swap Identity From Regular Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SwapIdentityFromRegularBase.lean

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfSwap2
import Definitions.hex_25.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcFlag
import Definitions.hex_ce.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedMetricPullbackIsometric
import Definitions.hex_f3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBcFiniteOfIso
import Definitions.hex_20.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFlagModelOfIsIsometry
import Definitions.hex_c1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsometryPullIdComp
import Definitions.hex_0f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfInterGrLinePermuteIndex
import Definitions.hex_87.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankTwoFlagBundleSectionStatement
import Definitions.hex_27.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArithVarOfIntStatement
import Definitions.hex_5a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleBaseChangeArithVarietyStatement
import Definitions.hex_bc.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundlePullbackBaseChangeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
namespace GlobalTheory.CovTest.Reduce
open Limits
variable {k : Type} [CommRing k]
end GlobalTheory.CovTest.Reduce
namespace GlobalTheory.CovTest.Reduce
open Limits
end GlobalTheory.CovTest.Reduce
namespace GlobalTheory.CovTest
end GlobalTheory.CovTest
end


