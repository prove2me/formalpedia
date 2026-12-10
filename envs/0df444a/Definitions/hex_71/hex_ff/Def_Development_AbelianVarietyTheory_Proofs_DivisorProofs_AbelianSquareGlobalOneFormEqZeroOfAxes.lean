-- Prove2me | Definitions.hex_71.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSquareGlobalOneFormEqZeroOfAxes
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSquareGlobalOneFormEqZeroOfAxes
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T10:24:52.648404+00:00
-- url     : https://prove2.me/theorems/71ff8e17-100f-5836-b665-047e737613f7
-- title:
--   Abelian Square Global One Form Eq Zero Of Axes
-- statement:
--   Definitions and structural lemmas for Abelian Square Global One Form Eq Zero Of Axes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSquareGlobalOneFormEqZeroOfAxes.lean

import Mathlib
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_fa.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianUnobstructed_55743af30dda75ff
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_54.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimOfAxes
import Definitions.hex_a9.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeGlobalOneFormsProjectiveRankStatement
import Definitions.hex_c3.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSquareAffineH1VanishStatement
import Definitions.hex_52.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AxesO1OfProjectiveRankCup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.AbCoh.AxesForm
open GlobalTheory.AbCoh.PrimForm
end GlobalTheory.AbCoh.AxesForm


