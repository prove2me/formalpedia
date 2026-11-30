-- Prove2me | Definitions.hex_cc.hex_9e.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsExponentLeLiftsAtArcOf
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsExponentLeLiftsAtArcOf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T00:01:06.241744+00:00
-- url     : https://prove2.me/theorems/cc9ebcd8-0cb9-57e7-b0d2-91590096e413
-- title:
--   Exists Exponent Le Lifts At Arc Of
-- statement:
--   Definitions and structural lemmas for Exists Exponent Le Lifts At Arc Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ExistsExponentLeLiftsAtArcOf.lean

import Definitions.hex_4a.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcLengthFourDenominator
import Definitions.hex_91.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_HmaxLeAlt
import Definitions.hex_ad.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CmpDSmulLetter
import Definitions.hex_5a.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LiftsAtThickLetterType
import Definitions.hex_f8.hex_c0.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SaturationFractionModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthFourFirst
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17 Formalism.MainNotions.N.FrobeniusPowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable [FiniteDimensional Qp LL]
end Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthFourFirst


