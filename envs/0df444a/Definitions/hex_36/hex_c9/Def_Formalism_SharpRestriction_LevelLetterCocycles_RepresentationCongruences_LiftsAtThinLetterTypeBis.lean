-- Prove2me | Definitions.hex_36.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LiftsAtThinLetterTypeBis
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LiftsAtThinLetterTypeBis
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:45:35.873445+00:00
-- url     : https://prove2.me/theorems/36c96b6e-94f8-489e-a961-4fe2170a05a7
-- title:
--   Lifts At Thin Letter Type Bis
-- statement:
--   Definitions and structural lemmas for Lifts At Thin Letter Type Bis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LiftsAtThinLetterTypeBis.lean

import Definitions.hex_4a.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcLengthFourDenominator
import Definitions.hex_5a.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LiftsAtThickLetterType
import Definitions.hex_5b.hex_1d.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsHorizontalLiftOfLenThreeOfUp
import Definitions.hex_b0.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsFractionInFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable [FiniteDimensional Qp LL]
end Formalism.MainNotions.N.FrobeniusPowerSeries


