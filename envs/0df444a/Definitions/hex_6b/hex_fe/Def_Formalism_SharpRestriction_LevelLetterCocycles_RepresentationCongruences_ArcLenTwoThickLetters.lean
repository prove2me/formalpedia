-- Prove2me | Definitions.hex_6b.hex_fe.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcLenTwoThickLetters
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcLenTwoThickLetters
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T04:28:36.335323+00:00
-- url     : https://prove2.me/theorems/6bfedcb2-95a8-4e10-a6f0-e0c72ef8db82
-- title:
--   Arc Len Two Thick Letters
-- statement:
--   Definitions and structural lemmas for Arc Len Two Thick Letters, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ArcLenTwoThickLetters.lean

import Definitions.hex_a8.hex_e1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_HmaxLe
import Definitions.hex_22.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DenBound
import Definitions.hex_63.hex_13.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsPhiBridge
import Definitions.hex_59.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ImportsAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthTwo
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17 PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
end Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthTwo


