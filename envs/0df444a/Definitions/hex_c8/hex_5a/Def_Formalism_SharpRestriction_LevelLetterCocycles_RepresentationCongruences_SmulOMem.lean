-- Prove2me | Definitions.hex_c8.hex_5a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SmulOMem
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SmulOMem
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T23:17:18.611953+00:00
-- url     : https://prove2.me/theorems/c85a01cc-b94d-53dd-b47d-766f34a19b2c
-- title:
--   Smul OMem
-- statement:
--   Definitions and structural lemmas for Smul OMem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/SmulOMem.lean

import Definitions.hex_28.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_QALetterNe
import Definitions.hex_56.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.DYAc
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
end Formalism.MainNotions.N.FrobeniusPowerSeries.DYAc


