-- Prove2me | Definitions.hex_02.hex_17.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U2ringPfSSplit
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U2ringPfSSplit
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:35:56.035146+00:00
-- url     : https://prove2.me/theorems/021703c6-6ced-51d4-9fcb-436d346c40bb
-- title:
--   U2ring Pf SSplit
-- statement:
--   Definitions and structural lemmas for U2ring Pf SSplit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/U2ringPfSSplit.lean

import Mathlib
import Definitions.hex_58.hex_df.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U2ringPfEMkAeval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
namespace Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
section U2S
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
local notation "mkI" y => Ideal.Quotient.mk (DualFramesAlt.eigenRingInvariants.Ia y)
end U2S
end Formalism.MainNotions.N.Ln34


