-- Prove2me | Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
-- name    : Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T07:57:02.170052+00:00
-- url     : https://prove2.me/theorems/b5aeb05c-23ca-5b69-b074-e028908eddb7
-- title:
--   Constant Zero Double Multiplication Pair
-- statement:
--   Definitions and structural lemmas for Constant Zero Double Multiplication Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroDoubleMultiplicationPair.lean

import Definitions.hex_5b.hex_9c.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalOfNondegenerateOfUnitSeriesIntegral
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C]
def ex {σ : Type} (f : MvPowerSeries σ C) : MvPowerSeries σ C := PowerSeries.subst f (PowerSeries.exp C)
variable {dd : ℕ}
def mm2 (G : FGLaw C dd) (n : ℕ) : Pt C 2 dd := comp1 (mulL G.F n) (pt C (n := 2) dd 0)
variable {V : VF C} {O : Type} [CommRing O] [StarRing O]
def gg (Y : FBChart C V O dd) (n : ℕ) : PS C 2 dd := ev ![mm2 Y.B.G n, pt C (n := 2) dd 1] Y.h
def p1 (Y : FBChart C V O dd) (n : ℕ) : PS C 2 dd :=
  ev ![mm2 Y.B.G n, pt C (n := 2) dd 0, pt C (n := 2) dd 1] Y.B.ph1
end Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
namespace Formalism.L2.FormalSeriesBounds
open FirstUnitSeriesIntegrality
end Formalism.L2.FormalSeriesBounds


