-- Prove2me | Definitions.hex_1d.hex_3f.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroMultiplicationPair
-- name    : Formalism_LocalToGlobal_CharacterGerms_ConstantZeroMultiplicationPair
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:23:59.231245+00:00
-- url     : https://prove2.me/theorems/1d3fd08a-4a98-5da0-990d-d142e4ed9c5f
-- title:
--   Constant Zero Multiplication Pair
-- statement:
--   Definitions and structural lemmas for Constant Zero Multiplication Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroMultiplicationPair.lean

import Definitions.hex_3f.hex_0d.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingCore
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
import Theorems.hex_dd.hex_01.Thm_ReciprocityTheory_PGsh_Up_u1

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
namespace Formalism.L2.FormalSeriesBounds
namespace ZeroAxisEmbedding
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
def io0 (μ : Fin 1 × Fin dd →₀ ℕ) : Fin 2 × Fin dd →₀ ℕ := μ.mapDomain (fun q => ((0 : Fin 2), q.2))
theorem zero_axis_embedding_injective : Function.Injective (fun q : Fin 1 × Fin dd => ((0 : Fin 2), q.2)) := by
  intro a b h
  exact Prod.ext (Subsingleton.elim _ _) (Prod.ext_iff.1 h).2
def Sv (Y : FBChart C V O dd) (v : Fin dd → C) : PS C 1 dd :=
  fun μ => ∑ j, v j * MvPowerSeries.coeff (io0 μ + Finsupp.single ((1 : Fin 2), j) 1) Y.u1
abbrev M2 (Y : FBChart C V O dd) : Pt C 2 dd := comp1 (mulL Y.B.G.F V.l) (pt C (n := 2) dd 0)
end ZeroAxisEmbedding
end Formalism.L2.FormalSeriesBounds


