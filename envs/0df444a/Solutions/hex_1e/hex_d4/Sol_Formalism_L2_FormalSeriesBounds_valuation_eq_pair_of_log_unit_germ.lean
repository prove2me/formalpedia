-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.valuation_eq_pair_of_log_unit_germ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T09:39:28.56421+00:00
-- url     : https://prove2.me/submissions/56889f9c-8062-49d5-99af-82e56204acaf

import Definitions.hex_12.hex_60.Def_Formalism_LocalToGlobal_CharacterGerms_IntSProd
import Definitions.hex_4e.hex_57.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationEqPairOfLogUnitGerm
import Theorems.hex_ba.hex_90.Thm_Formalism_L2_FormalSeriesBounds_valuation_eq_pair_of_cuts
import Theorems.hex_50.hex_85.Thm_Formalism_L2_FormalSeriesBounds_leaf_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ}
    [NeZero d] {Orb : Type} [Fintype Orb] {I : Orb → Fin 2 → Type} [∀ o g, Fintype (I o g)]
    (Y : FBChart C V O dd) (p : ∀ o, PairData Y d (I o)) (H : ∀ o, (Y.raw (p o)).Hyps V) (Ls : LetSys C dd) (n : ℕ)
    (h1 : LogCoordSt Y p) (h2 : UnitSt Y p) (h3 : GermLiftSt Y p H) : ValEqPSt Y p H Ls n := valuation_eq_pair_of_cuts C V O dd d Orb I Y p H Ls n h1 h2 h3 leaf_holds
end Formalism.L2.FormalSeriesBounds
