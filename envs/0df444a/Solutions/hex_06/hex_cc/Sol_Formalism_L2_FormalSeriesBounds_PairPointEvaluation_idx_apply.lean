-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.PairPointEvaluation.idx_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:05:06.898811+00:00
-- url     : https://prove2.me/submissions/4d4a28f7-f9e7-41c6-86fe-d679f9327913

import Definitions.hex_c3.hex_a8.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffOneSubstCurve
import Definitions.hex_bf.hex_a9.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroCompCoordinate
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
import Definitions.hex_c2.hex_a8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActSelf
import Definitions.hex_60.hex_81.Def_Formalism_LocalToGlobal_CharacterGerms_LinearPartUnitFrobenius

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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.PairPointEvaluation
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence FirstVanishing SelfAdjointCongruence MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.PairPointEvaluation
theorem _root_.solution (μ : Fin 1 × Fin dd →₀ ℕ) (i j : Fin dd) :
    (μ.mapDomain (fun q : Fin 1 × Fin dd => ((0 : Fin 2), q.2)) + Finsupp.single ((1 : Fin 2), j) 1 :
      Fin 2 × Fin dd →₀ ℕ) ((0 : Fin 2), i) = μ ((0 : Fin 1), i) := by
  have hinj : Function.Injective (fun q : Fin 1 × Fin dd => ((0 : Fin 2), q.2)) := by
    intro p q h
    have h' : ((0 : Fin 2), p.2) = ((0 : Fin 2), q.2) := h
    exact Prod.ext (Subsingleton.elim _ _) (Prod.mk.inj h').2
  have hne : ((1 : Fin 2), j) ≠ ((0 : Fin 2), i) := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    intro h
    exact h10 (congrArg Prod.fst h)
  rw [Finsupp.add_apply, Finsupp.single_apply, if_neg hne, add_zero]
  exact Finsupp.mapDomain_apply hinj μ ((0 : Fin 1), i)
end Formalism.L2.FormalSeriesBounds.PairPointEvaluation
