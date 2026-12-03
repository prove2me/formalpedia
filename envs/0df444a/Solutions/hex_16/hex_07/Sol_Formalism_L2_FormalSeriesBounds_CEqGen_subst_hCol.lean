-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.CEqGen.subst_hCol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T04:04:35.942132+00:00
-- url     : https://prove2.me/submissions/c071118f-ce82-43f7-ad4d-dd1ba7dc9457

import Definitions.hex_d9.hex_f4.Def_Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives_UnshiftEvalEqSubstRawUnit
import Definitions.hex_6c.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst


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
open Formalism.L2.FormalSeriesBounds.CEqGen
open Formalism.IncomingBounds PartialDerivEval RowTiePCEq RowTiePCEqSum RowTiePCEqDer ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  (Y : FBChart C V O dd) {d : ℕ} {I0 : Type} [Fintype I0] (p : SelfData Y d I0)
namespace Formalism.L2.FormalSeriesBounds.CEqGen
theorem _root_.solution {τ : Type} {a : Fin 2 × (Fin 2 × Fin dd) → MvPowerSeries τ C}
    (ha : ∀ x, MvPowerSeries.constantCoeff (a x) = 0) (col : Fin 2) (f : PS C 2 dd) :
    MvPowerSeries.subst a (hCol col f) = MvPowerSeries.subst (fun q : Fin 2 × Fin dd => a (q.1, (col, q.2))) f := by
  have hS := MvPowerSeries.hasSubst_of_constantCoeff_zero ha
  unfold hCol
  rw [MvPowerSeries.subst_comp_subst_apply
    (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => MvPowerSeries.constantCoeff_X _) hS]
  congr 1
  funext q
  rw [MvPowerSeries.subst_X hS]
end Formalism.L2.FormalSeriesBounds.CEqGen
