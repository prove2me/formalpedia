-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePCEqEx.constantCoeff_pderiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T03:56:38.567212+00:00
-- url     : https://prove2.me/submissions/fd9c4059-c455-40f7-b365-c9825ed545ea

import Definitions.hex_41.hex_c0.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqM2
import Definitions.hex_03.hex_9e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqEx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open PartialDerivEval RowTiePCEqM
open Formalism.L2.FormalSeriesBounds.RowTiePCEqEx
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.RowTiePCEqEx
theorem _root_.solution {σ : Type} (q : σ) (f : MvPowerSeries σ C) :
    constantCoeff (pderiv C q f) = coeff (Finsupp.single q 1) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, zero_add]
  simp
end Formalism.L2.FormalSeriesBounds.RowTiePCEqEx
