-- Prove2me | solution 1 for GlobalTheory.RowLaw.GaugeDeriv.tder_hAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:28:46.406514+00:00
-- url     : https://prove2.me/submissions/e31a67c9-3e4f-4881-bfea-951d691576f4

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_2f.hex_54.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogChain
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_a5.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeDerivEqPairingOfIntegralGaugedLaw
import Theorems.hex_e7.hex_51.Thm_GlobalTheory_RowLaw_GaugeDeriv_tder_subst
import Theorems.hex_3c.hex_39.Thm_GlobalTheory_RowLaw_GaugeDeriv_pr_prop
import Theorems.hex_d1.hex_88.Thm_GlobalTheory_RowLaw_GaugeDeriv_map_pr
import Theorems.hex_c3.hex_90.Thm_GlobalTheory_RowLaw_GaugeDeriv_hAt_eq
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
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds MvPowerSeries
open GlobalTheory GlobalTheory.RowLaw GlobalTheory.RowLaw.GaugeDeriv
variable {C : Type} [Field C] {V : VF C} {σ τ υ : Type}
variable {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ] {Y : RawChart C d I κ}
namespace GlobalTheory.RowLaw.GaugeDeriv
theorem _root_.solution [Fintype τ] {a b : κ → MvPowerSeries τ C} (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) {p : τ → MvPowerSeries υ C} (hp : ∀ s, constantCoeff (p s) = 0)
    (w : τ → MvPowerSeries υ C) :
    tder p w (hAt Y a b) = tder (pr (fun i => subst p (a i)) (fun i => subst p (b i)))
      (pr (fun i => tder p w (a i)) (fun i => tder p w (b i))) Y.h := by
  rw [hAt_eq, tder_subst hp w (pr_prop (P := fun f => constantCoeff f = 0) ha hb), map_pr, map_pr]
end GlobalTheory.RowLaw.GaugeDeriv
