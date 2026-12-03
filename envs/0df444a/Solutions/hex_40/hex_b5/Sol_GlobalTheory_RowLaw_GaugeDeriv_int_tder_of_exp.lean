-- Prove2me | solution 1 for GlobalTheory.RowLaw.GaugeDeriv.int_tder_of_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:11:25.195539+00:00
-- url     : https://prove2.me/submissions/cd8fa6df-0437-4a0e-99e1-d356d35f0378

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_2f.hex_54.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogChain
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_a5.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeDerivEqPairingOfIntegralGaugedLaw
import Theorems.hex_e4.hex_c0.Thm_GlobalTheory_RowLaw_GaugeDeriv_mvExp_eq
import Theorems.hex_a3.hex_3d.Thm_P2M_GlobalTheory_RowLaw_GaugeDeriv_mvExp_zero__b2bb1e3e0fe7
import Theorems.hex_20.hex_2d.Thm_GlobalTheory_RowLaw_GaugeDeriv_pderiv_exp
import Theorems.hex_e7.hex_51.Thm_GlobalTheory_RowLaw_GaugeDeriv_tder_subst
import Theorems.hex_da.hex_0d.Thm_GlobalTheory_RowLaw_GaugeDeriv_int_tder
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
variable [Fintype σ] {p : σ → MvPowerSeries τ C} (hp : ∀ s, constantCoeff (p s) = 0) (w : σ → MvPowerSeries τ C)
include hp
namespace GlobalTheory.RowLaw.GaugeDeriv
theorem _root_.solution [CharZero C] (hpi : ∀ s, IntS V (p s)) (hw : ∀ s, IntS V (w s)) {f : MvPowerSeries σ C}
    (hf0 : constantCoeff f = 0) (hf : IntS V (mvExp f)) (hz : subst p f = 0) : IntS V (tder p w f) := by
  have h := int_tder hp w hpi hw hf
  rw [mvExp_eq hf0, tder_subst hp w (fun _ => hf0), hz] at h
  unfold tder at h
  rw [Fintype.sum_unique, pderiv_exp, ← mvExp_eq (map_zero _), mvExp_zero', one_mul] at h
  exact h
end GlobalTheory.RowLaw.GaugeDeriv
