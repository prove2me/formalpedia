-- Prove2me | solution 1 for GlobalTheory.RowLaw.GaugeDeriv.int_addP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:47:50.515635+00:00
-- url     : https://prove2.me/submissions/d83d974c-2665-4b30-8776-9456fbc56289

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_2f.hex_54.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogChain
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_a5.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeDerivEqPairingOfIntegralGaugedLaw
import Theorems.hex_93.hex_ad.Thm_GlobalTheory_RowLaw_GaugeDeriv_int_subst
import Theorems.hex_3c.hex_39.Thm_GlobalTheory_RowLaw_GaugeDeriv_pr_prop
import Theorems.hex_c7.hex_44.Thm_GlobalTheory_RowLaw_GaugeDeriv_cc_gp
import Theorems.hex_de.hex_78.Thm_GlobalTheory_RowLaw_GaugeDeriv_subst_addP
import Theorems.hex_f1.hex_10.Thm_GlobalTheory_RowLaw_GaugeDeriv_subst_gp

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
variable (R : RLaw Y V)
include R
variable {a b : κ → MvPowerSeries τ C} (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
  (hai : ∀ i, IntS V (a i)) (hbi : ∀ i, IntS V (b i))
include ha hb hai hbi
namespace GlobalTheory.RowLaw.GaugeDeriv
theorem _root_.solution (i : κ) : IntS V (addP Y a b i) := by
  have hp := pr_prop (P := fun f => constantCoeff f = 0) ha hb
  have h := int_subst hp (pr_prop hai hbi) (R.addInt i)
  rw [subst_addP R (cc_gp 0) (cc_gp 1) hp, subst_gp hp, subst_gp hp] at h
  exact h
end GlobalTheory.RowLaw.GaugeDeriv
