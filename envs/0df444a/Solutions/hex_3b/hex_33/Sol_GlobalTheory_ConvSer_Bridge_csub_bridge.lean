-- Prove2me | solution 1 for GlobalTheory.ConvSer.Bridge.csub_bridge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:21:33.446063+00:00
-- url     : https://prove2.me/submissions/1a083f97-64c1-4dea-876e-552f13fa8e52

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_d0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConvergentSubstOneVariableAndFormalAgreement
import Theorems.hex_1a.hex_af.Thm_GlobalTheory_ConvSer_Bridge_powerSeriesConvergentSubstMv_eq_mv
import Theorems.hex_3f.hex_11.Thm_GlobalTheory_ConvSer_Bridge_powerSeriesEvalTsum_eq_mvPowerSeriesEvalTsum
import Theorems.hex_3e.hex_a3.Thm_GlobalTheory_ConvSer_Bridge_powerSeriesHasSumAt_iff_mvPowerSeriesHasSumAt
import Theorems.hex_49.hex_52.Thm_GlobalTheory_ConvSer_Bridge_csub_C
import Theorems.hex_e9.hex_95.Thm_GlobalTheory_ConvSer_Bridge_shift1_eq_csub
import Theorems.hex_0a.hex_f7.Thm_GlobalTheory_ConvSer_Bridge_csub_eq_subst
import Theorems.hex_c8.hex_0f.Thm_GlobalTheory_ConvSer_Bridge_powerSeriesConvergentSubstMv_eq_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConvSer GlobalTheory.ConvSer.Bridge
variable {K : Type} [NormedField K]
namespace GlobalTheory.ConvSer.Bridge
theorem _root_.solution : ∀ (K : Type) [NormedField K], (∀ (τ : Type) (s : MvPowerSeries τ K) (f : PowerSeries K), csub1 s f = csub (fun _ : Unit => s) f) ∧ (∀ (f : PowerSeries K) (t : K), ev1 f t = ev f (fun _ : Unit => t)) ∧ (∀ (f : PowerSeries K) (t a : K), PowerSeriesHasSumAt f t a ↔ HS f (fun _ : Unit => t) a) ∧ (∀ (σ τ : Type) [Fintype σ] (S : MvPowerSeries σ K) (x : σ → K), csub (fun i => (MvPowerSeries.C (x i) : MvPowerSeries τ K)) S = MvPowerSeries.C (ev S x)) ∧ (∀ (F : MvPowerSeries (Fin 2) K) (y : K), shift1 F y = csub (![PowerSeries.X, PowerSeries.C y] : Fin 2 → MvPowerSeries Unit K) F) ∧ (∀ (σ τ : Type) [Fintype σ] (a : σ → MvPowerSeries τ K) (S : MvPowerSeries σ K), (∀ i, MvPowerSeries.constantCoeff (a i) = 0) → csub a S = MvPowerSeries.subst a S) ∧ (∀ (τ : Type) (a : MvPowerSeries τ K) (f : PowerSeries K), MvPowerSeries.constantCoeff a = 0 → csub1 a f = f.subst a) := by
  intro K _
  exact ⟨fun _ s f => powerSeriesConvergentSubstMv_eq_mv s f, fun f t => powerSeriesEvalTsum_eq_mvPowerSeriesEvalTsum f t, fun f t a => powerSeriesHasSumAt_iff_mvPowerSeriesHasSumAt f t a,
    fun _ _ _ S x => csub_C S x, fun F y => shift1_eq_csub F y,
    fun _ _ _ a S ha => csub_eq_subst a S ha, fun _ a f ha => powerSeriesConvergentSubstMv_eq_subst a f ha⟩
end GlobalTheory.ConvSer.Bridge
