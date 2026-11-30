-- Prove2me | solution 1 for AnalyticReference.An.tame_logdet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:46:30.483601+00:00
-- url     : https://prove2.me/submissions/d79e9ed1-67a9-47bb-9e20-feb127fb2e63

import Definitions.hex_52.hex_e6.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0Logdet
import Definitions.hex_0a.hex_9c.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0LogNorm
import Theorems.hex_31.hex_1c.Thm_AnalyticReference_An_H_tame_logdet
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open ReciprocityTheory.AnForm GlobalTheory.CompanionTheory.Ar Filter Topology
variable {n a : ℕ} {f g : (Fin n → ℂ) → ℝ}
namespace AnalyticReference.An
theorem _root_.solution {a₀ k r : ℕ} {Λ : Type} [AddCommGroup Λ] (L : Flat.LogPeriods n a₀ k Λ)
    (U : Fin r → (Fin n → ℂ) → Fin k → ℂ) (π : Equiv.Perm (Fin n)) (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hU : ∀ j, DifferentiableOn ℂ (U j) (Metric.ball 0 1)) (hli : LinearIndependent ℂ fun j => U j 0)
    (ha : ∀ i : Fin n, (i : ℕ) < a₀ → ((π.symm i : Fin n) : ℕ) < a) :
    Tame a fun t => Real.log (HodgeMetric.periodGram L U (HodgeMetric.uncentre 0 ρ π t)).det.re :=
  H.tame_logdet L U π ρ hρ hρ1 hU hli ha
end AnalyticReference.An
