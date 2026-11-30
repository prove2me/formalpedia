-- Prove2me | solution 1 for PI.OrbBoundFW.setting_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:28:48.543955+00:00
-- url     : https://prove2.me/submissions/2a6fcce9-c40d-4012-bac1-47064e9cdf4d

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_9b.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_HidaSetting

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
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces
open PI PI.OrbBoundFW
variable {D : D7} {L : SizeData₂ D}
namespace PI.OrbBoundFW
theorem _root_.solution {X : Inst D L} {E : Ent D} (hS : Shape D L X E) {p : ℕ} [Fact p.Prime] (h : OrbOK D p)
    (hp : (p : ℝ) ≤ L.sc.X'' D.R.n) (u : D.what₂.Word) {i : ℕ} (hi : i < D.R.m) (z : Pl D)
    (Th : MvPowerSeries (ZMod (nP D p) × Fin (D.R.N i) × Fin (D.R.N (i + 1))) ℂ_[p]) :
    (orbLoc E p h u i z Th).HidaSetting (L.sc.a ^ 2) := by
  have hxa := hS.xa
  have ha1 : 1 < L.sc.a := hxa.2
  have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.five
  refine ⟨?_, ?_, ?_⟩
  · show (p : ℝ) ≤ L.sc.a ^ 2
    nlinarith [hxa.1]
  · intro s
    exact hS.sizeA u i hi _
  · show 2 * Real.logb p (L.sc.a ^ 2) + 2 ≤ ((D.R.N i : ℕ) : ℝ) - 1
    have hk := hS.rankA
    have hx : 1 ≤ L.sc.a ^ 2 := by nlinarith
    have hlog : Real.logb p (L.sc.a ^ 2) ≤ Real.logb 5 (L.sc.a ^ 2) := by
      unfold Real.logb
      have hl5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
      have hlp : Real.log 5 ≤ Real.log p := Real.log_le_log (by norm_num) hp5
      have hx0 : 0 ≤ Real.log (L.sc.a ^ 2) := Real.log_nonneg hx
      rw [div_le_div_iff₀ (by linarith) hl5]
      nlinarith
    have hN : (D.R.k : ℝ) ≤ (D.R.N i : ℝ) := by
      have : D.R.k ≤ D.R.N i := by
        unfold Formalism.BasicNotions.Ranks.N
        exact Nat.le_add_right _ _
      exact_mod_cast this
    linarith
end PI.OrbBoundFW
