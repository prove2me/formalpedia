-- Prove2me | solution 1 for PositivityTheory.Xgp.sq_dens.part1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:33:48.024988+00:00
-- url     : https://prove2.me/submissions/e2b64d66-ad95-4a2c-a8a9-9d4987adbdda

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_0f.hex_83.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_CovLog
import Definitions.hex_64.hex_df.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XSqDens
import Theorems.hex_fb.hex_57.Thm_P2M_PositivityTheory_Xgp_sq_dens_PH_refl__b7e7264023ba
import Theorems.hex_d9.hex_29.Thm_PositivityTheory_Xgp_sq_dens_PH_smul
import Theorems.hex_f4.hex_18.Thm_PositivityTheory_Xgp_sq_dens_PH_sum
import Theorems.hex_2b.hex_45.Thm_PositivityTheory_Xgp_sq_dens_maDens_eq
import Theorems.hex_15.hex_78.Thm_PositivityTheory_Xgp_sq_dens_xi_cd
import Theorems.hex_51.hex_a1.Thm_P2M_PositivityTheory_Xgp_sq_dens_sum__cd_e3646a9ab3a6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.sq_dens
open scoped ComplexOrder ContDiff
variable {d : ℕ} {σ : Type} [Fintype σ] {SY : AnSys (d + 1) σ} {a₀ : σ} {ε : σ → ℤ} (Q : AnSq SY a₀ ε)
namespace PositivityTheory.Xgp.sq_dens
theorem _root_.solution (c : σ → ℝ) (hc : c a₀ = 0) (n k : ℕ) (z : Fin (d + 1) → ℂ) (hz : Fin.tail z ∈ Q.U n) :
    paramDens (fun r => sumPot (mix (2 * k - 1) (fun a => (ε a : ℝ)) c r) SY.potH) (Q.ΦY n) z =
      maDens (fun (r : Fin (d + 1)) (z' : Fin (d + 1) → ℂ) => if (r : ℕ) < 2 * k - 1 then
        xiPot (Q.G n (Fin.tail z')) (z' 0) else ∑ a, c a * Q.α n a (Fin.tail z')) z := by
  unfold paramDens
  apply maDens_eq
  · intro r
    by_cases hr : (r : ℕ) < 2 * k - 1
    · simp only [sumPot, mix, hr, ↓reduceIte]
      obtain ⟨H, hH, hev⟩ := Q.xi_pot n z hz
      exact ⟨H, hH, hev⟩
    · simp only [sumPot, mix, hr, ↓reduceIte]
      refine PH.sum (f := fun a z' => c a * (SY.potH a).φ (Q.ΦY n z) (Q.ΦY n z'))
        (g := fun a z' => c a * Q.α n a (Fin.tail z')) Finset.univ fun a _ => ?_
      by_cases ha : a = a₀
      · subst ha
        simp only [hc, zero_mul]
        exact PH.refl' _
      · obtain ⟨H, hH, hev⟩ := Q.base_pot n a ha z hz
        exact PH.smul (c a) ⟨H, hH, hev⟩
  · intro r
    by_cases hr : (r : ℕ) < 2 * k - 1
    · simp only [hr, ↓reduceIte]
      exact xi_cd Q n Fin.succ 0 hz
    · simp only [hr, ↓reduceIte]
      exact sumα_cd Q n c Fin.succ hz
end PositivityTheory.Xgp.sq_dens
