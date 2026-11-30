-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.CData.moderate_of_near_far
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:45:38.99988+00:00
-- url     : https://prove2.me/submissions/48a4daa4-76d3-4206-a12e-95ee3406eaf2

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_0c.hex_7f.Thm_Formalism_MainNotions_BridgeLemma_CData_fdegAll_nonneg
import Theorems.hex_2b.hex_39.Thm_Formalism_MainNotions_BridgeLemma_CData_e_one_nonneg
import Theorems.hex_9e.hex_46.Thm_Formalism_MainNotions_BridgeLemma_CData_Ds_nonneg
import Theorems.hex_a9.hex_fc.Thm_Formalism_MainNotions_BridgeLemma_CData_vol_eq
import Theorems.hex_9a.hex_0e.Thm_Formalism_MainNotions_BridgeLemma_CData_enorm_kerR_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
open Formalism.MainNotions.BridgeLemma.CData
variable (X : CData)
namespace Formalism.MainNotions.BridgeLemma.CData
theorem _root_.solution {εN c₁ A₂ δ : ℝ} {Mod : Set X.I.GA} (hM : MeasurableSet Mod) (hV : X.FinVol)
    (hp : X.I.IsPosType X.e) (hA₂ : 0 ≤ A₂) (h0δ : 0 ≤ δ)
    (hδ : δ ≤ Real.exp (-(c₁ * (X.I.n : ℝ) * (X.I.f : ℝ) * Real.log (X.I.n : ℝ))))
    (hN : X.NearStep εN c₁ A₂ Mod) (hF : X.FarPoint εN δ Mod) : X.ModerateSum c₁ (A₂ + 1) Mod := by
  have : IsFiniteMeasure X.μ := ⟨by
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.2 hV⟩
  set Ex := Real.exp (-(c₁ * (X.I.n : ℝ) * (X.I.f : ℝ) * Real.log (X.I.n : ℝ))) with hEx
  set k0 : ℝ := fdegAll X.I X.σ X.w * (X.e 1).re with hk0
  have hk0n : 0 ≤ k0 := mul_nonneg X.fdegAll_nonneg (X.e_one_nonneg hp)
  have hDs : X.Ds = k0 * X.μ.real Set.univ := by
    unfold Ds AutInst.Dstar
    rw [X.vol_eq, hk0]
    ring
  have hDsn := X.Ds_nonneg hp
  have hle : X.μ.real Mod ≤ X.μ.real Set.univ := measureReal_mono (Set.subset_univ _)
  have h0 : 0 ≤ X.μ.real Mod := measureReal_nonneg
  have hExp : 0 < Ex := Real.exp_pos _
  unfold ModerateSum
  rw [← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_lintegral_norm _) ?_
  have hb : ∫⁻ x in Mod, ENNReal.ofReal ‖(X.kerR x).re‖ ∂X.μ ≤
      ENNReal.ofReal (A₂ * Ex * X.Ds + k0 * δ * X.μ.real Mod) := by
    calc ∫⁻ x in Mod, ENNReal.ofReal ‖(X.kerR x).re‖ ∂X.μ
        ≤ ∫⁻ x in Mod, (X.nearS εN x + ENNReal.ofReal (k0 * δ)) ∂X.μ := by
          refine setLIntegral_mono' hM fun x hx => ?_
          have h1 : ENNReal.ofReal ‖(X.kerR x).re‖ ≤ ‖X.kerR x‖ₑ := by
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (by rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _)
          exact le_trans h1 (le_trans (X.enorm_kerR_le εN x) (by gcongr; exact hF x hx))
      _ = ∫⁻ x in Mod, X.nearS εN x ∂X.μ + ENNReal.ofReal (k0 * δ) * X.μ Mod := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ENNReal.ofReal (A₂ * Ex * X.Ds) + ENNReal.ofReal (k0 * δ * X.μ.real Mod) := by
          gcongr
          · exact hN
          · rw [ENNReal.ofReal_mul (show 0 ≤ k0 * δ by positivity) (q := X.μ.real Mod), Measure.real,
              ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ = ENNReal.ofReal (A₂ * Ex * X.Ds + k0 * δ * X.μ.real Mod) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb) ?_
  rw [ENNReal.toReal_ofReal (by positivity)]
  have h3 : k0 * δ * X.μ.real Mod ≤ Ex * X.Ds := by
    rw [hDs]
    calc k0 * δ * X.μ.real Mod = δ * (k0 * X.μ.real Mod) := by ring
      _ ≤ Ex * (k0 * X.μ.real Set.univ) := by gcongr
  linarith
end Formalism.MainNotions.BridgeLemma.CData
