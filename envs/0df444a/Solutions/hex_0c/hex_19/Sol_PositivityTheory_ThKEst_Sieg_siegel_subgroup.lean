-- Prove2me | solution 1 for PositivityTheory.ThKEst.Sieg.siegel_subgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:50:41.529482+00:00
-- url     : https://prove2.me/submissions/d84436d4-28df-4106-ac53-2941abea5935

import Definitions.hex_53.hex_85.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LintegralLeOfCover
import Definitions.hex_9c.hex_63.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LeHeightOfIsTorusElt
import Definitions.hex_28.hex_3e.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SiegelAll
import Theorems.hex_e9.hex_32.Thm_PositivityTheory_ThKEst_Sieg_ratPts_eq_ratOf
import Theorems.hex_50.hex_5d.Thm_PositivityTheory_ThKEst_Sieg_siegel_GAd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ad.hex_1d.Thm_PositivityTheory_ThKEst_Sieg_exists_torus
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst PositivityTheory.ThKEst.Sieg
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.SiegelSet GlobalTheory.Orb Matrix
open Formalism.UG (cT)
open scoped Pointwise
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}
namespace PositivityTheory.ThKEst.Sieg
theorem _root_.solution (hS : GlobalTheory.Published.SiegelSetUnitary) (h : IsCMExt F E σ) (hJ : IsHermND σ J)
    (hW : IsWittFrame σ J X Y) (H : Subgroup (GL (Fin n) (AE F E))) (hH : H = HR (AF F) σ J) :
    letI : MeasurableSpace H := borel H
    ∃ a : (Fin r → ℝ) → H, (∀ s t, a (s + t) = a s * a t) ∧ Continuous a ∧ (∀ t,
      (a t).1.1 * adMat F X = adMat F X * diagonal (fun i => algebraMap (AF F) (AE F E) (rId F (t i))) ∧
      (a t).1.1 * adMat F Y = adMat F Y * diagonal (fun i => algebraMap (AF F) (AE F E) (rId F (-t i))) ∧
      ∀ z : Fin n → E, (cT (σ : E →+* E) X * J) *ᵥ z = 0 → (cT (σ : E →+* E) Y * J) *ᵥ z = 0 →
        (a t).1.1 *ᵥ incV F z = incV F z) ∧
    (∃ Ω : Set H, IsCompact Ω ∧ ∀ g, ∃ γ ∈ ratOf H, ∃ t ∈ Cone r, ∃ κ ∈ Ω, γ * g = a t * κ) ∧
    (∀ (μ : Measure H) (D : Set H), μ.IsHaarMeasure → IsFundamentalDomain (ratOf H) D μ →
      ∃ (K : ℝ≥0∞) (Ω : Set H), K < ⊤ ∧ IsCompact Ω ∧ ∀ φ : (Fin r → ℝ) → ℝ≥0∞, Measurable φ →
        ∀ f : H → ℝ≥0∞, Measurable f → (∀ γ ∈ ratOf H, ∀ g, f (γ * g) = f g) →
          (∀ t ∈ Cone r, ∀ κ ∈ Ω, f (a t * κ) ≤ φ t) →
          ∫⁻ g in D, f g ∂μ ≤ K * ∫⁻ t in Cone r, φ t * ENNReal.ofReal (Real.exp (-(Module.finrank ℚ E * rho2 n t)))) ∧
    ∃ (C : ℝ) (k : ℕ), ∀ t ∈ Cone r, (heightGL F (a t).1 : ℝ) ≤ C * Real.exp (k * ∑ i, t i) ∧
      ∀ γ ∈ ratOf H, Real.exp (∑ i, t i) ≤ C * (heightGL F (γ * a t).1 : ℝ) ^ k := by
  subst hH
  obtain ⟨a, h1, h2, h3, h4⟩ := exists_torus h hJ hW
  have h5 := siegel_GAd hS h hJ hW h1 h2 h3
  rw [ratPts_eq_ratOf] at h5
  exact ⟨a, h1, h2, h4, h5⟩
end PositivityTheory.ThKEst.Sieg
