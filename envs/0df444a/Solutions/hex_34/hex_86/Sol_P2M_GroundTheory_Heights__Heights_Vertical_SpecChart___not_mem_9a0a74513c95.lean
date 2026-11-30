-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Vertical_SpecChart___not_mem_9a0a74513c95
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:33:43.71772+00:00
-- url     : https://prove2.me/submissions/8e330388-b403-4d71-a295-d4ae66439b0a

import Mathlib
import Definitions.hex_18.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_PSpecChartIso
import Definitions.hex_53.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_PSpecChartBack
import Theorems.hex_b0.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecChart_Q_le_comap_5dabf6160a8d
import Theorems.hex_9a.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecChart_____bd9155de4351


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Vertical
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.Vertical.SpecChart
variable {K : Type} [Field K] [NumberField K] {n e : ℕ} {I : Ideal (MvPolynomial (Fin n) K)} {j : Fin n}
  {v : HeightOneSpectrum (𝓞 K)} {W : Ideal (MvPolynomial (Fin n) (𝓞 K))}
namespace GroundTheory.Heights₂.Heights.Vertical.SpecChart
theorem _root_.solution {𝔫 : Ideal (SecB e I v)} [𝔫.IsPrime] (hj : toSecB e I v (X j) ∉ 𝔫)
    (h𝔫 : W.map (toSecB e I v) = 𝔫) (s : MvPolynomial (Par e n) (𝓞 K))
    (hs : s ∈ (parPrime e n v).primeCompl) : σ e I j s ∉ Q e I j W := by
  intro hQ
  have h1 := Q_le_comap hj h𝔫 hQ
  rw [Ideal.mem_comap, ← RingHom.comp_apply, Φ_σ] at h1
  simp only [RingHom.comp_apply] at h1
  have hu : IsUnit (algebraMap (MvPolynomial (Par e n) (𝓞 K)) (ParDVR e n v) s) :=
    IsLocalization.map_units (ParDVR e n v) (⟨s, hs⟩ : (parPrime e n v).primeCompl)
  exact IsLocalRing.notMem_maximalIdeal.mpr ((hu.map _).map _) h1
end GroundTheory.Heights₂.Heights.Vertical.SpecChart
