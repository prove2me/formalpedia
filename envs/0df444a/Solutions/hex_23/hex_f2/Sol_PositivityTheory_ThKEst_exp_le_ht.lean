-- Prove2me | solution 1 for PositivityTheory.ThKEst.exp_le_ht
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T06:09:00.742657+00:00
-- url     : https://prove2.me/submissions/bda47b5f-3d18-427c-91ad-709d270ed36d

import Definitions.hex_02.hex_42.Def_Development_WeilBound_ThetaLifts_FrameEstimates_HodgeTateFromSandwich
import Definitions.hex_0f.hex_bf.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatSumRedH
import Theorems.hex_b5.hex_e1.Thm_GlobalTheory_AdelicU_heightGL_mul_le
import Theorems.hex_2e.hex_0c.Thm_GlobalTheory_AdelicU_heightGL_inv
import Theorems.hex_d4.hex_7e.Thm_GlobalTheory_AdelicU_one_le_heightGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem ht_mul_le {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (g h : UA σ J) : ht (g * h) ≤ ht g * ht h :=
  heightGL_mul_le F g.1 h.1

theorem ht_inv {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (g : UA σ J) : ht g⁻¹ = ht g := heightGL_inv F g.1

theorem one_le_ht {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (g : UA σ J) : 1 ≤ ht g := one_le_heightGL F g.1

theorem solution (hT : GrpTop) (hc : IsCMExt F E σ) {d : ℕ} {J : Matrix (Fin d) (Fin d) E} (hJ : EpsHerm σ J)
    {fr : Frame σ J} (h2 : TorHt fr) {Ω : Set (UA σ J)} (hΩ : IsCompact Ω) :
    ∃ (A : ℝ) (k : ℕ), 0 ≤ A ∧ ∀ h : UA σ J, ∀ δ ∈ ratU σ J, ∀ t ∈ Cone fr.r, ∀ κ ∈ Ω, δ * h = fr.a t * κ →
      Real.exp (∑ i, t i) ≤ A * (ht h : ℝ) ^ k  := by
  obtain ⟨C, k, hC⟩ := h2
  obtain ⟨B, hB⟩ := (hT F E σ hc d J hJ).2.2.2.2.2.2.2 Ω hΩ
  refine ⟨max C 0 * (B : ℝ) ^ k, k, by positivity, fun h δ hδ t ht' κ hκ e => ?_⟩
  have e2 : δ⁻¹ * fr.a t = h * κ⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, e, mul_inv_cancel_right]
  have h3 := (hC t ht').2 δ⁻¹ (inv_mem hδ)
  rw [e2] at h3
  have h4 : (ht (h * κ⁻¹) : ℝ) ≤ B * ht h := by
    have hb : ht κ⁻¹ ≤ B := by rw [ht_inv]; exact hB κ hκ
    have := (ht_mul_le h κ⁻¹).trans (mul_le_mul_right hb _)
    rw [mul_comm] at this
    exact_mod_cast this
  calc _ ≤ C * (ht (h * κ⁻¹) : ℝ) ^ k := h3
    _ ≤ max C 0 * ((B : ℝ) * ht h) ^ k := by gcongr; exact le_max_left _ _
    _ = _ := by rw [mul_pow, mul_assoc]
