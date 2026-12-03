-- Prove2me | solution 1 for GlobalTheory.kaFrame_of_delta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:03:01.165757+00:00
-- url     : https://prove2.me/submissions/bb0711d3-386f-4a5c-8d06-2a8b9a024c21

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_77.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OrthoStatementPf
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_c3.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpCStatementPfA
import Definitions.hex_c0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_KaFrameOfDelta
import Theorems.hex_b1.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IC_orth_mem_dom
import Theorems.hex_8b.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoS_dom_lact
import Theorems.hex_20.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ortho_holds
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory
private theorem lact_rmul_torus_haar_measure {r : ℕ} {Ψ : Finset (E →+* ℂ)} (γ : GL (Fin r) E) (y b : Frame Ψ r) :
    lact γ (rmul y b) = rmul (lact γ y) b := by
  funext τ
  exact (Matrix.mul_assoc ((γ : Matrix (Fin r) (Fin r) E).map τ.1) (mat y τ) (mat b τ)).symm
end GlobalTheory
end

set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {r : ℕ} (X : Data E r) (x0 : Frame X.Ψ r) (bb : ℝ) (hbb : 0 < bb)
    (δ : Frame X.Ψ r → ℝ) (h0 : ∀ x, 0 ≤ δ x) (hm : Measurable δ)
    (hpos : ∀ x ∈ X.dom, 0 < δ x ∧ δ x ≤ 1)
    (hinv : ∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r, δ (rmul x b) = δ x)
    (hch : ∀ z ∈ OmF X x0, δ (cpt X x0 z) = Real.exp (-rhF X x0 z))
    (hloc : ∃ ρ C : ℝ, 0 < ρ ∧ ∀ x, IsOrth X x → ∀ z : V (nd X), ‖z‖ < ρ → δ (cpt X x z) ≤ C * δ x)
    (hsum : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x, IsOrth X x →
      ∑' γ : X.Γ, ENNReal.ofReal (δ (lact γ.1 x) ^ (bb / 2)) ≤ C) :
    ∃ κ : Frame X.Ψ r → ℝ, Measurable κ ∧ (∀ x ∈ X.dom, 0 < κ x ∧ κ x ≤ 1) ∧
      (∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r, κ (rmul x b) = κ x) ∧
      (∀ z ∈ OmF X x0, κ (cpt X x0 z) = kaF X x0 bb z) ∧
      (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x ∈ X.dom,
        ∑' γ : X.Γ, ENNReal.ofReal (Real.sqrt (κ (lact γ.1 x))) ≤ C) ∧
      ∃ ρ C : ℝ, 0 < ρ ∧ ∀ x, IsOrth X x → ∀ z : V (nd X), ‖z‖ < ρ → κ (cpt X x z) ≤ C * κ x := by
  have hb0 : 0 ≤ bb := hbb.le
  refine ⟨fun x => δ x ^ bb, hm.pow_const bb, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨h1, h2⟩ := hpos x hx
    exact ⟨Real.rpow_pos_of_pos h1 bb, Real.rpow_le_one h1.le h2 hb0⟩
  · intro x hx b hb
    show δ (rmul x b) ^ bb = δ x ^ bb
    rw [hinv x hx b hb]
  · intro z hz
    show δ (cpt X x0 z) ^ bb = kaF X x0 bb z
    rw [hch z hz, kaF, ← Real.exp_mul]
    congr 1
    ring
  · obtain ⟨C, hC, hCb⟩ := hsum
    refine ⟨C, hC, fun x hx => ?_⟩
    obtain ⟨x1, hx1, b, hb, rfl⟩ := (ortho_holds (E := E)) r X x hx
    have hd1 : x1 ∈ X.dom := IC.orth_mem_dom X hx1
    calc ∑' γ : X.Γ, ENNReal.ofReal (Real.sqrt (δ (lact γ.1 (rmul x1 b)) ^ bb))
        = ∑' γ : X.Γ, ENNReal.ofReal (δ (lact γ.1 x1) ^ (bb / 2)) := by
          refine tsum_congr fun γ => ?_
          rw [lact_rmul_torus_haar_measure, hinv _ (OntoS.dom_lact X γ.2 hd1) b hb, Real.sqrt_eq_rpow,
            ← Real.rpow_mul (h0 _), show bb / 2 = bb * (1 / 2) by ring]
      _ ≤ C := hCb x1 hx1
  · obtain ⟨ρ, C, hρ, hC⟩ := hloc
    refine ⟨ρ, max C 0 ^ bb, hρ, fun x hx z hz => ?_⟩
    have h1 : δ (cpt X x z) ≤ max C 0 * δ x :=
      (hC x hx z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h0 x))
    show δ (cpt X x z) ^ bb ≤ max C 0 ^ bb * δ x ^ bb
    calc δ (cpt X x z) ^ bb ≤ (max C 0 * δ x) ^ bb := Real.rpow_le_rpow (h0 _) h1 hb0
      _ = max C 0 ^ bb * δ x ^ bb := Real.mul_rpow (le_max_right _ _) (h0 x)
end GlobalTheory
