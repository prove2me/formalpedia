-- Prove2me | solution 1 for holW_sub_holW
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:25:08.452395+00:00
-- url     : https://prove2.me/submissions/ef789cd7-4417-4670-ac9d-d209f9393483

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_cc.hex_bc.Thm_IsAdmissiblePath_hasDerivWithinAt
public import Theorems.hex_27.hex_56.Thm_circ_mem_ball
public import Theorems.hex_8d.hex_0f.Thm_continuousOn_holW
public import Theorems.hex_47.hex_38.Thm_continuous_coefAng
public import Theorems.hex_73.hex_03.Thm_holW_mem_unitary
public import Theorems.hex_9e.hex_e4.Thm_holW_spec
public import Theorems.hex_d3.hex_2d.Thm_star_coefAng


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {r s : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (hs : s ∈ Ico (0 : ℝ) 1) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) :
    holW G k s θ - holW G k r θ = holW G k r θ * ∫ t in (0 : ℝ)..θ,
      star (holW G k r t) * (coefAng G k s t - coefAng G k r t) * holW G k s t := by
  obtain ⟨hr0, hrd⟩ := holW_spec k isOpen_ball hG (circ_mem_ball hr)
  obtain ⟨hs0, hsd⟩ := holW_spec k isOpen_ball hG (circ_mem_ball hs)
  have hru : ∀ t ∈ Icc 0 (2 * π), holW G k r t ∈ unitary (L2N →L[ℂ] L2N) := fun t ht =>
    holW_mem_unitary k isOpen_ball hG (circ_mem_ball hr) ht
  set g : ℝ → L2N →L[ℂ] L2N := fun t => star (holW G k r t) * holW G k s t with hg
  set g' : ℝ → L2N →L[ℂ] L2N := fun t =>
    star (holW G k r t) * (coefAng G k s t - coefAng G k r t) * holW G k s t with hg'
  have hgd : ∀ t ∈ Icc 0 (2 * π), HasDerivWithinAt g (g' t) (Icc 0 (2 * π)) t := by
    intro t ht
    have hd := ((hrd t ht).star).mul (hsd t ht)
    convert! hd using 1
    rw [star_mul, star_coefAng]
    simp only [hg', mul_sub, sub_mul, mul_neg, neg_mul, mul_assoc,
      neg_one_smul, neg_smul, smul_mul_assoc, mul_smul_comm, smul_eq_mul]
    have hnegmul :
        -(star (holW G k r t) * (coefAng G k r t * holW G k s t)) =
        star (holW G k r t) * (-coefAng G k r t * holW G k s t) := by
      apply ContinuousLinearMap.ext
      intro x
      simp [mul_apply_eq_comp]
    rw [sub_eq_add_neg, hnegmul]
    abel
  have hsub : Icc 0 θ ⊆ Icc 0 (2 * π) := Icc_subset_Icc_right hθ.2
  have hg'c : ContinuousOn g' (Icc 0 (2 * π)) := by
    have hWr := continuousOn_holW k hG hr
    have hWs := continuousOn_holW k hG hs
    have hCs := (continuous_coefAng k isOpen_ball hG (circ_mem_ball hs)).continuousOn
      (s := Icc 0 (2 * π))
    have hCr := (continuous_coefAng k isOpen_ball hG (circ_mem_ball hr)).continuousOn
      (s := Icc 0 (2 * π))
    exact ((continuous_star.comp_continuousOn hWr).mul (hCs.sub hCr)).mul hWs
  have hint : ∫ t in (0 : ℝ)..θ, g' t = g θ - g 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hθ.1
      (fun t ht => (hgd t (hsub ht)).continuousWithinAt.mono hsub) (fun t ht => ?_)
      ((hg'c.mono hsub).intervalIntegrable_of_Icc hθ.1)
    have ht' : t ∈ Ioo 0 (2 * π) := ⟨ht.1, ht.2.trans_le hθ.2⟩
    exact ((hgd t (Ioo_subset_Icc_self ht')).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)).hasDerivWithinAt
  have hg0 : g 0 = 1 := by simp [hg, hr0, hs0]
  rw [hint, hg0]
  simp only [hg, mul_sub, mul_one, ← mul_assoc, Unitary.mul_star_self_of_mem (hru θ hθ), one_mul]
