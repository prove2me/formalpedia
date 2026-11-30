-- Prove2me | solution 1 for norm_duhamel_integrand_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:26:04.422722+00:00
-- url     : https://prove2.me/submissions/02df823e-1f1b-4275-9b8d-5776e4f03e0b

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_e8.hex_bf.Thm_coefAng_eq
public import Theorems.hex_01.hex_8b.Thm_coefOf_sub
public import Theorems.hex_83.hex_39.Thm_coefOf_smul
public import Theorems.hex_d5.hex_31.Thm_norm_coefOf_le
public import Theorems.hex_27.hex_56.Thm_circ_mem_ball
public import Theorems.hex_73.hex_03.Thm_holW_mem_unitary


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {r s t : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) (ht : t ∈ Icc 0 (2 * π)) :
    ‖star (holW G k r t) * (coefAng G k s t - coefAng G k r t) * holW G k s t -
        (s - r : ℂ) • (star (holW G k r t) * coefOf k (dMix G r t) * holW G k r t)‖ ≤
      2 * |k| * ‖dAng G s t - dAng G r t - (s - r) * dMix G r t‖ +
        2 * |k| * ‖dAng G s t - dAng G r t‖ * ‖holW G k s t - holW G k r t‖ := by
  have hru := holW_mem_unitary k isOpen_ball hG (circ_mem_ball hr) ht
  have heq : star (holW G k r t) * (coefAng G k s t - coefAng G k r t) * holW G k s t -
        (s - r : ℂ) • (star (holW G k r t) * coefOf k (dMix G r t) * holW G k r t) =
      star (holW G k r t) * coefOf k (dAng G s t - dAng G r t - (s - r) * dMix G r t) *
          holW G k r t +
        star (holW G k r t) * coefOf k (dAng G s t - dAng G r t) *
          (holW G k s t - holW G k r t) := by
    have : ((s : ℂ) - r) = ((s - r : ℝ) : ℂ) := by push_cast; ring
    rw [this, ← coefOf_sub, ← coefOf_sub, coefOf_smul, coefAng_eq, coefAng_eq]
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm]
    abel
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [CStarRing.norm_mul_mem_unitary _ hru,
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hru)]
    have : (dAng G s t - dAng G r t - (s - r) * dMix G r t) =
        (dAng G s t - dAng G r t - ((s - r : ℝ) : ℂ) * dMix G r t) := by push_cast; ring
    rw [this]
    exact norm_coefOf_le k _
  · rw [mul_assoc, CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hru)]
    exact (norm_mul_le _ _).trans (by gcongr; exact norm_coefOf_le k _)
