-- Prove2me | solution 1 for Annulus.volume_hull_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:20:40.658127+00:00
-- url     : https://prove2.me/submissions/28874d85-471e-4011-85d0-d3753794f95f

module
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Theorems.hex_c0.hex_bd.Thm_Annulus_rect_mem_hull
public import Theorems.hex_fd.hex_e5.Thm_Annulus_J_smul_J
public import Theorems.hex_44.hex_e5.Thm_Annulus_norm_neg_smul_J
public import Theorems.hex_22.hex_ce.Thm_Annulus_kRho_pos
public import Theorems.hex_b5.hex_c0.Thm_Annulus_le_volume_of_frame_rect


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution {P Q : Plank} (hP : |P.mid| ≤ 7 / 100 * kRho) (hQ : |Q.mid| ≤ 3 / 4 * kRho)
    {c : Plane} (hcP : c ∈ P.centerLine) (hcQ : c ∈ Q.centerLine)
    (hs : 0 < |inner ℝ (J P.n) Q.n|) :
    ENNReal.ofReal (132 / 1000 * kRho ^ 2 * |inner ℝ (J P.n) Q.n|) ≤ volume (hull P Q) := by
  obtain ⟨σ, hσ, hrect⟩ := rect_mem_hull hP hQ hcP hcQ hs
  have hρ := kRho_pos
  have h := le_volume_of_frame_rect (c := P.mid • P.n) (norm_neg_smul_J hσ P.norm_n)
    (S := hull P Q) (a := -(3 / 5 * kRho)) (b := 3 / 5 * kRho) (a' := 0)
    (b' := 11 / 100 * kRho * |inner ℝ (J P.n) Q.n|) (by linarith) (fun p hp1 hp2 => by
      have hu : |-σ * p.1| ≤ 3 / 5 * kRho := by
        rw [abs_mul, abs_neg]
        rcases hσ with rfl | rfl <;> simp [abs_le] <;> constructor <;> linarith [hp1.1, hp1.2]
      have := hrect (-σ * p.1) p.2 hu hp2.1 hp2.2
      simp only [frame, J_smul_J]
      convert this using 1
      rw [smul_smul, smul_smul]
      module)
  refine le_trans (le_of_eq ?_) h
  congr 1; ring
end Annulus
