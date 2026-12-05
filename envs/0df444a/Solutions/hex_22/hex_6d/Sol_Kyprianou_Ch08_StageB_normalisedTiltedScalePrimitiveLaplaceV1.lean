-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.normalisedTiltedScalePrimitiveLaplaceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:13:25.847388+00:00
-- url     : https://prove2.me/submissions/79906733-fdd2-41a7-876b-94320b46e73e

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_9f.hex_40.Thm_AvramDividend_Classical_positive_laplace_interval_primitive_real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (ψ W : ℝ → ℝ) (q θ d : ℝ) (hθ : 0 < θ)
    (hΦ : Phi ψ q < θ) (hQ : IsQScale ψ q W)
    (hDom : IsScaleTransformDomainBridge ψ q) :
    let F := fun x : ℝ => Real.exp (-θ*x) * W x
    let U := fun x : ℝ => d * (F x + θ * ∫ s in (0 : ℝ)..x, F s)
    ∀ b : ℝ, 0 < b →
      IntegrableOn (fun x => Real.exp (-b*x) * U x) (Ioi 0) volume ∧
      (∫ x in Ioi (0 : ℝ), Real.exp (-b*x) * U x) =
        d * (θ+b) / (b * (ψ (θ+b) - q)) := by
  dsimp only
  let F := fun x : ℝ => Real.exp (-θ*x) * W x
  let U := fun x : ℝ => d * (F x + θ * ∫ s in (0 : ℝ)..x, F s)
  intro b hb
  have hpos := add_pos hθ hb
  have hφb : Phi ψ q < θ+b := hΦ.trans_le (le_add_of_nonneg_right hb.le)
  have hQb := hQ.2.2.2.2.2 _ hpos.le hφb
  have hden : 0 < ψ (θ+b) - q := sub_pos.mpr ((hDom.2 _ hpos.le).1 hφb)
  have heF : (fun x => Real.exp (-b*x) * F x) =
      (fun x => Real.exp (-(θ+b)*x) * W x) := by
    funext x
    rw [show -(θ+b)*x = (-b*x)+(-θ*x) by ring, Real.exp_add]
    dsimp [F]
    ring
  have hFI : IntegrableOn (fun x => Real.exp (-b*x) * F x) (Ioi 0) volume :=
    heF.symm ▸ hQb.1
  have hFE : (∫ x in Ioi (0 : ℝ), Real.exp (-b*x) * F x) = (ψ (θ+b) - q)⁻¹ := by
    rw [heF]
    exact hQb.2
  have hP := AvramDividend.Classical.positive_laplace_interval_primitive_real F b hb (by
    simpa only [neg_mul] using hFI)
  have heU : (fun x => Real.exp (-b*x) * U x) =
      (fun x => d * (Real.exp (-b*x) * F x +
        θ * (Real.exp (-(b*x)) * ∫ s in (0 : ℝ)..x, F s))) := by
    funext x
    dsimp [U]
    simp only [neg_mul]
    ring
  have hPI := hP.1.const_mul θ
  have hI := (hFI.add hPI).const_mul d
  refine ⟨heU.symm ▸ hI, ?_⟩
  have hPE : (∫ x in Ioi (0 : ℝ), Real.exp (-(b*x)) * (∫ s in (0 : ℝ)..x, F s)) =
      (ψ (θ+b) - q)⁻¹ / b := by
    rw [hP.2]
    simpa only [neg_mul] using congrArg (fun z : ℝ => z / b) hFE
  rw [heU, integral_const_mul _ _, integral_add hFI hPI, integral_const_mul _ _, hPE, hFE]
  field_simp [hb.ne', hden.ne'] <;> ring
