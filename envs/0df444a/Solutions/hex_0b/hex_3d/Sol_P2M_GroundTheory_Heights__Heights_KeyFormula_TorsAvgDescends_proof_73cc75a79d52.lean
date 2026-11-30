-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_proof_73cc75a79d52
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:46:27.570853+00:00
-- url     : https://prove2.me/submissions/c4819bd1-3f51-4cf7-9e24-8bc929bafdb4

import Mathlib
import Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
import Definitions.hex_0c.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PTorsAvgDescends
import Theorems.hex_67.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_latVec_zero_left_56d70b5e2d7c
import Theorems.hex_92.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_latVec_zero_right_99665c819814
import Theorems.hex_66.hex_85.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_zero_left_f0fb796d08a9
import Theorems.hex_85.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_zero_right_c12cb22f9dc4
import Theorems.hex_d8.hex_20.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_torsAvg_eq_1c5fb0d23881
import Theorems.hex_4b.hex_22.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_term_differentiable_d016fc7966a8
import Theorems.hex_b9.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_term_periodic_023d71d5f5af
import Theorems.hex_fe.hex_95.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_term_shift_33642cd45f9e
import Theorems.hex_57.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_sum_shift_355727cb4d6f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.KeyFormula
open Complex Matrix
noncomputable section
open TorsAvgDescends RigSymForm
namespace GroundTheory.Heights₂.Heights.KeyFormula
namespace TorsAvgDescends
theorem _root_.solution : TorsAvgDescends.Statement := by
  intro P m hm N F hF
  have hF' := P.S_le _ F hF
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hS : P.S N = thetaSec P.pt P.ch N := by rw [← P.span_eq N, Submodule.span_eq]
  have hinv : ∀ u₀ v₀ z, P.torsAvg N m F (z + (m : ℂ)⁻¹ • P.latVec u₀ v₀) =
      P.autL N u₀ v₀ ((m : ℂ) • z) * P.torsAvg N m F z := by
    intro u₀ v₀ z
    have inner : ∀ x : Fin P.g → ℤ, ∑ v : Fin P.g → Fin m, term P N m F x (torsIdx v + v₀) z =
        ∑ v : Fin P.g → Fin m, term P N m F x (torsIdx v) z := fun x =>
      sum_shift hm (fun y => term P N m F x y z) (fun y k => by
        have := term_periodic P hmC hF' x y 0 k z; rwa [smul_zero, add_zero] at this) v₀
    have outer := sum_shift hm (fun x => ∑ v : Fin P.g → Fin m, term P N m F x (torsIdx v) z)
      (fun x k => Finset.sum_congr rfl fun v _ => by
        have := term_periodic P hmC hF' x (torsIdx v) k 0 z; rwa [smul_zero, add_zero] at this) u₀
    have hsum : ∑ u : Fin P.g → Fin m, ∑ v : Fin P.g → Fin m,
        term P N m F (torsIdx u + u₀) (torsIdx v + v₀) z =
        ∑ u : Fin P.g → Fin m, ∑ v : Fin P.g → Fin m, term P N m F (torsIdx u) (torsIdx v) z :=
      (Finset.sum_congr rfl fun u _ => inner _).trans outer
    rw [torsAvg_eq, torsAvg_eq]
    simp only [term_shift P hmC, ← Finset.mul_sum]
    rw [hsum]; ring
  have hd : Differentiable ℂ (P.torsAvg N m F) := by
    rw [show P.torsAvg N m F = fun z => ((m : ℂ) ^ (2 * P.g))⁻¹ * ∑ u : Fin P.g → Fin m,
      ∑ v : Fin P.g → Fin m, term P N m F (torsIdx u) (torsIdx v) z from funext (torsAvg_eq P N m F)]
    exact (Differentiable.fun_sum fun u _ => Differentiable.fun_sum fun v _ =>
      term_differentiable P N m hF'.1 _ _).const_mul _
  refine ⟨fun w => P.torsAvg N m F ((m : ℂ)⁻¹ • w), ?_, fun z => by simp only [inv_smul_smul₀ hmC]⟩
  rw [hS]
  have hd' : Differentiable ℂ (fun w : Fin P.g → ℂ => P.torsAvg N m F ((m : ℂ)⁻¹ • w)) :=
    hd.comp (differentiable_id.const_smul ((m : ℂ)⁻¹))
  refine ⟨hd', fun v w => ?_, fun u w => ?_⟩
  · have := hinv 0 v ((m : ℂ)⁻¹ • w)
    rw [smul_inv_smul₀ hmC, autL_zero_left, latVec_zero_left] at this
    simpa only [smul_add] using this
  · have := hinv u 0 ((m : ℂ)⁻¹ • w)
    rw [smul_inv_smul₀ hmC, autL_zero_right, latVec_zero_right] at this
    simpa only [smul_add] using this
end TorsAvgDescends
end GroundTheory.Heights₂.Heights.KeyFormula
