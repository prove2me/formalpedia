-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_perFactor_mul_54376e611249
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:07:26.701459+00:00
-- url     : https://prove2.me/submissions/b75565f0-5e05-4d9a-8a99-4343c5d25b08

import Mathlib
import Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
import Definitions.hex_ed.hex_45.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PPullbackMulMem
import Theorems.hex_6a.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_two_a_dot_1ed388d885eb
import Theorems.hex_c2.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_even_pred_mul_86460097f117
import Theorems.hex_7f.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_intVec_mul_4519611864cd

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
open Complex Matrix Real
noncomputable section
open GroundTheory.Heights₂.Heights.KeyFormula.PullbackMulMem
namespace GroundTheory.Heights₂.Heights.KeyFormula.PullbackMulMem
theorem _root_.solution {g : ℕ} (c : HalfChar g) (N m : ℕ) (v : Fin g → ℤ) :
    perFactor c N (fun i => (m : ℤ) * v i) = perFactor c (N * m ^ 2) v := by
  obtain ⟨s, hs⟩ := two_a_dot c v
  obtain ⟨r, hr⟩ := even_pred_mul m
  unfold perFactor
  rw [intVec_mul, dotProduct_smul, smul_eq_mul, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-((N : ℤ) * r * s), ?_⟩
  push_cast
  linear_combination (-2 * π * I * N * (c.a ⬝ᵥ intVec v)) * hr + (-2 * π * I * N * r) * hs
end GroundTheory.Heights₂.Heights.KeyFormula.PullbackMulMem
