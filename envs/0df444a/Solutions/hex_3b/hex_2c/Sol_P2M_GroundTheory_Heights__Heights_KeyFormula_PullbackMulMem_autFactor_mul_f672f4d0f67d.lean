-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_autFactor_mul_f672f4d0f67d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:59:26.903083+00:00
-- url     : https://prove2.me/submissions/6e7ce9f8-f006-437d-86f5-3b18ae3602ff

import Mathlib
import Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
import Definitions.hex_ed.hex_45.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PPullbackMulMem
import Theorems.hex_74.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_two_dot_b_3db2e14d8a93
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
theorem _root_.solution {g : ℕ} (P : SiegelPt g) (c : HalfChar g) (N m : ℕ) (u : Fin g → ℤ)
    (z : Fin g → ℂ) :
    autFactor P c N (fun i => (m : ℤ) * u i) ((m : ℂ) • z) = autFactor P c (N * m ^ 2) u z := by
  obtain ⟨s, hs⟩ := two_dot_b c u
  obtain ⟨r, hr⟩ := even_pred_mul m
  unfold autFactor
  simp only [intVec_mul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, dotProduct_add,
    smul_eq_mul]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨(N : ℤ) * r * s, ?_⟩
  push_cast
  linear_combination (2 * π * I * N * (intVec u ⬝ᵥ c.b)) * hr + (2 * π * I * N * r) * hs
end GroundTheory.Heights₂.Heights.KeyFormula.PullbackMulMem
