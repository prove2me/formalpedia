-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.orthogonal_cases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:50:30.353324+00:00
-- url     : https://prove2.me/submissions/410735d4-7e16-4aa5-967c-69a1adac060a

import Mathlib
import Definitions.hex_f5.hex_e4.Def_GroundTheory_AutomorphicForms_GL2Classical_Cuspidal
import Definitions.hex_aa.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_HasModerateGrowthZero
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Set Filter Topology
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution {a b c d : ℝ} (h1 : a ^ 2 + b ^ 2 = 1) (h2 : c ^ 2 + d ^ 2 = 1)
    (h3 : a * c + b * d = 0) : (c = -b ∧ d = a) ∨ (c = b ∧ d = -a) := by
  have hc : c = -b * (a * d - b * c) := by linear_combination (-c) * h1 + a * h3
  have hd : d = a * (a * d - b * c) := by linear_combination (-d) * h1 + b * h3
  have hsq : c ^ 2 + d ^ 2 = (a * d - b * c) ^ 2 * (a ^ 2 + b ^ 2) := by
    linear_combination (c - b * (a * d - b * c)) * hc + (d + a * (a * d - b * c)) * hd
  have hD : (a * d - b * c - 1) * (a * d - b * c + 1) = 0 := by
    rw [h1, mul_one, h2] at hsq
    linear_combination -hsq
  rcases mul_eq_zero.1 hD with h | h
  · have h' : a * d - b * c = 1 := by linarith
    exact Or.inl ⟨by rw [hc, h', mul_one], by rw [hd, h', mul_one]⟩
  · have h' : a * d - b * c = -1 := by linarith
    exact Or.inr ⟨by rw [hc, h']; ring, by rw [hd, h']; ring⟩
end GroundTheory.Automorphic.GL2Classical
