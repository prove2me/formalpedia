-- Prove2me | solution 1 for GlobalTheory.FlagPoly.WallDiv.exists_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:07:09.348853+00:00
-- url     : https://prove2.me/submissions/8aabbe6d-9831-4d33-9515-97bd4f656e22

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XSubXDvdOfVanishOnOpenHyperplane
import Definitions.hex_57.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnWallsDivisible
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_FlagPoly_WallDiv_delPol_homog

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.WallDiv
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagPoly.WallDiv
theorem _root_.solution {P : Pol ι N} (hP : P.IsHomogeneous (dimFl ι N + 1)) (h : delPol ι N ∣ P) :
    ∃ c : ι × Fin N → ℝ, P = delPol ι N * ∑ x, c x • X x := by
  obtain ⟨l, rfl⟩ := h
  letI := (MvPolynomial.gradedAlgebra : GradedAlgebra (homogeneousSubmodule (ι × Fin N) ℝ))
  have h1 := DirectSum.coe_decompose_mul_add_of_left_mem (homogeneousSubmodule (ι × Fin N) ℝ)
    (b := l) (j := 1) ((mem_homogeneousSubmodule _ _).2 (delPol_homog (ι := ι) (N := N)))
  rw [DirectSum.decompose_of_mem_same _ ((mem_homogeneousSubmodule _ _).2 hP)] at h1
  have h2 := (DirectSum.decompose (homogeneousSubmodule (ι × Fin N) ℝ) l 1).2
  generalize (DirectSum.decompose (homogeneousSubmodule (ι × Fin N) ℝ) l 1 : Pol ι N) = m at h1 h2
  rw [homogeneousSubmodule_one_eq_span_X, Submodule.mem_span_range_iff_exists_fun] at h2
  obtain ⟨c, rfl⟩ := h2
  exact ⟨c, h1⟩
end GlobalTheory.FlagPoly.WallDiv
