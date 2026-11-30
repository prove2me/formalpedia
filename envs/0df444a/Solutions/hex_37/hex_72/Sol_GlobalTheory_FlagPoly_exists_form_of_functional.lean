-- Prove2me | solution 1 for GlobalTheory.FlagPoly.exists_form_of_functional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:47:16.680572+00:00
-- url     : https://prove2.me/submissions/56ace515-e946-45f4-95df-ac5a12d1126a

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_60.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormOfFunctional

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly
namespace GlobalTheory.FlagPoly
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (d : ℕ) (Φ : Pol ι N →ₗ[ℝ] ℝ), ∃ P : Pol ι N, P.IsHomogeneous d ∧ ∀ lam : ι → Fin N → ℝ, ev lam P = Φ (linRoot lam ^ d) := by
  intro ι _ _ N d
  induction d with
  | zero =>
    intro Φ
    refine ⟨C (Φ 1), isHomogeneous_C _ _, fun lam => ?_⟩
    simp [ev]
  | succ d ih =>
    intro Φ
    choose P hP hev using fun x : ι × Fin N => ih (Φ ∘ₗ LinearMap.mulLeft ℝ (-X x : Pol ι N))
    refine ⟨∑ x, X x * P x, ?_, fun lam => ?_⟩
    · refine IsHomogeneous.sum _ _ _ fun x _ => ?_
      have := (isHomogeneous_X ℝ x).mul (hP x)
      rwa [add_comm] at this
    · have h1 : linRoot lam ^ (d + 1) = ∑ x : ι × Fin N, lam x.1 x.2 • (-X x * linRoot lam ^ d) := by
        have h0 : linRoot lam = ∑ x : ι × Fin N, lam x.1 x.2 • (-X x : Pol ι N) := by
          simp [linRoot, smul_eq_C_mul]
        rw [pow_succ']
        conv_lhs => enter [1]; rw [h0]
        rw [Finset.sum_mul]
        simp only [smul_mul_assoc]
      rw [h1, map_sum]
      unfold ev
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have := hev x lam
      unfold ev at this
      rw [map_mul, this, map_smul, eval_X]
      simp
end GlobalTheory.FlagPoly
