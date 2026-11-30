-- Prove2me | solution 1 for GlobalTheory.FlagPoly.CoinvTop.rename_mem_pSumIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:47:20.300387+00:00
-- url     : https://prove2.me/submissions/87165325-e61c-4cd5-9825-c42fb76a9814

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_e1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighDegreeInPowerSumIdealStatement
import Definitions.hex_0d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSumDecompositionHomogeneous
import Theorems.hex_45.hex_41.Thm_GlobalTheory_FlagPoly_CoinvTop_pSum_mem_pSumIdeal
import Theorems.hex_5e.hex_e3.Thm_GlobalTheory_T_high_degree_in_power_sum_ideal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.CoinvTop
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagPoly.CoinvTop
theorem _root_.solution (τ : ι) {d : ℕ} {P : MvPolynomial (Fin N) ℝ} (hP : P.IsHomogeneous d)
    (hd : N * (N - 1) / 2 < d) : rename (fun i => (τ, i)) P ∈ pSumIdeal ι N := by
  have h := GlobalTheory.T.high_degree_in_power_sum_ideal N d P hP hd
  have hle : Ideal.span ((fun k => psum (Fin N) ℝ k) '' Set.Icc 1 N) ≤
      (pSumIdeal ι N).comap (rename (R := ℝ) (fun i : Fin N => (τ, i))) := by
    rw [Ideal.span_le]
    rintro _ ⟨k, hk, rfl⟩
    have : rename (R := ℝ) (fun i : Fin N => (τ, i)) (psum (Fin N) ℝ k) = pSum τ k := by
      simp [psum, pSum]
    simp only [SetLike.mem_coe, Ideal.mem_comap]
    rw [this]
    exact pSum_mem_pSumIdeal τ hk
  exact hle h
end GlobalTheory.FlagPoly.CoinvTop
