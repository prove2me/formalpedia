-- Prove2me | solution 1 for GlobalTheory.FlagPoly.CoinvTop.homogeneousComponent_mul_of_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:29:33.400278+00:00
-- url     : https://prove2.me/submissions/5a29799a-7e29-493a-9d01-779211a3c10a

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_e1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighDegreeInPowerSumIdealStatement
import Definitions.hex_0d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSumDecompositionHomogeneous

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
namespace GlobalTheory.FlagPoly.CoinvTop
theorem _root_.solution {σ : Type} {k : ℕ} (n : ℕ) {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous k)
    (Q : MvPolynomial σ ℝ) :
    homogeneousComponent n (P * Q) = if k ≤ n then P * homogeneousComponent (n - k) Q else 0 := by
  classical
  letI := MvPolynomial.gradedAlgebra (σ := σ) (R := ℝ)
  have h := DirectSum.coe_decompose_mul_of_left_mem (homogeneousSubmodule σ ℝ) (a := P) (b := Q) n
    ((mem_homogeneousSubmodule k P).2 hP)
  have e : ∀ (m : ℕ) (R : MvPolynomial σ ℝ),
      ((DirectSum.decompose (homogeneousSubmodule σ ℝ) R m : homogeneousSubmodule σ ℝ m) : MvPolynomial σ ℝ)
        = homogeneousComponent m R := fun m R => MvPolynomial.decomposition.decompose'_apply R m
  rw [e, e] at h
  exact h
end GlobalTheory.FlagPoly.CoinvTop
