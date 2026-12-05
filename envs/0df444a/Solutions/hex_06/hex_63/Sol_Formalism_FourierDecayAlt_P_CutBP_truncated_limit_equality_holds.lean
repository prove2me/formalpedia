-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.truncated_limit_equality_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:25:37.959018+00:00
-- url     : https://prove2.me/submissions/7af0983f-5f4d-4c60-a0b3-8317c962341c

import Definitions.hex_eb.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBP
import Definitions.hex_3e.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGerm
import Definitions.hex_61.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimE
import Theorems.hex_e5.hex_d7.Thm_Formalism_FourierDecayAlt_P_CutBP_limE_of_parts
import Theorems.hex_b1.hex_4e.Thm_Formalism_FourierDecayAlt_P_CutBP_truncated_limit_evaluation_holds
import Theorems.hex_07.hex_a1.Thm_Formalism_FourierDecayAlt_P_CutBP_truncated_limit_positivity_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
theorem solution (hA : P5.ThmPActual) (p : KB.Pl P Wp Wq) (nn : ℝ → ℝ) {χ : ℝ → ℝ} (hχ : C6.IsCut0 χ)
    (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (Y : Finset ℝ) (N : ℕ) (hnn : ∀ y, 0 ≤ nn y)
    (hF : KB.CptCoef p.T.base F) (hBd : LimBd p nn F Y N) : LimE p nn χ F Y N := by
  exact limE_of_parts p nn χ F Y N hnn (truncated_limit_evaluation_holds p hχ hF Y N) (truncated_limit_positivity_holds hA p hF Y N) hBd
