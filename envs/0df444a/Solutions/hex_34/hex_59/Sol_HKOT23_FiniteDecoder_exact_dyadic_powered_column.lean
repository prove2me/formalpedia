-- Prove2me | solution 1 for HKOT23.FiniteDecoder.exact_dyadic_powered_column
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T10:41:52.594643+00:00
-- url     : https://prove2.me/submissions/a25516e8-7272-4229-ae30-c7eef78aa8fe

import Mathlib
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Definitions.hex_00.hex_ae.Def_Section5Verified_Section5PowerColumnRecovery
import Theorems.hex_2d.hex_68.Thm_section5_integer_power_operator
import Theorems.hex_53.hex_91.Thm_section5_dyadic_max_score_column

set_option autoImplicit false
set_option linter.all false

open Matrix ContinuousLinearMap InnerProductSpace

theorem solution {d : ℕ} (T : Section5IntegerMatrix d) (q v : ℕ) (j : Fin d)
    (hj : ∀ i, (T.power v).columnScore i ≤ (T.power v).columnScore j) :
    let A := T.dyadicOperator q
    (∀ i, ‖(A^v) (section5_coordinate_ket i)‖ ≤ ‖(A^v) (section5_coordinate_ket j)‖) ∧
      WithLp.toLp 2 (fun i : Fin d =>
        ((T.power v).re i j : ℂ)/(2:ℂ)^(q*v) +
          Complex.I * (((T.power v).im i j : ℂ)/(2:ℂ)^(q*v))) =
        (A^v) (section5_coordinate_ket j) := by
  intro A
  refine ⟨section5_dyadic_max_score_column T q v j hj,?_⟩
  have E : A^v = ((2:ℂ)^(q*v))⁻¹ • (T.power v).operator := by
    change (((2:ℂ)^q)⁻¹ • T.operator)^v = _
    rw [smul_pow,section5_integer_power_operator,inv_pow,← pow_mul]
  rw [E]
  apply WithLp.ofLp_injective
  funext i
  have H (X : Section5IntegerMatrix d) :
      X.operator (section5_coordinate_ket j) i = (X.re i j:ℂ)+(X.im i j:ℂ)*Complex.I := by
    change ((X.toRational.toComplex) *ᵥ (section5_coordinate_ket j).ofLp) i = _
    simp [section5_coordinate_ket, Matrix.mulVec, dotProduct, Fintype.sum_ite_eq',
      Section5IntegerMatrix.toRational,Section5RationalMatrix.toComplex]
  change ((T.power v).re i j:ℂ)/(2:ℂ)^(q*v) + Complex.I * (((T.power v).im i j:ℂ)/(2:ℂ)^(q*v)) =
    ((2:ℂ)^(q*v))⁻¹ * ((T.power v).operator (section5_coordinate_ket j)) i
  rw [H]
  ring
