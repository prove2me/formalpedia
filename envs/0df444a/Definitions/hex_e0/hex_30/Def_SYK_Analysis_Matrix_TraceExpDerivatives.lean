-- Prove2me | Definitions.hex_e0.hex_30.Def_SYK_Analysis_Matrix_TraceExpDerivatives
-- name    : SYK_Analysis_Matrix_TraceExpDerivatives
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:31:56.505965+00:00
-- url     : https://prove2.me/theorems/e030096c-fafe-5409-a117-6f57dd740ec8
-- title:
--   Trace Exp Derivatives
-- statement:
--   Definitions and structural lemmas for Trace Exp Derivatives, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExpDerivatives.lean

module
public import Definitions.hex_82.hex_a8.Def_SYK_Analysis_Matrix_TraceExponential
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
set_option autoImplicit false
noncomputable section
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator
open MeasureTheory
namespace SYK.MatrixAnalysis
namespace DirectionalDerivative
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
@[expose] noncomputable def iterDirectionalFDeriv (f : E → F) : List E → E → F
  | [], x => f x
  | v :: vs, x =>
      (fderiv ℝ (fun y => iterDirectionalFDeriv f vs y) x) v
end DirectionalDerivative
noncomputable local instance realNormedSpace {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] : NormedSpace ℝ (Matrix n n 𝕜) :=
  NormedSpace.restrictScalars ℝ 𝕜 (Matrix n n 𝕜)
section
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
@[expose] noncomputable def traceExp (A : Matrix n n 𝕜) : 𝕜 :=
  normalizedTrace (NormedSpace.exp A)
end
section RealScalars
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
local instance _p2m_local_instance_b19f5eb327_88 : SMul ℝ (Matrix n n 𝕜) :=
  (NormedSpace.toModule (𝕜 := ℝ) (E := Matrix n n 𝕜)).toDistribMulAction.toMulAction.toSMul
local instance _p2m_local_instance_b19f5eb327_91 : SMul 𝕜 (Matrix n n 𝕜) :=
  (NormedSpace.toModule (𝕜 := 𝕜) (E := Matrix n n 𝕜)).toDistribMulAction.toMulAction.toSMul
local instance _p2m_local_instance_b19f5eb327_94 : IsScalarTower ℝ 𝕜 (Matrix n n 𝕜) :=
  ⟨by
    intro a b A
    ext i j
    change ((a • b : 𝕜) * A i j) = (a : 𝕜) * (b * A i j)
    rw [RCLike.real_smul_eq_coe_mul]
    ring⟩
namespace DerivAux
end DerivAux
end RealScalars
section
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
end
end SYK.MatrixAnalysis


