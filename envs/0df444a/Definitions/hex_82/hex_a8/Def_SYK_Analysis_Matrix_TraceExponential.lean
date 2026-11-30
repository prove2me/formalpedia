-- Prove2me | Definitions.hex_82.hex_a8.Def_SYK_Analysis_Matrix_TraceExponential
-- name    : SYK_Analysis_Matrix_TraceExponential
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:31:37.855438+00:00
-- url     : https://prove2.me/theorems/82a86000-fe7b-5295-af9c-ca507655dd37
-- title:
--   Trace Exponential
-- statement:
--   Definitions and structural lemmas for Trace Exponential, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExponential.lean

module
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_d3.hex_2c.Def_SYK_Analysis_Matrix_SingularValues
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
set_option autoImplicit false
noncomputable section
open scoped BigOperators InnerProductSpace
namespace SYK.MatrixAnalysis.PositiveTrace
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
end SYK.MatrixAnalysis.PositiveTrace
open scoped Matrix.Norms.L2Operator
namespace SYK.MatrixAnalysis.ExpAux
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
section
open scoped ComplexOrder
end
end SYK.MatrixAnalysis.ExpAux
namespace SYK.MatrixAnalysis.SVDAux
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
open Polynomial
noncomputable def sv (T : E →ₗ[𝕜] E) (i : Fin (Module.finrank 𝕜 E)) : ℝ :=
  T.singularValues i
end SYK.MatrixAnalysis.SVDAux
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator
open MeasureTheory
namespace SYK.MatrixAnalysis
namespace Schatten
variable {𝕜 E : Type*}
  [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
noncomputable def powerSum (p : ℝ) (T : E →ₗ[𝕜] E) : ℝ :=
  T.singularValues.sum fun _ s => s ^ p
noncomputable def normalizedNorm (p : ℝ) (T : E →ₗ[𝕜] E) : ℝ :=
  (powerSum p T / (Module.finrank 𝕜 E : ℝ)) ^ (1 / p)
end Schatten
namespace SchattenAux
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
end SchattenAux
section
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
end
section
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
@[expose] noncomputable def normalizedTrace (A : Matrix n n 𝕜) : 𝕜 :=
  (Fintype.card n : 𝕜)⁻¹ * A.trace
noncomputable def normalizedTraceCLM : Matrix n n 𝕜 →L[𝕜] 𝕜 :=
  (Fintype.card n : 𝕜)⁻¹ • (Matrix.traceLinearMap n 𝕜 𝕜).toContinuousLinearMap
noncomputable def normalizedSchattenNorm (p : ℝ) (A : Matrix n n 𝕜) : ℝ :=
  Schatten.normalizedNorm p (Matrix.toEuclideanLin A)
section WordBounds
open scoped Nat
noncomputable def conjDiag (H : Matrix n n 𝕜) (hH : H.IsHermitian) (ν : n → ℝ) :
    Matrix n n 𝕜 :=
  (↑hH.eigenvectorUnitary : Matrix n n 𝕜) * Matrix.diagonal (fun j => (ν j : 𝕜)) *
    star (↑hH.eigenvectorUnitary : Matrix n n 𝕜)
section
open scoped ComplexOrder
end
end WordBounds
end
end SYK.MatrixAnalysis


