-- Prove2me | Definitions.hex_35.hex_18.Def_Chemotaxis_Paper3_StaticWAEvalTransfer
-- name    : Chemotaxis_Paper3_StaticWAEvalTransfer
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:56:51.423061+00:00
-- url     : https://prove2.me/theorems/3518d927-588b-547a-b363-b0c826ffb0db
-- title:
--   Period-two Fourier evaluation and cosine coefficients
-- statement:
--   For every order $r\in\mathbb N$, a weighted Wiener sequence $a=(a_n)_{n\in\mathbb Z}$ is evaluated at $x\in\mathbb R$ by taking the real part of its period-two Fourier synthesis. For real even coefficients, the associated cosine coefficients are indexed by $k\in\mathbb N$ and are defined by
--
--   $$
--   f_a(x)=\operatorname{Re}\sum_{n\in\mathbb Z}a_n e^{i\pi nx},\qquad c_k=\begin{cases}\operatorname{Re}a_0 & k=0,\\[3pt]2\operatorname{Re}a_k & k\ge1.\end{cases}
--   $$
--
--   These definitions connect bilateral Fourier data to real-valued spatial evaluation and give the cosine normalization that leaves the zero mode undoubled and combines each positive mode with its negative counterpart.
-- source:
--   Chemotaxis/Paper3/StaticWAEvalTransfer.lean, lines 42-69, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ef.hex_a4.Def_Chemotaxis_Paper3_StaticWAEvenReal
import Definitions.hex_7a.hex_98.Def_Chemotaxis_Wiener_WeightedL1EvalDeriv
import Mathlib

set_option maxSynthPendingDepth 3

section
open scoped BigOperators
noncomputable section
namespace Chemotaxis.M3Counterexample
open Chemotaxis.Wiener
/-- Real part of the period-two Wiener synthesis on the ambient real line. -/
def staticEval {r : ℕ} (a : WA r) (x : ℝ) : ℝ :=
  (WA.evalC (WA.toZero a) (x : WA.Circ)).re
/-- Cosine coefficients associated with an even-real bilateral sequence. -/
def staticCosCoeff {r : ℕ} (a : EvenRealWA r) (k : ℕ) : ℝ :=
  if k = 0 then (a.1.toFun 0).re else 2 * (a.1.toFun (k : ℤ)).re
@[simp]
theorem staticCosCoeff_zero {r : ℕ} (a : EvenRealWA r) :
    staticCosCoeff a 0 = (a.1.toFun 0).re := by
  simp [staticCosCoeff]
end Chemotaxis.M3Counterexample
end
end


