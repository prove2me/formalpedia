-- Prove2me | Definitions.hex_3c.hex_47.Def_MUT_MemoryKernels
-- name    : MUT_MemoryKernels
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:01:58.292477+00:00
-- url     : https://prove2.me/theorems/3c47aa7a-1d06-5907-89e0-bfe38104eb19
-- title:
--   Exponential memory kernels and causal convolution
-- statement:
--   These total functions define a finite exponential-sum scalar kernel, its causal convolution from time zero, and the corresponding initially empty auxiliary memory states. Claims restrict to nonnegative times.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), explicitly specified mathematical extension (2026-12-02). https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . Assumptions and restricted model are reproduced in the proposal.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Ring.Finset
open scoped BigOperators
noncomputable section
namespace MindUploadingTheory
def expMemoryKernel {m : ℕ} (a b beta : Fin m → ℝ) (t : ℝ) : ℝ :=
  ∑ j, a j * Real.exp (-beta j * t) * b j
def memoryConvolution (K u : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..t, K (t-s) * u s
def expMemoryState (beta b : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..t, Real.exp (-beta * (t-s)) * b * u s
end MindUploadingTheory


