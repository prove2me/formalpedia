-- Prove2me | Definitions.hex_45.hex_9c.Def_MUT_FiniteLaws
-- name    : MUT_FiniteLaws
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T17:48:28.823375+00:00
-- url     : https://prove2.me/theorems/459c0e27-f2bc-5ecc-b108-134c78059005
-- title:
--   Finite probability laws, total variation and mixtures
-- statement:
--   A finite law is a real-valued weight function with nonnegative entries summing to one. Total variation is one half the sum of absolute differences. A channel output and a mixture are the indicated weighted finite sums. These formulas are defined for arbitrary weights, while all probability theorems explicitly require normalization.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), K01/K02/K06/K18; finite probability conventions. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU ; pinned source: https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . This proposal explicitly selects the finite-alphabet formulation.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

open scoped BigOperators

noncomputable section

namespace MindUploadingTheory

def IsFiniteLaw {X : Type} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def finiteTV {X : Type} [Fintype X] (p q : X → ℝ) : ℝ :=
  (∑ x, |p x - q x|) / 2

def finiteChannelOutput {X Y : Type} [Fintype X]
    (p : X → ℝ) (K : X → Y → ℝ) (y : Y) : ℝ :=
  ∑ x, p x * K x y

def finiteMixture {R Y : Type} [Fintype R]
    (ρ : R → ℝ) (p : R → Y → ℝ) (y : Y) : ℝ :=
  ∑ r, ρ r * p r y

end MindUploadingTheory


