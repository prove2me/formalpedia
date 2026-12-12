-- Prove2me | Definitions.hex_25.hex_38.Def_MUT_ControlledLumping
-- name    : MUT_ControlledLumping
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T17:52:02.320354+00:00
-- url     : https://prove2.me/theorems/25381b92-ffed-57dc-b248-82bfe8f6e6f4
-- title:
--   Finite controlled kernels, block masses, and observation-word probabilities
-- statement:
--   A finite probability vector is nonnegative with total mass one. A controlled kernel supplies such a vector for each source state and input. Block mass sums transitions into a retained-state fiber; strong lumpability requires equality of these masses for states in the same fiber. The initial law is pushed forward by summing fiber masses. Finite observation-word probabilities sum the initial state, then input choices and hidden transitions; the policy at each transition receives the full observation history available so far. The empty word has probability one.
-- source:
--   https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/blob/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book/chapters/01-foundations.md, §K05; https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/blob/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book/chapters/02-mathematics-information-learning.md, §A01-L1; https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/blob/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book/chapters/03-physics-biology-neuroscience.md, §B13-L2. These are the exact controlled finite-model source statements. Related background only: https://arxiv.org/html/0710.1986v2, §2, Theorem 1 and equation (1).

import Definitions.hex_45.hex_9c.Def_MUT_FiniteLaws
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

noncomputable section

namespace MindUploadingTheory

def controlledKernel {S A : Type} [Fintype S] (P : A → S → S → ℝ) : Prop :=
  ∀ a s, IsFiniteLaw (P a s)

def blockMass {S A W : Type} [Fintype S] [DecidableEq W]
    (P : A → S → S → ℝ) (ω : S → W) (a : A) (s : S) (w : W) : ℝ :=
  ∑ t, if ω t = w then P a s t else 0

def stronglyLumpable {S A W : Type} [Fintype S] [DecidableEq W]
    (P : A → S → S → ℝ) (ω : S → W) : Prop :=
  ∀ a s t, ω s = ω t → ∀ w, blockMass P ω a s w = blockMass P ω a t w

def lumpedInitial {S W : Type} [Fintype S] [DecidableEq W]
    (ω : S → W) (μ : S → ℝ) (w : W) : ℝ :=
  ∑ s, if ω s = w then μ s else 0

def controlledTraceTail {S A Y : Type} [Fintype S] [Fintype A] [DecidableEq Y]
    (P : A → S → S → ℝ) (obs : S → Y) (π : List Y → A → ℝ) :
    S → List Y → List Y → ℝ
  | _, _, [] => 1
  | s, history, y :: ys =>
      ∑ a, π history a * ∑ t, P a s t *
        (if obs t = y then controlledTraceTail P obs π t (history ++ [y]) ys else 0)

def observedTraceLaw {S A Y : Type} [Fintype S] [Fintype A] [DecidableEq Y]
    (P : A → S → S → ℝ) (obs : S → Y) (μ : S → ℝ)
    (π : List Y → A → ℝ) : List Y → ℝ
  | [] => 1
  | y :: ys => ∑ s, μ s *
      (if obs s = y then controlledTraceTail P obs π s [y] ys else 0)

end MindUploadingTheory


