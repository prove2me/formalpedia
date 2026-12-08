-- Prove2me | Definitions.hex_5f.hex_00.Def_Prove2MeSteinkeZakynthinouFixedPairing
-- name    : Prove2MeSteinkeZakynthinouFixedPairing
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T03:27:35.016485+00:00
-- url     : https://prove2.me/theorems/5f00c461-13ab-53df-84f5-16ce2097f1c5
-- title:
--   Fixed-pairing conditional information and empirical accuracy for proper learners — definitions
-- statement:
--   Each selector independently chooses one of two labeled points at each fixed position. The learner returns a probability mass on actual hypothesis names. The mutual information is the uniform average of the KL divergence from the selector-conditional output mass to its selector average, using natural logarithms. Empirical error is the fraction of label mismatches.
-- source:
--   Steinke–Zakynthinou, survey framework Definition 1.1 and Conjecture 4.18, https://arxiv.org/pdf/2001.09122v3

import Mathlib

namespace Prove2MeSteinkeZakynthinouFixedPairing

abbrev Sample (n : ℕ) (X : Type*) := Fin n → X × Bool
abbrev Pool (n : ℕ) (X : Type*) := Fin n → Bool → X × Bool
abbrev Selector (n : ℕ) := Fin n → Bool

def Shatters {X H : Type*} (predict : H → X → Bool) (S : Finset X) : Prop :=
  ∀ labels : X → Bool, ∃ h : H, ∀ x ∈ S, predict h x=labels x

def VCBound {X H : Type*} (predict : H → X → Bool) (d : ℕ) : Prop :=
  ∀ S : Finset X, Shatters predict S → S.card ≤ d

def sample {n : ℕ} {X : Type*} (Z : Pool n X) (s : Selector n) : Sample n X :=
  fun i => Z i (s i)

noncomputable def marginal {n : ℕ} {X H : Type*} (A : Sample n X → PMF H)
    (Z : Pool n X) (h : H) : ℝ :=
  (∑ s : Selector n, (A (sample Z s) h).toReal)/(2 : ℝ)^n

noncomputable def information {n : ℕ} {X H : Type*} (A : Sample n X → PMF H)
    (Z : Pool n X) : ℝ :=
  (∑ s : Selector n, ∑' h : H,
    let p := (A (sample Z s) h).toReal
    p*Real.log (p/marginal A Z h))/(2 : ℝ)^n

noncomputable def empiricalError {n : ℕ} {X H : Type*} (predict : H → X → Bool)
    (z : Sample n X) (h : H) : ℝ :=
  ((Finset.univ.filter (fun i => predict h (z i).1 ≠ (z i).2)).card : ℝ)/n

end Prove2MeSteinkeZakynthinouFixedPairing


