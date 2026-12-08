-- Prove2me | Definitions.hex_3f.hex_04.Def_PPSLattice_EventApprox
-- name    : PPSLattice_EventApprox
-- status  : Definition
-- author  : @studer
-- created : 2026-12-08T22:26:23.278948+00:00
-- url     : https://prove2.me/theorems/3f046d02-9e2f-54f1-a011-61da30bf4664
-- title:
--   Additive event approximation and iteration for discrete probability laws
-- statement:
--   Two discrete probability distributions have additive event error ε when each distribution assigns every event at most the probability assigned by the other distribution plus ε. The module also defines a finite execution of time-indexed transition kernels, feeding the full sampled state of each step to the next kernel.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, STOC 2027 submission, §3 (statistical closeness and computational indistinguishability), §3.1 and Assumption 3.4, and §4.4 (hybrid arguments). These are general lemmas underlying the finite-coin implementation.

import Mathlib

set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal

/-- Event probabilities under either law are at most the corresponding
probabilities under the other law plus the stated additive error. -/
def EventApprox {α : Type} (p q : PMF α) (ε : ℝ≥0∞) : Prop :=
  ∀ S : Set α, p.toOuterMeasure S ≤ q.toOuterMeasure S + ε ∧
    q.toOuterMeasure S ≤ p.toOuterMeasure S + ε

namespace EventApprox

/-- Run time-indexed transition kernels, feeding the sampled state of each
step to the next kernel. -/
noncomputable def runKernels {α : Type} (initial : PMF α) (step : ℕ → α → PMF α) : ℕ → PMF α
  | 0 => initial
  | n+1 => (runKernels initial step n).bind (step n)

end EventApprox
end PPSLattice


