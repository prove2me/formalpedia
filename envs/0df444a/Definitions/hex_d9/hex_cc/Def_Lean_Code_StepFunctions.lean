-- Prove2me | Definitions.hex_d9.hex_cc.Def_Lean_Code_StepFunctions
-- name    : Lean_Code_StepFunctions
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T06:22:51.033288+00:00
-- url     : https://prove2.me/theorems/d9ccd70c-4d04-50df-97cc-59cf6c21a133
-- title:
--   Step Functions
-- statement:
--   Definitions and structural lemmas for Step Functions, from Lukas Liehr, Mitchell A. Taylor, and Peiyang Yu (lukasliehr/GrothendieckBessel; see pinned Apache-2.0 LICENSE and README.md)'s pinned Grothendieck's Theorem for Countable Bessel Sequences with Sharp Constant K = 1 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/StepFunctions.lean

import Definitions.hex_a5.hex_c1.Def_Lean_Code_Definitions
set_option autoImplicit true
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate
namespace OlevskiiGram
def partialWeight {m : ℕ} (p : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, if h : i < m then p ⟨i, h⟩ else 0
def stepInterval {m : ℕ} (p : Fin m → ℝ) (r : Fin m) : Set ℝ :=
  Set.Ioc (partialWeight p r.1) (partialWeight p (r.1 + 1))
def finiteStep {m : ℕ} {n : Type*} (p : Fin m → ℝ) (ζ : Fin m → n → ℂ)
    (j : n) : ℝ → ℂ :=
  ∑ r, (stepInterval p r).indicator (fun _ : ℝ => ζ r j)
end OlevskiiGram


