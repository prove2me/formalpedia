-- Prove2me | Definitions.hex_f9.hex_b1.Def_Lean_Code_Conventions
-- name    : Lean_Code_Conventions
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T06:22:48.821268+00:00
-- url     : https://prove2.me/theorems/f9b16b13-1020-489f-9908-75d2faaa7958
-- title:
--   Conventions
-- statement:
--   Definitions and structural lemmas for Conventions, from Lukas Liehr, Mitchell A. Taylor, and Peiyang Yu (lukasliehr/GrothendieckBessel; see pinned Apache-2.0 LICENSE and README.md)'s pinned Grothendieck's Theorem for Countable Bessel Sequences with Sharp Constant K = 1 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/Conventions.lean

import Definitions.hex_a5.hex_c1.Def_Lean_Code_Definitions
set_option autoImplicit true
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal
namespace GrothendieckBessel
def unitInterval : Set ℝ :=
  Set.Icc (0 : ℝ) 1
abbrev μ : Measure ℝ :=
  volume.restrict unitInterval
def BesselSequenceBoundOne
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : ℕ → H) : Prop :=
    ∀ (F : Finset ℕ) (c : ℕ → ℂ),
      ‖∑ j ∈ F, c j • x j‖ ^ 2 ≤ ∑ j ∈ F, ‖c j‖ ^ 2
abbrev μOn (S : Set ℝ) : Measure ℝ :=
  volume.restrict S
def l2InnerOn (S : Set ℝ) (f g : ℝ → ℂ) : ℂ :=
  ∫ t, f t * star (g t) ∂μOn S
def FiniteHermitianPositiveContraction {J : Type*} (h : J → J → ℂ) : Prop :=
  (∀ j k, h k j = star (h j k)) ∧
    ∀ F : Finset J, ∀ c : J → ℂ,
      0 ≤ (F.sum (fun j => F.sum (fun k => c j * star (c k) * h j k))).re ∧
        (F.sum (fun j => F.sum (fun k => c j * star (c k) * h j k))).re ≤
          F.sum (fun j => ‖c j‖ ^ 2)
end GrothendieckBessel


