-- Prove2me | Definitions.hex_c0.hex_3f.Def_DensityHalesJewett_Varnavides
-- name    : DensityHalesJewett_Varnavides
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T20:56:45.262882+00:00
-- url     : https://prove2.me/theorems/c03f84c1-ea55-5dfc-9bbb-c1f07f78c5a2
-- title:
--   Varnavides
-- statement:
--   Definitions and structural lemmas for Varnavides, from Gabriel Dahia (gdahia/DensityHalesJewett; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned The density Hales-Jewett theorem and Szemeredi's theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Varnavides.lean

module
public import Definitions.hex_f2.hex_65.Def_DensityHalesJewett_Szemeredi
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset
namespace Combinatorics.ArithmeticProgression
def containedProgressions (k n : ℕ) (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (range n ×ˢ range n).filter fun p ↦
    p.2 ≠ 0 ∧ ∀ i : Fin k, p.1 + (i : ℕ) * p.2 ∈ A
def indicesIn (m : ℕ) (A : Finset ℕ) (p : ℕ × ℕ) : Finset ℕ :=
  (range m).filter fun i ↦ p.1 + i * p.2 ∈ A
def grids (m n D : ℕ) : Finset (ℕ × ℕ) :=
  (range n ×ˢ Icc 1 D).filter fun p ↦ p.1 + m * p.2 ≤ n
def gridIncidences (m n D : ℕ) (A : Finset ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  (grids m n D ×ˢ range m).filter fun gi ↦
    gi.1.1 + gi.2 * gi.1.2 ∈ A
noncomputable def denseGrids (δ : ℝ) (m n D : ℕ) (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (grids m n D).filter fun p ↦ δ * m ≤ #(indicesIn m A p)
noncomputable def supersaturationConstant (k : ℕ) (δ : ℝ) : ℝ :=
  let m := densityTheoremBound k (δ / 2) + 1
  let C := ⌈16 * (m : ℝ) / δ⌉₊
  δ / (8 * C * m ^ 2)
noncomputable def supersaturationBound (k : ℕ) (δ : ℝ) : ℕ :=
  let m := densityTheoremBound k (δ / 2) + 1
  2 * ⌈16 * (m : ℝ) / δ⌉₊
end Combinatorics.ArithmeticProgression


