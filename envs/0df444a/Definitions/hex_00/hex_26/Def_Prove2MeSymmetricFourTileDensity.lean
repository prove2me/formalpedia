-- Prove2me | Definitions.hex_00.hex_26.Def_Prove2MeSymmetricFourTileDensity
-- name    : Prove2MeSymmetricFourTileDensity
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T03:27:04.685491+00:00
-- url     : https://prove2.me/theorems/00269f92-f3f9-5c6e-a388-c306cbcbc47d
-- title:
--   Exact packing and covering densities of symmetric four-point integer sets — definitions
-- statement:
--   Each packing has pairwise disjoint translates, and each covering reaches every integer. The packing uses the supremum over upper densities, and the covering uses the infimum over lower densities. The coprime case represents other gaps by normalization.
-- source:
--   Natalchenko and Sagdeev, Packing Density of Sets With Only Two Nonmixed Gaps, Conjecture 1, and the 2004 Liu–Zhu packing conjecture, https://arxiv.org/abs/2407.01101

import Mathlib

namespace Prove2MeSymmetricFourTileDensity

noncomputable def prefixDensity (A : Set ℤ) (N : ℕ) : ℝ := by
  classical
  exact (((Finset.range N).filter (fun a => (a : ℤ) ∈ A)).card : ℝ) / N

noncomputable def upperDensity (A : Set ℤ) : ℝ := Filter.limsup (prefixDensity A) Filter.atTop

noncomputable def lowerDensity (A : Set ℤ) : ℝ := Filter.liminf (prefixDensity A) Filter.atTop

def tile (a b : ℕ) : Set ℤ := {0, (a : ℤ), (b : ℤ), (a : ℤ) + b}

def translate (T : Set ℤ) (c : ℤ) : Set ℤ := {x | x-c ∈ T}

def Packs (T A : Set ℤ) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q → Disjoint (translate T p) (translate T q)

def Covers (T A : Set ℤ) : Prop :=
  ∀ z : ℤ, ∃ p ∈ A, z ∈ translate T p

noncomputable def packing (T : Set ℤ) : ℝ :=
  sSup {v : ℝ | ∃ A : Set ℤ, Packs T A ∧ v = upperDensity A}

noncomputable def covering (T : Set ℤ) : ℝ :=
  sInf {v : ℝ | ∃ A : Set ℤ, Covers T A ∧ v = lowerDensity A}

end Prove2MeSymmetricFourTileDensity


