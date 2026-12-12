-- Prove2me | Definitions.hex_37.hex_f2.Def_MOP_MixedConvexDimension
-- name    : MOP_MixedConvexDimension
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T22:24:51.503937+00:00
-- url     : https://prove2.me/theorems/37f21058-15a0-50e9-8fae-5bc403651ad7
-- title:
--   Convex neural codes with a stimulus space and minimal realization dimension
-- statement:
--   A neural code is defined as exactly collecting the activity patterns at the points of an arbitrary stimulus space X containing all receptive fields. General convex realization, convex realization open in the ambient Euclidean space, and minimal dimension, via existence of a realization and nonexistence in every smaller dimension, are defined.
-- source:
--   Megan K. Franke and Samuel Muthiah, Every Binary Code Can Be Realized by Convex Sets, arXiv:1711.03185v2, 27 April 2018, https://arxiv.org/html/1711.03185v2 . Definitions 2, 3 and 5, with the stimulus space X retained; Neha Gupta and Suhith K N, Neural Codes and Neural ring endomorphisms, arXiv:2106.06565v3, 20 September 2023, https://arxiv.org/html/2106.06565v3 . Section 1. Openness is in the ambient Euclidean space, not relative to X. All receptive fields are subsets of X. Minimum dimension is expressed by existence at d and nonexistence for every natural-number e<d, including zero-dimensional space; no default numeric value is assigned when a realization does not exist.

import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Finset.Basic

noncomputable section

namespace MindUploadOpen.MixedConvexDimension

abbrev Space (d : ℕ) := Fin d → ℝ
abbrev Code (n : ℕ) := Set (Finset (Fin n))

def codeOf {n d : ℕ} (X : Set (Space d))
    (U : Fin n → Set (Space d)) : Code n :=
  {s | ∃ x ∈ X, ∀ i : Fin n, x ∈ U i ↔ i ∈ s}

def Realizes {n d : ℕ} (C : Code n) (X : Set (Space d))
    (U : Fin n → Set (Space d)) : Prop :=
  (∀ i, U i ⊆ X) ∧ codeOf X U = C

def ConvexIn (n d : ℕ) (C : Code n) : Prop :=
  ∃ X : Set (Space d), ∃ U : Fin n → Set (Space d),
    (∀ i, Convex ℝ (U i)) ∧ Realizes C X U

def OpenConvexIn (n d : ℕ) (C : Code n) : Prop :=
  ∃ X : Set (Space d), ∃ U : Fin n → Set (Space d),
    (∀ i, IsOpen (U i) ∧ Convex ℝ (U i)) ∧ Realizes C X U

def MinimalDimension (P : ℕ → Prop) (d : ℕ) : Prop :=
  P d ∧ ∀ e : ℕ, e < d → ¬ P e

def MinimalConvexDimension (n : ℕ) (C : Code n) (d : ℕ) : Prop :=
  MinimalDimension (fun e => ConvexIn n e C) d

def MinimalOpenConvexDimension (n : ℕ) (C : Code n) (d : ℕ) : Prop :=
  MinimalDimension (fun e => OpenConvexIn n e C) d

end MindUploadOpen.MixedConvexDimension


