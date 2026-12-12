-- Prove2me | Definitions.hex_b8.hex_28.Def_MOP_GoodCoverPaths
-- name    : MOP_GoodCoverPaths
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T19:38:51.996346+00:00
-- url     : https://prove2.me/theorems/b828e9bc-b030-5cf7-b6d5-eafcac45d421
-- title:
--   Neural codes realized by good covers and feasible paths
-- statement:
--   For a family of sets realizing a neural code, we define the good-cover condition that the sets are all open or all closed and every intersection corresponding to a nonempty index set is empty or contractible. We define adjacency in the inclusion graph, finite feasible walks, and non-repeating feasible paths with specified endpoints.
-- source:
--   Jeffs, Lienkaemper, Youngs, Order-forcing in Neural Codes, Discrete & Computational Geometry 75 (2026), 1–23; online 28 October 2025. https://link.springer.com/article/10.1007/s00454-025-00760-3 §1 good-cover convention; Definitions 2.2 and 2.4. Zero-edge paths are allowed; no extra empty-codeword or boundedness assumption.

import Definitions.hex_4f.hex_34.Def_MOP_ConvexCodes
import Mathlib.Topology.Homotopy.Contractible

noncomputable section

namespace MindUploadOpen.GoodCoverPaths

open MindUploadOpen.ConvexCodes

def region {n d : ℕ} (U : Fin n → Set (Space d))
    (s : Finset (Fin n)) : Set (Space d) :=
  {x | ∀ i ∈ s, x ∈ U i}

def GoodCover (n : ℕ) (C : Code n) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ ∃ U : Fin n → Set (Space d),
    ((∀ i, IsOpen (U i)) ∨ (∀ i, IsClosed (U i))) ∧
    (∀ s : Finset (Fin n), s.Nonempty →
      region U s = ∅ ∨ ContractibleSpace (region U s)) ∧
    codeOf U = C

def Adjacent {n : ℕ} (a b : Finset (Fin n)) : Prop :=
  (a ⊆ b ∧ a ≠ b) ∨ (b ⊆ a ∧ b ≠ a)

def FeasibleWalk {n k : ℕ} (C : Code n)
    (v : Fin (k + 1) → Finset (Fin n)) : Prop :=
  (∀ i, v i ∈ C) ∧
  (∀ i : Fin k, Adjacent (v i.castSucc) (v i.succ)) ∧
  ∀ i m j : Fin (k + 1), i < m → m < j → v i ∩ v j ⊆ v m

def HasFeasiblePath {n : ℕ} (C : Code n)
    (a b : Finset (Fin n)) : Prop :=
  ∃ k : ℕ, ∃ v : Fin (k + 1) → Finset (Fin n),
    v 0 = a ∧ v (Fin.last k) = b ∧ Function.Injective v ∧ FeasibleWalk C v

end MindUploadOpen.GoodCoverPaths


