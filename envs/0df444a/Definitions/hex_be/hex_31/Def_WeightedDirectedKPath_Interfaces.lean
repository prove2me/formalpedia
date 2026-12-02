-- Prove2me | Definitions.hex_be.hex_31.Def_WeightedDirectedKPath_Interfaces
-- name    : WeightedDirectedKPath_Interfaces
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-01T15:29:19.903883+00:00
-- url     : https://prove2.me/theorems/be314334-8c55-5a04-80e1-0c98343fc059
-- title:
--   Weighted simple paths, bounded-word output, and disjointness matrices
-- statement:
--   Explicit weighted digraph input, exact path costs, a two-word answer format, and the two matrices and representation order used for deterministic updates.
-- source:
--   Jesper Nederlof, arXiv:2512.08583, §§1–3. https://arxiv.org/abs/2512.08583

import Definitions.hex_c2.hex_c0.Def_EdgeSublinearMWIS_Main_NativeWordRAM
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Sqrt

namespace WeightedDirectedKPath

structure Arc (n : ℕ) where
  src : Fin n
  dst : Fin n
  weight : ℕ
  deriving DecidableEq

abbrev Graph (n : ℕ) := List (Arc n)

def valid {n : ℕ} (E : Graph n) : Prop := (E.map fun e => (e.src, e.dst)).Nodup

def input {n : ℕ} (E : Graph n) (k : ℕ) : List ℕ :=
  [n, E.length, k] ++ E.flatMap (fun e => [e.src.val, e.dst.val, e.weight])

def pathWeight {n : ℕ} (E : Graph n) (k z : ℕ) : Prop :=
  ∃ (vs : List (Fin n)) (ws : List ℕ),
    vs.length = k ∧ vs.Nodup ∧
    List.Forall₂ (fun (uv : Fin n × Fin n) w => Arc.mk uv.1 uv.2 w ∈ E)
      (vs.zip vs.tail) ws ∧ ws.sum = z

def answer {n : ℕ} (E : Graph n) (k w : ℕ) (out : List ℕ) : Prop :=
  (out = [0] ∧ ¬ ∃ z, pathWeight E k z) ∨
  ∃ z, pathWeight E k z ∧ (∀ z', pathWeight E k z' → z ≤ z') ∧
    out = [1, z / (2 ^ w), z % (2 ^ w)]

def overhead (k : ℕ) : ℕ :=
  (Nat.sqrt k + 1) * (1 + Nat.log2 (k + 1)) ^ 2

def timeBound (c k n m : ℕ) : ℕ :=
  c * 2 ^ (k + c * overhead k) * (n + m + 1) * (1 + Nat.log2 (n + 1))

abbrev Subsets (n : ℕ) := Finset (Fin n)

def extend (S : Type*) [Zero S] [One S] {n : ℕ} (e : Fin n) :
    Matrix (Subsets n) (Subsets n) S :=
  fun A B => if e ∉ A ∧ insert e A = B then 1 else 0

def disjointMatrix (S : Type*) [Zero S] [One S] (n k : ℕ) :
    Matrix (Subsets n) (Subsets n) S :=
  fun A B => if Disjoint A B ∧ (A ∪ B).card ≤ k then 1 else 0

def below {S ι : Type*} [Add S] (x y : ι → S) : Prop := ∀ i, x i + y i = x i

def represents {S : Type*} [Semiring S] {n k r : ℕ}
    (L : Matrix (Subsets n) (Fin r) S) (R : Matrix (Fin r) (Subsets n) S)
    (a : Subsets n → S) (b : Fin r → S) : Prop :=
  below (Matrix.vecMul a (disjointMatrix S n k)) (Matrix.vecMul b R) ∧
    below b (Matrix.vecMul a L)

def updateLaws {S : Type*} [Semiring S] {n r : ℕ}
    (L : Matrix (Subsets n) (Fin r) S) (R : Matrix (Fin r) (Subsets n) S)
    (U : (Fin r → S) → Fin n → (Fin r → S)) : Prop :=
  ∀ b e, below (Matrix.vecMul (Matrix.vecMul b R) (extend S e).transpose)
                (Matrix.vecMul (U b e) R) ∧
    ∀ a : Subsets n → S, below b (Matrix.vecMul a L) →
      below (U b e) (Matrix.vecMul (Matrix.vecMul a (extend S e)) L)

end WeightedDirectedKPath


