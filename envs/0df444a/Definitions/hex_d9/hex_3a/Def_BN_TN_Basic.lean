-- Prove2me | Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
-- name    : BN_TN_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:55:07.433286+00:00
-- url     : https://prove2.me/theorems/d93a327e-93ca-52a8-bf33-66bcebbd3c85
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Gabriel Coutinho, Yinchen Liu, Thomás Jung Spier, Quanyu Tang, and Shengtong Zhang (ShengtongZhang-alt/BN; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Proof of the Bollobás–Nikiforov conjecture and weighted spectral graph inequality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring
set_option autoImplicit true
open Function Matrix
namespace BN
variable {m n : Type*} [LinearOrder m] [LinearOrder n]
def IsTotallyNonneg (A : Matrix m n ℝ) : Prop :=
  ∀ k : ℕ, ∀ I : Fin k → m, ∀ J : Fin k → n,
    StrictMono I → StrictMono J → 0 ≤ (A.submatrix I J).det
abbrev StrictMonoFin3 (r : ℕ) := {f : Fin r → Fin 3 // StrictMono f}
instance {r : ℕ} : DecidablePred fun f : Fin r → Fin 3 ↦ StrictMono f := by
  classical
  infer_instance
noncomputable instance {r : ℕ} : Fintype (StrictMonoFin3 r) :=
  Subtype.fintype _
def succAboveStrictMono (k : Fin 3) : StrictMonoFin3 2 :=
  ⟨Fin.succAbove k, Fin.strictMono_succAbove k⟩
def constStrictMono (k : Fin 3) : StrictMonoFin3 1 :=
  ⟨fun _ ↦ k, Subsingleton.strictMono _⟩
variable {ι κ : Type*}
end BN


