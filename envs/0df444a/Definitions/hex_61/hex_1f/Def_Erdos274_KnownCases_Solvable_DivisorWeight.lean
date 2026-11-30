-- Prove2me | Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
-- name    : Erdos274_KnownCases_Solvable_DivisorWeight
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T12:54:55.198126+00:00
-- url     : https://prove2.me/theorems/611f1b9e-8e52-4c62-bff2-9139521d63a3
-- title:
--   Divisor Weight
-- statement:
--   Definitions and structural lemmas for Divisor Weight, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean

module
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
public import Mathlib.Data.Nat.Totient
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Erdos274
namespace DivisorWeight
open Set ExpWeight ApexCharging GeometricShadow
open scoped ENNReal NNReal
variable {ι : Type*}
def vec (q : ι → ℕ) (d : ℕ) : ι → ℕ := fun i ↦ d.factorization (q i)
noncomputable def ratioN (q : ι → ℕ) (i : ι) : ℝ≥0 := (q i : ℝ≥0)⁻¹
noncomputable def ratio (q : ι → ℕ) (i : ι) : ℝ≥0∞ := ratioN q i
def Smooth (q : ι → ℕ) (d : ℕ) : Prop := d ≠ 0 ∧ ∀ p ∈ d.primeFactors, ∃ i, q i = p
variable {q : ι → ℕ}
def fib (v b : ι → ℕ) : Set (ι → ℕ) := {z | ∀ i, min (z i) (v i) = b i}
variable [Fintype ι]
noncomputable def PiN (q : ι → ℕ) : ℝ≥0 := ∏ i, (1 - ratioN q i)⁻¹
section Primes
variable (hq : ∀ i, (q i).Prime)
include hq
variable (hqi : Function.Injective q)
include hqi
end Primes
section LemmaO
variable (hq : ∀ i, (q i).Prime) (hqi : Function.Injective q)
include hq hqi
end LemmaO
end DivisorWeight
end Erdos274


