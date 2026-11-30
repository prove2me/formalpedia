-- Prove2me | Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
-- name    : NUSLean_CollisionLattice
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T22:30:57.444885+00:00
-- url     : https://prove2.me/theorems/2fc365ec-71a5-54ef-b7c9-d54d8e9c36e4
-- title:
--   Collision Lattice
-- statement:
--   Definitions and structural lemmas for Collision Lattice, from Xinjie He (xinjiegit/ben_27_formalization; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Near-quadratic lower bound for sets in F_p with no unique sum development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
set_option autoImplicit false
namespace NUS
open Finset Matrix
variable {n : ℕ}
def uvec : Sym2 (Fin n) → (Fin n → ℤ) :=
  Sym2.lift ⟨fun i j => Pi.single i 1 + Pi.single j 1, fun _ _ => add_comm _ _⟩
@[simp] theorem uvec_mk (i j : Fin n) :
    uvec s(i, j) = Pi.single i 1 + Pi.single j 1 := rfl
def pairSum {R : Type*} [AddCommMonoid R] (x : Fin n → R) : Sym2 (Fin n) → R :=
  Sym2.lift ⟨fun i j => x i + x j, fun _ _ => add_comm _ _⟩
@[simp] theorem pairSum_mk {R : Type*} [AddCommMonoid R] (x : Fin n → R) (i j : Fin n) :
    pairSum x s(i, j) = x i + x j := rfl
structure MinimalNUS (p n : ℕ) where
  /-- the enumeration of the elements of `A` -/
  a : Fin n ↪ ZMod p
  two_le : 2 ≤ n
  nus : HasNoUniqueSum (Finset.univ.map a)
  minimal : ∀ C, C ⊂ Finset.univ.map a → 2 ≤ C.card → ¬HasNoUniqueSum C
namespace MinimalNUS
variable {p : ℕ} (S : MinimalNUS p n)
def carrier : Finset (ZMod p) := Finset.univ.map S.a
def sumMap : Sym2 (Fin n) → ZMod p :=
  Sym2.lift ⟨fun i j => S.a i + S.a j, fun _ _ => add_comm _ _⟩
@[simp] theorem sumMap_mk (i j : Fin n) : S.sumMap s(i, j) = S.a i + S.a j := rfl
def pairMul : Sym2 (Fin n) → Multiset (ZMod p) :=
  Sym2.lift ⟨fun i j => {S.a i, S.a j}, fun _ _ => Multiset.pair_comm _ _⟩
@[simp] theorem pairMul_mk (i j : Fin n) : S.pairMul s(i, j) = {S.a i, S.a j} := rfl
structure Pairing (S : MinimalNUS p n) where
  /-- the permutation of index pairs -/
  μ : Equiv.Perm (Sym2 (Fin n))
  sumMap_fix : ∀ t, S.sumMap (μ t) = S.sumMap t
  ne : ∀ t, μ t ≠ t
def rho (P : S.Pairing) (t : Sym2 (Fin n)) : Fin n → ℤ :=
  uvec t - uvec (P.μ t)
def colLat (P : S.Pairing) : Submodule ℤ (Fin n → ℤ) :=
  Submodule.span ℤ (Set.range (S.rho P))
def rhoQ (P : S.Pairing) (t : Sym2 (Fin n)) : Fin n → ℚ :=
  fun k => ((S.rho P t k : ℤ) : ℚ)
def modp (p : ℕ) {n : ℕ} : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ZMod p) where
  toFun v := fun k => ((v k : ℤ) : ZMod p)
  map_add' u v := by
    funext k
    simp
  map_smul' c v := by
    funext k
    simp [zsmul_eq_mul]
section ModularDefect
variable [Fact p.Prime]
def Bt : Matrix (Fin 2) (Fin n) (ZMod p) :=
  Matrix.of ![fun _ => (1 : ZMod p), fun i => S.a i]
end ModularDefect
end MinimalNUS
end NUS


