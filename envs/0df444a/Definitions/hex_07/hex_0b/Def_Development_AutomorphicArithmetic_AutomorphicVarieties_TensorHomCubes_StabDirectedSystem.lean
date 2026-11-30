-- Prove2me | Definitions.hex_07.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_StabDirectedSystem
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_StabDirectedSystem
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T13:38:26.38113+00:00
-- url     : https://prove2.me/theorems/070b0d7d-cae3-5cfb-9f5c-e353a1285638
-- title:
--   Stab Directed System
-- statement:
--   Definitions and structural lemmas for Stab Directed System, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TensorHomCubes/StabDirectedSystem.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory
namespace UpperTheory.V.KL
section Stab
variable (R : Type) [CommRing R]
def padMat {n m : ℕ} (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j =>
    if h : (i : ℕ) < n ∧ (j : ℕ) < n then A ⟨i, h.1⟩ ⟨j, h.2⟩ else if i = j then 1 else 0
theorem padMat_add {n k : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    (padMat R A : Matrix (Fin (n + k)) (Fin (n + k)) R) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 1) := by
  ext i j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> refine Fin.addCases (fun c => ?_) (fun c => ?_) j <;>
    simp [padMat, Matrix.one_apply, Fin.ext_iff] <;> omega
def padHom {n m : ℕ} (h : n ≤ m) : Matrix (Fin n) (Fin n) R →* Matrix (Fin m) (Fin m) R where
  toFun := padMat R
  map_one' := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [padMat_add]; simp
  map_mul' A B := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [padMat_add, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp
def stab (n m : ℕ) (h : n ≤ m) : GL (Fin n) R →* GL (Fin m) R := Units.map (padHom R h)
theorem stab_apply {n m : ℕ} (h : n ≤ m) (g : GL (Fin n) R) (i j : Fin m) :
    (stab R n m h g : Matrix (Fin m) (Fin m) R) i j =
      if h : (i : ℕ) < n ∧ (j : ℕ) < n then (g : Matrix (Fin n) (Fin n) R) ⟨i, h.1⟩ ⟨j, h.2⟩
      else if i = j then 1 else 0 := rfl
instance stab_directedSystem : DirectedSystem (fun n : ℕ => GL (Fin n) R) (fun n m h => stab R n m h) where
  map_self n g := by
    ext i j
    simp [stab_apply]
  map_map k m n hnm hmk g := by
    ext i j
    simp only [stab_apply]
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega
def GLinf : Type := DirectLimit (fun n : ℕ => GL (Fin n) R) (stab R)
instance : Group (GLinf R) := inferInstanceAs (Group (DirectLimit (fun n : ℕ => GL (Fin n) R) (stab R)))
def toGLinf (n : ℕ) : GL (Fin n) R →* GLinf R where
  toFun g := (⟦⟨n, g⟩⟧ : DirectLimit (fun n : ℕ => GL (Fin n) R) (stab R))
  map_one' := (DirectLimit.one_def n).symm
  map_mul' g g' := (DirectLimit.mul_def (G := fun n : ℕ => GL (Fin n) R) (f := stab R) n g g').symm
def Unimodular {n : ℕ} (v : Fin n → R) : Prop := Ideal.span (Set.range v) = ⊤
def StableRangeLe (s : ℕ) : Prop :=
  ∀ n, s ≤ n → ∀ r : Fin (n + 1) → R, Unimodular R r →
    ∃ t : Fin n → R, Unimodular R fun i => r i.castSucc + t i * r (Fin.last n)
end Stab
abbrev grpH (G : Type) [Group G] (n : ℕ) : ModuleCat.{0} ℤ := groupHomology (Rep.trivial ℤ G ℤ) n
def trivHom {G H : Type} [Group G] [Group H] (f : G →* H) :
    Rep.trivial ℤ G ℤ ⟶ Rep.res f (Rep.trivial ℤ H ℤ) := 𝟙 (Rep.trivial ℤ G ℤ)
def grpHMap {G H : Type} [Group G] [Group H] (f : G →* H) (n : ℕ) : grpH G n ⟶ grpH H n :=
  groupHomology.map f (trivHom f) n
end UpperTheory.V.KL
end


