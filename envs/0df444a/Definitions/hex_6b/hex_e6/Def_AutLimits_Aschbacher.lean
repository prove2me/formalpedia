-- Prove2me | Definitions.hex_6b.hex_e6.Def_AutLimits_Aschbacher
-- name    : AutLimits_Aschbacher
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:17:55.866485+00:00
-- url     : https://prove2.me/theorems/6be6a0d4-1474-54b2-82ff-22e75e6b436a
-- title:
--   Maximal and large subgroups of a subgroup, nondegenerate subspaces, decomposition stabilizers $\mathrm{Sp}(d,\mathbb F_2)\wr S_t$ and $\mathrm{Sp}(2m,\mathbb F_{2^e})\rtimes\mathrm{Gal}$
-- statement:
--   `IsMaximalIn K H`: $K<H$ with nothing strictly between; `IsLargeIn K H`: $K<H$ and $|H|\le|K|^3$ (Definition 42). A nondegenerate subspace has $W\cap W^\perp=0$ (Definition 10). `IsDecompStabilizer t M`: $M$ is the set of elements permuting the members of an orthogonal decomposition $\mathbb F_2^{2k}=V_1\perp\dots\perp V_t$ into nondegenerate subspaces of equal dimension ($\mathrm{Sp}(d,\mathbb F_2)\wr S_t$, Aschbacher class $\mathcal C_2$, Table V). `SpSemiGal F m` $=\mathrm{Sp}(2m,F)\rtimes\mathrm{Gal}(F/\mathbb F_2)$ with entrywise action; for $F=\mathbb F_4$, $\mathbb F_8$ this is $\mathrm{Sp}(2m,\mathbb F_4)\rtimes C_2$, $\mathrm{Sp}(2m,\mathbb F_8)\rtimes C_3$ (class $\mathcal C_3$).
-- source:
--   Koh, Majidy, Chakraborty, Gong, Tan, Yao, arXiv:2609.19250v1, Appendices A-E (pp. 21-104)

import Mathlib
import Definitions.hex_a7.hex_b9.Def_AutLimits_Gates

set_option autoImplicit false

open Matrix Pointwise

/-!
# Maximal, large and Aschbacher-type subgroups of `Sp(2k, F₂)`

Koh, Majidy, Chakraborty, Gong, Tan, Yao, arXiv:2609.19250v1, Appendix C 1 (pp. 62-68):
maximal and large subgroups of a subgroup (Definition 42), the subgroup types of Table V
(Proposition 10, p. 63): stabilizers of orthogonal decompositions into isometric nondegenerate
subspaces (`Sp(2m, F₂) ≀ S_t`) and the field-extension groups `Sp(2m, F_{2^e}) ⋊ Gal(F_{2^e}/F₂)`
(`Sp(2m, F₄) ⋊ C₂`, `Sp(2m, F₈) ⋊ C₃`).
-/

namespace AutLimits

/-- `K` is a maximal subgroup of `G`: `K < G` and no subgroup lies strictly between them. -/
def IsMaximalIn {G : Type} [Group G] (K H : Subgroup G) : Prop :=
  K < H ∧ ∀ M : Subgroup G, K ≤ M → M ≤ H → M = K ∨ M = H

/-- `K` is a large subgroup of `H` (Definition 42, p. 63): `K < H` and `|K|³ ≥ |H|`. -/
def IsLargeIn {G : Type} [Group G] (K H : Subgroup G) : Prop :=
  K < H ∧ Nat.card H ≤ Nat.card K ^ 3

/-- A subspace `W` of the standard symplectic space is nondegenerate: `W ∩ W^⊥ = 0`
(Definition 10, p. 25). -/
def IsNondegSubspace {ι : Type} [Fintype ι] [DecidableEq ι] (W : Submodule (ZMod 2) (BVec ι)) :
    Prop :=
  W ⊓ sympPerp W = ⊥

/-- The stabilizer, as an unordered collection, of an orthogonal decomposition
`F₂^{2k} = V₁ ⊥ ⋯ ⊥ V_t` into `t` nondegenerate subspaces of a common dimension: the elements
permuting the `Vᵢ` (`Sp(d, F₂) ≀ S_t`, Aschbacher class `C₂`, Proposition 10). -/
def IsDecompStabilizer {ι : Type} [Fintype ι] [DecidableEq ι] (t : ℕ) (M : Subgroup (Sp ι)) : Prop :=
  ∃ V : Fin t → Submodule (ZMod 2) (BVec ι),
    (∀ i, IsNondegSubspace (V i)) ∧
    (∀ i j, i ≠ j → V i ≤ sympPerp (V j)) ∧
    (⨆ i, V i) = ⊤ ∧
    (∀ i j, Module.finrank (ZMod 2) (V i) = Module.finrank (ZMod 2) (V j)) ∧
    (M : Set (Sp ι)) = {g | ∃ σ : Equiv.Perm (Fin t), ∀ i, g • (V i : Set (BVec ι)) = V (σ i)}

/-- The action of a field automorphism `σ` of `F` on `Sp(2m, F)` by applying `σ` to every entry. -/
def galMap {F : Type} [Field F] [Algebra (ZMod 2) F] (m : ℕ) (σ : F ≃ₐ[ZMod 2] F) :
    Matrix.symplecticGroup (Fin m) F →* Matrix.symplecticGroup (Fin m) F where
  toFun A := ⟨(A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F).map σ, by
    have h := A.2
    rw [SymplecticGroup.mem_iff] at h ⊢
    have hJ : (Matrix.J (Fin m) F).map σ = Matrix.J (Fin m) F := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp [Matrix.J, Matrix.one_apply, apply_ite]
    have := congrArg (fun M => M.map σ) h
    rw [Matrix.map_mul, Matrix.map_mul, hJ] at this
    rw [Matrix.transpose_map] at this
    exact this⟩
  map_one' := by
    apply Subtype.ext
    simp [Matrix.map_one]
  map_mul' A B := by
    apply Subtype.ext
    simp [Matrix.map_mul]

/-- `Gal(F/F₂)` acting on `Sp(2m, F)` by entrywise field automorphisms. -/
def galAct {F : Type} [Field F] [Algebra (ZMod 2) F] (m : ℕ) :
    (F ≃ₐ[ZMod 2] F) →* MulAut (Matrix.symplecticGroup (Fin m) F) where
  toFun σ :=
    { toFun := galMap m σ
      invFun := galMap m σ.symm
      left_inv := fun A => by
        apply Subtype.ext
        ext i j
        simp [galMap]
      right_inv := fun A => by
        apply Subtype.ext
        ext i j
        simp [galMap]
      map_mul' := (galMap m σ).map_mul }
  map_one' := by
    ext A : 2
    ext i j
    simp [galMap]
  map_mul' σ τ := by
    ext A : 2
    ext i j
    simp [galMap]

/-- `Sp(2m, F) ⋊ Gal(F/F₂)`; for `F = F₄` this is `Sp(2m, F₄) ⋊ C₂` and for `F = F₈` it is
`Sp(2m, F₈) ⋊ C₃` (the Aschbacher class `C₃` rows of Table V, p. 63). -/
abbrev SpSemiGal (F : Type) [Field F] [Algebra (ZMod 2) F] (m : ℕ) :=
  SemidirectProduct (Matrix.symplecticGroup (Fin m) F) (F ≃ₐ[ZMod 2] F) (galAct m)

end AutLimits


