-- Prove2me | Definitions.hex_99.hex_19.Def_QNICNoGo_Supermap
-- name    : QNICNoGo_Supermap
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:42:29.49858+00:00
-- url     : https://prove2.me/theorems/99195498-8498-502e-8434-e616eb905207
-- title:
--   Supermaps: physical realizability, downward-closed sets, retractions, the Bell-projection supermap, classical extensions
-- statement:
--   A **supermap** is a linear map $\Theta$ sending linear maps $L(A)\to L(B)$ to linear maps $L(C)\to L(D)$. The paper considers only **physically realizable** supermaps (p. 8):
--   $$\Theta(N)=\mathcal Y\circ(N\otimes 1_E)\circ\mathcal X\quad\text{for all }N,$$
--   with subchannels $\mathcal X:L(C)\to L(A\otimes E)$ and $\mathcal Y:L(B\otimes E)\to L(D)$.
--
--   1. **Definition 2.1.** A set $\mathcal M$ of completely positive maps is downward-closed if every completely positive $Z\le X$ (CP order) with $X\in\mathcal M$ lies in $\mathcal M$.
--   2. **Definition 4.1.** $\Theta$ is a retraction onto $\mathcal M$ if $\Theta(N)\in\mathcal M$ for every completely positive $N$ and $\Theta(M)=M$ for every $M\in\mathcal M$.
--   3. **The Bell-projection supermap** (Fact 4.1). For $N:L(A'\otimes B)\to L(A'\otimes C)$ with $A'$, $Z$ copies of $A$,
--   $$\Theta(N)(\rho)=\mathrm{Tr}_{ZA'}\big[(\Phi^+_{ZA'}\otimes 1_{AC})(N_{A'B\to A'C}\otimes 1_{ZA})(\Phi^+_{ZA'}\otimes\rho_{AB})\big].$$
--   The sets $\{1_A\otimes B: B\in L(B,C)\}$ and $\{1_A\otimes B: B\in CP(B,C)\}$ are also defined.
--   4. For a supermap $\Theta$ on maps $L(A)\to L(B)$ and $N:L(A)\to L(B\otimes C)$, $(\Theta\otimes 1_C)(N)(X)=\sum_{c,c'}\Theta(N_{cc'})(X)\otimes|c\rangle\langle c'|$ with blocks $N_{cc'}(X)=(1\otimes\langle c|)N(X)(1\otimes|c'\rangle)$; the **classical extension** of $X=\sum_cX_c$ is $X'=\sum_cX_c\otimes|c\rangle\langle c|_C$ (Lemma 4.5).
--
--   These objects carry Lemmas 4.3 and 4.5 and Facts 4.1 and 4.2.
--
--   **Formalization Note** The printed type "$\Theta:L(AB)\to L(AC)$" of Fact 4.1 abbreviates a supermap on maps $L(A\otimes B)\to L(A\otimes C)$. For a physically realizable $\Theta$ the blockwise $\Theta\otimes 1_C$ equals $(\mathcal Y\otimes 1_C)\circ(N\otimes 1_E)\circ\mathcal X$.
-- source:
--   Spooner, Tromanhauser, On Removing Interaction from Quantum Proofs, arXiv:2609.38387v1, p. 7 (Definition 2.1), p. 8, p. 14 (Definition 4.1, Fact 4.1), p. 17 (Lemma 4.5)

import Definitions.hex_1b.hex_fb.Def_QNICNoGo_Linear

set_option autoImplicit false

open scoped Matrix ComplexOrder

/-! # Supermaps, retractions and the Bell-projection supermap
(Spooner–Tromanhauser, arXiv:2609.38387v1, Definition 2.1 p. 7; p. 8; Definition 4.1 and
Fact 4.1 p. 14; Lemma 4.5 p. 17) -/

noncomputable section

namespace QNICNoGo

open Matrix

/-- A supermap: a linear map sending linear maps `L(A) → L(B)` to linear maps `L(C) → L(D)`
(p. 8). -/
abbrev SMap (a b c d : Type) := LMap a b →ₗ[ℂ] LMap c d

/-- **Physically realizable supermaps** (p. 8): `Θ(N) = Y ∘ (N ⊗ 1_E) ∘ X` for every `N`, where
`X : L(C) → L(A ⊗ E)` and `Y : L(B ⊗ E) → L(D)` are (sub)channels and `E` is a finite-dimensional
register. The paper only considers supermaps of this form. -/
def PhysReal {a b c d : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype d]
    (Θ : SMap a b c d) : Prop :=
  ∃ (e : Type) (_ : Fintype e) (_ : DecidableEq e) (X : LMap c (a × e)) (Y : LMap (b × e) d),
    IsSubchannel X ∧ IsSubchannel Y ∧ ∀ N : LMap a b, Θ N = Y ∘ₗ ampR N e ∘ₗ X

/-- **Definition 2.1** (p. 7), for the completely positive order on `CP(A, B)`: a set `M` of
completely positive maps is downward-closed if every completely positive `Z ≤ X` with `X ∈ M`
lies in `M`. -/
def DownClosed {a b : Type} (M : Set (LMap a b)) : Prop :=
  ∀ X ∈ M, ∀ Z : LMap a b, IsCP Z → cpLE Z X → Z ∈ M

/-- **Definition 4.1** (p. 14). A supermap `Θ` (on maps `L(A) → L(B)`) is a retraction onto a set
`M` of completely positive maps if `Θ(N) ∈ M` for every completely positive `N` and `Θ(m) = m`
for every `m ∈ M`. -/
def IsRetraction {a b : Type} (Θ : SMap a b a b) (M : Set (LMap a b)) : Prop :=
  (∀ N : LMap a b, IsCP N → Θ N ∈ M) ∧ ∀ m ∈ M, Θ m = m

/-- Reordering `(Z ⊗ A′) ⊗ (A ⊗ B) ≅ (A′ ⊗ B) ⊗ (Z ⊗ A)` used inside the Bell projection. -/
def bellEq₁ (a b : Type) : (a × a) × (a × b) ≃ (a × b) × (a × a) where
  toFun := fun ⟨⟨z, a'⟩, ⟨x, y⟩⟩ => ((a', y), (z, x))
  invFun := fun ⟨⟨a', y⟩, ⟨z, x⟩⟩ => ((z, a'), (x, y))
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Reordering `(A′ ⊗ C) ⊗ (Z ⊗ A) ≅ (Z ⊗ A′) ⊗ (A ⊗ C)` used inside the Bell projection. -/
def bellEq₂ (a c : Type) : (a × c) × (a × a) ≃ (a × a) × (a × c) where
  toFun := fun ⟨⟨a', y⟩, ⟨z, x⟩⟩ => ((z, a'), (x, y))
  invFun := fun ⟨⟨z, a'⟩, ⟨x, y⟩⟩ => ((a', y), (z, x))
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- `N ↦ N ⊗ 1_E` as a linear map in `N`. -/
def ampRL {a b : Type} (e : Type) : LMap a b →ₗ[ℂ] LMap (a × e) (b × e) where
  toFun N := ampR N e
  map_add' N₁ N₂ := by
    apply LinearMap.ext; intro X; ext i j
    simp [ampR, matOfLin, entryL]
  map_smul' c N := by
    apply LinearMap.ext; intro X; ext i j
    rfl

/-- **The "Bell-projection" supermap** (Fact 4.1, p. 14). For `N : L(A′ ⊗ B) → L(A′ ⊗ C)`,
`Θ(N)(ρ_{AB}) = Tr_{ZA′}[(Φ⁺_{ZA′} ⊗ 1_{AC}) (N_{A′B→A′C} ⊗ 1_{ZA}) (Φ⁺_{ZA′} ⊗ ρ_{AB})]`,
where `Z` and `A′` are copies of `A`. Here `N` and `Θ(N)` are both maps `L(A ⊗ B) → L(A ⊗ C)`
(the printed type `Θ : L(AB) → L(AC)` abbreviates a supermap on such maps). The steps are:
prepend `Φ⁺` on `Z A′`, reorder, apply `N ⊗ 1_{ZA}`, reorder, multiply by `Φ⁺_{ZA′} ⊗ 1_{AC}` and
trace out `Z A′`. -/
def bellProj (a b c : Type) [Fintype a] [DecidableEq a] [Fintype c] [DecidableEq c] :
    SMap (a × b) (a × c) (a × b) (a × c) :=
  (LinearMap.llcomp ℂ (Matrix (a × b) (a × b) ℂ) (Matrix ((a × c) × (a × a)) ((a × c) × (a × a)) ℂ)
      (Matrix (a × c) (a × c) ℂ)
      (ptr1 ∘ₗ mulLeftL (Matrix.kronecker (phiPlus a) (1 : Matrix (a × c) (a × c) ℂ)) ∘ₗ
        rei (bellEq₂ a c))) ∘ₗ
    (LinearMap.lcomp ℂ (Matrix ((a × c) × (a × a)) ((a × c) × (a × a)) ℂ)
      (rei (bellEq₁ a b) ∘ₗ prependL (phiPlus a))) ∘ₗ
    ampRL (a × a)

/-- The set `{1_A ⊗ B : B ∈ L(B, C)}` of maps acting trivially on `A` (Fact 4.1). -/
def idTensorSet (a b c : Type) : Set (LMap (a × b) (a × c)) :=
  {N | ∃ B : LMap b c, N = ampL a B}

/-- The set `{1_A ⊗ B : B ∈ CP(B, C)}` (Fact 4.2). -/
def idTensorCPSet (a b c : Type) : Set (LMap (a × b) (a × c)) :=
  {N | ∃ B : LMap b c, IsCP B ∧ N = ampL a B}

/-- The block `N_{c c′} : X ↦ (1_B ⊗ ⟨c|) N(X) (1_B ⊗ |c′⟩)` of a map `N : L(A) → L(B ⊗ C)`. -/
def blockMap {a b C : Type} (N : LMap a (b × C)) (c c' : C) : LMap a b :=
  blkR c c' ∘ₗ N

/-- `(Θ ⊗ 1_C)(N)` for a supermap `Θ` on maps `L(A) → L(B)` and `N : L(A) → L(B ⊗ C)`, with `C`
passed through: `(Θ ⊗ 1_C)(N)(X) = ∑_{c,c′} Θ(N_{cc′})(X) ⊗ |c⟩⟨c′|` (Lemma 4.5, p. 17). For a
physically realizable `Θ(N) = Y ∘ (N ⊗ 1_E) ∘ X` this is `(Y ⊗ 1_C) ∘ (N ⊗ 1_E) ∘ X`. -/
def smapTensorC {a b : Type} (C : Type) [Fintype C] [DecidableEq C] (Θ : SMap a b a b)
    (N : LMap a (b × C)) : LMap a (b × C) :=
  ∑ c : C, ∑ c' : C, appendR (ketbra c c') ∘ₗ Θ (blockMap N c c')

/-- The classical extension `X′ = ∑_c X_c ⊗ |c⟩⟨c|_C` of `X = ∑_c X_c` (Lemma 4.5, p. 17). -/
def classExt {a b C : Type} [Fintype C] [DecidableEq C] (Xc : C → LMap a b) : LMap a (b × C) :=
  ∑ c : C, appendR (ketbra c c) ∘ₗ Xc c

end QNICNoGo


