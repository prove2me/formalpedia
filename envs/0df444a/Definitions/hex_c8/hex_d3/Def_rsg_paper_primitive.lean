-- Prove2me | Definitions.hex_c8.hex_d3.Def_rsg_paper_primitive
-- name    : rsg_paper_primitive
-- status  : Definition
-- author  : @sirawit
-- created : 2026-11-28T22:12:07.570879+00:00
-- url     : https://prove2.me/theorems/c8d3c2a9-32c7-5c67-bf34-0ef82cdb0c5a
-- title:
--   Primitive systems, vertex operations and the three coarse forms
-- statement:
--   Vocabulary for primitive full systems.
--
--   1. For a full system $(s_a)$ on $G$, the *vertex label* at $x$ is the permutation $s_x$ and the *vertex operation* is $x\triangleright y=s_x(y)$. The *displacement group* of labels $s$ is $N=\langle s_xs_y\rangle$.
--   2. A full system is *primitive* when its witness group acts primitively on the vertices: transitively, preserving no partition other than the trivial ones.
--   3. $M$ is a *minimal nontrivial normal subgroup* of $H$ when $1\neq M\le H$, $M$ is normalized by $H$, and no nontrivial $H$-normalized subgroup lies strictly inside $M$.
--   4. Two operations are *isomorphic* when a bijection intertwines them. The three model operations are
--      - the affine operation $x\triangleright y=2x-y$ on $\mathbb F_p^d$,
--      - the core $x\triangleright y=xy^{-1}x$ on a group $T$,
--      - $Q(T,a)$: for an automorphism $a$ of $T$ with fixed subgroup $C=C_T(a)$, the operation $(tC)\triangleright(uC)=t\,a(t^{-1}u)C$ on $T/C$, and its powers $Q(T,a)^k$ taken coordinatewise.
--   5. *Form 1* requires an odd prime $p$ and $d\ge1$; *Form 2* a nonabelian finite simple $T$; *Form 3* a nonabelian finite simple $T$, a nonidentity involutive automorphism $a$, and $k\ge1$.
--   6. Two $T$-conjugates $b,c$ of $a$ in $\operatorname{Aut}(T)$ have *trivial common stabilizer* when only $t=1$ satisfies $\iota_t b\iota_t^{-1}=b$ and $\iota_t c\iota_t^{-1}=c$, where $\iota_t$ is conjugation by $t$.
--
--   **Formalization Note** The operation on $(T/C)^k$ is specified through representatives in each coordinate, avoiding a quotient-level definition. Primitivity uses Mathlib's `IsPreprimitive`.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs: Structure, Classification and Computational Complexity, manuscript (ETH Zürich), 27 November 2026, Section 6, definitions before Theorem 6.1 (primitive system, coarse type, Q(T,a)) and Section 6.1 (displacement group, Aut of the operation)

import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Subgroup.Simple

set_option autoImplicit false

namespace RSGPaper

open RSGRecognition

/-! ### Vertex operations of full systems (Section 6) -/

/-- The vertex label `s_x` of a full system, as a permutation of the vertices. -/
def vertexLabel {V : Type} {G : SimpleGraph V} (σ : Index G → GraphAut G) (x : V) :
    Equiv.Perm V :=
  (σ (.inl x)).val

/-- The vertex operation `x ▷ y = s_x(y)`. -/
def vertexOp {V : Type} {G : SimpleGraph V} (σ : Index G → GraphAut G) (x y : V) : V :=
  vertexLabel σ x y

/-- The displacement group `⟨s_x s_y⟩` of a family of labels `s : X → Sym(X)`. -/
def displacementGroup {X : Type} (s : X → Equiv.Perm X) : Subgroup (Equiv.Perm X) :=
  Subgroup.closure (Set.range fun p : X × X => s p.1 * s p.2)

/-- A full system is primitive: it is a full Riemannian system whose witness group acts
primitively (transitively, preserving no partition other than the trivial ones) on vertices. -/
def IsPrimitiveSystem {V : Type} (G : SimpleGraph V) (σ : Index G → GraphAut G) : Prop :=
  IsSystem G IndexKind.full σ ∧ MulAction.IsPreprimitive (witnessGroup G IndexKind.full σ) V

/-- `M` is a minimal nontrivial normal subgroup of `H` (both inside `Sym(V)`). -/
def IsMinimalNormalIn {V : Type} (M H : Subgroup (Equiv.Perm V)) : Prop :=
  M ≤ H ∧ M ≠ ⊥ ∧ (∀ h ∈ H, ∀ m ∈ M, h * m * h⁻¹ ∈ M) ∧
    ∀ K : Subgroup (Equiv.Perm V), K ≤ M → K ≠ ⊥ → (∀ h ∈ H, ∀ k ∈ K, h * k * h⁻¹ ∈ K) →
      K = M

/-! ### Isomorphism types of operations -/

/-- Two binary operations are isomorphic. -/
def OpIso {X Y : Type} (op : X → X → X) (op' : Y → Y → Y) : Prop :=
  ∃ e : X ≃ Y, ∀ x y, e (op x y) = op' (e x) (e y)

/-- The affine operation `x ▷ y = 2x - y` on `𝔽_p^d`. -/
def affineOp (p d : ℕ) (x y : Fin d → ZMod p) : Fin d → ZMod p := 2 • x - y

/-- The core operation `x ▷ y = x y⁻¹ x` on a group. -/
def coreOp (T : Type) [Group T] (x y : T) : T := x * y⁻¹ * x

/-- `T` is a nonabelian finite simple group. -/
def IsNonabelianFiniteSimple (T : Type) [Group T] : Prop :=
  Finite T ∧ IsSimpleGroup T ∧ ∃ a b : T, a * b ≠ b * a

/-- The fixed subgroup `C_T(a) = {t : a(t) = t}` of an automorphism. -/
def fixedSubgroup {T : Type} [Group T] (a : MulAut T) : Subgroup T where
  carrier := {t | a t = t}
  one_mem' := map_one a
  mul_mem' := fun {x y} hx hy => by simp only [Set.mem_ofPred_eq, map_mul] at *; rw [hx, hy]
  inv_mem' := fun {x} hx => by simp only [Set.mem_ofPred_eq, map_inv] at *; rw [hx]

/-- `op` is isomorphic to `Q(T,a)^k`: the operation `(tC) ▷ (uC) = t·a(t⁻¹u)·C` on the left
cosets `T/C`, `C = C_T(a)`, taken coordinatewise on `(T/C)^k`. -/
def IsClassPower {X : Type} (op : X → X → X) (T : Type) [Group T] (a : MulAut T) (k : ℕ) :
    Prop :=
  ∃ e : X ≃ (Fin k → T ⧸ fixedSubgroup a), ∀ (x y : X) (t u : Fin k → T),
    (∀ i, e x i = (t i : T ⧸ fixedSubgroup a)) → (∀ i, e y i = (u i : T ⧸ fixedSubgroup a)) →
      ∀ i, e (op x y) i = ((t i * a ((t i)⁻¹ * u i) : T) : T ⧸ fixedSubgroup a)

/-- Form 1: the affine operation on `𝔽_p^d` with `p` an odd prime and `d ≥ 1`. -/
def FormAffine {X : Type} (op : X → X → X) : Prop :=
  ∃ p d : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ d ∧ OpIso op (affineOp p d)

/-- Form 2: the core of a nonabelian finite simple group. -/
def FormCore {X : Type} (op : X → X → X) : Prop :=
  ∃ (T : Type) (_ : Group T), IsNonabelianFiniteSimple T ∧ OpIso op (coreOp T)

/-- Form 3 data: `op ≅ Q(T,a)^k` for a nonabelian finite simple `T`, a nonidentity involutive
automorphism `a`, and `k ≥ 1`. -/
def IsClassForm {X : Type} (op : X → X → X) (T : Type) [Group T] (a : MulAut T) (k : ℕ) :
    Prop :=
  IsNonabelianFiniteSimple T ∧ a ≠ 1 ∧ a * a = 1 ∧ 1 ≤ k ∧ IsClassPower op T a k

/-- Form 3: `op ≅ Q(T,a)^k` for some such data. -/
def FormClass {X : Type} (op : X → X → X) : Prop :=
  ∃ (T : Type) (_ : Group T) (a : MulAut T) (k : ℕ), IsClassForm op T a k

/-- Some two `T`-conjugates of `a` (in `Aut(T)`) have trivial common stabilizer in `T`
under conjugation by inner automorphisms. -/
def HasTrivialPairStabilizer (T : Type) [Group T] (a : MulAut T) : Prop :=
  ∃ t₁ t₂ : T,
    let b := MulAut.conj t₁ * a * (MulAut.conj t₁)⁻¹
    let c := MulAut.conj t₂ * a * (MulAut.conj t₂)⁻¹
    ∀ t : T, MulAut.conj t * b * (MulAut.conj t)⁻¹ = b →
      MulAut.conj t * c * (MulAut.conj t)⁻¹ = c → t = 1

end RSGPaper


