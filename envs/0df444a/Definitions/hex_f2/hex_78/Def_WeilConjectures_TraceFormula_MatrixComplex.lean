-- Prove2me | Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
-- name    : WeilConjectures_TraceFormula_MatrixComplex
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T05:36:52.791129+00:00
-- url     : https://prove2.me/theorems/f278055d-5a3c-4956-936a-c9da07581adb
-- title:
--   Complexes of matrices over a commutative ring, their cohomology and endomorphisms
-- statement:
--   Let $R$ be a commutative ring and $r\colon\mathbb N\to\mathbb N$ a sequence of ranks.
--
--   * A **matrix complex** of ranks $r$ over $R$ is a family of matrices $d^i\in M_{r_{i+1}\times r_i}(R)$, $i\ge 0$, with
--   $$d^{i+1}\,d^i=0 .$$
--   It is the cochain complex $R^{r_0}\to R^{r_1}\to R^{r_2}\to\cdots$ of finite free modules with chosen bases.
--   * Its cocycles are $Z^i=\ker d^i\subseteq R^{r_i}$, its coboundaries are $B^i=\operatorname{im}d^{i-1}$ (with $B^0=0$), and its **cohomology** is $H^i=Z^i/B^i$.
--   * A ring homomorphism $f\colon R\to S$ sends a matrix complex $C$ over $R$ to the matrix complex $f(C)$ over $S$ obtained by applying $f$ to all entries. If $C'$ is a matrix complex over $S$ whose matrices are those of $f(C)$, applying $f$ to coordinates induces an $f$-semilinear map $H^i(C)\to H^i(C')$.
--   * An **endomorphism** of $C$ is a family of square matrices $\varphi^i\in M_{r_i}(R)$ with $\varphi^{i+1}d^i=d^i\varphi^i$. It preserves cocycles and coboundaries and induces an $R$-linear endomorphism $H^i(\varphi)$ of $H^i(C)$. Powers of endomorphisms are endomorphisms.
--   * Over a field, the trace of $\varphi^{i+1}$ restricted to $\operatorname{im}d^i$ is also defined; it is the trace of $\varphi$ on the coboundaries of degree $i+1$.
--
--   Matrix complexes are a concrete model of perfect complexes concentrated in non-negative degrees, convenient for reduction modulo powers of $\ell$ and for computing traces.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, « Rapport sur la formule des traces », 4.3, pp. 91–92 (bounded complexes of projective modules of finite type and the trace $\operatorname{Tr}(f)=\sum(-1)^i\operatorname{Tr}(f^i)$ of an endomorphism); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Ergebnisse der Mathematik (3) 13, Springer, 1988, Chapter II, §4, p. 170. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Complexes of matrices over a commutative ring, their cohomology and endomorphisms -/

noncomputable section

namespace WeilConjectures.TraceFormula

open Matrix

universe u v

/-- A complex of matrices of ranks `r` over `R`: differentials `d i` with `d (i + 1) * d i = 0`. -/
structure MatCx (R : Type u) [CommRing R] (r : ℕ → ℕ) where

  d : ∀ i, Matrix (Fin (r (i + 1))) (Fin (r i)) R

  d_d : ∀ i, d (i + 1) * d i = 0

namespace MatCx

variable {R : Type u} [CommRing R] {r : ℕ → ℕ} (C : MatCx R r)

/-- The differential `d i` as a linear map `(Fin (r i) → R) →ₗ[R] (Fin (r (i + 1)) → R)`. -/
abbrev dl (i : ℕ) : (Fin (r i) → R) →ₗ[R] (Fin (r (i + 1)) → R) := (C.d i).mulVecLin

/-- The cocycles of degree `i`: the kernel of `d i`. -/
def cyc (i : ℕ) : Submodule R (Fin (r i) → R) := LinearMap.ker (C.dl i)

/-- The coboundaries of degree `i`: the range of `d (i - 1)`, and `⊥` in degree `0`. -/
def bd : ∀ i, Submodule R (Fin (r i) → R)
  | 0 => ⊥
  | i + 1 => LinearMap.range (C.dl i)

lemma mem_cyc {i : ℕ} {z : Fin (r i) → R} : z ∈ C.cyc i ↔ C.d i *ᵥ z = 0 := Iff.rfl

lemma bd_zero : C.bd 0 = ⊥ := rfl

/-- The coboundaries of degree `i` as a submodule of the cocycles. -/
def bdIn (i : ℕ) : Submodule R (C.cyc i) := (C.bd i).comap (C.cyc i).subtype

/-- The cohomology of degree `i`: cocycles modulo coboundaries. -/
abbrev H (i : ℕ) : Type u := C.cyc i ⧸ C.bdIn i

/-- The cohomology class of a cocycle. -/
abbrev cls {i : ℕ} (z : C.cyc i) : C.H i := Submodule.Quotient.mk z

lemma cls_surjective (i : ℕ) : Function.Surjective (C.cls (i := i)) :=
  Submodule.Quotient.mk_surjective _

lemma cls_eq_zero_iff {i : ℕ} (z : C.cyc i) : C.cls z = 0 ↔ (z : Fin (r i) → R) ∈ C.bd i :=
  Submodule.Quotient.mk_eq_zero _

/-- The matrix complex over `S` obtained by applying a ring homomorphism `f : R →+* S` to all entries. -/
@[simps]
def map {S : Type v} [CommRing S] (f : R →+* S) : MatCx S r where
  d i := (C.d i).map f
  d_d i := by rw [← Matrix.map_mul, C.d_d, Matrix.map_zero _ (map_zero f)]

/-- The family `φ` is an endomorphism of the complex: `φ (i + 1) * d i = d i * φ i` for all `i`. -/
def IsEndo (φ : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) : Prop :=
  ∀ i, φ (i + 1) * C.d i = C.d i * φ i

variable {C}

lemma IsEndo.pow {φ : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (hφ : C.IsEndo φ) (m : ℕ) :
    C.IsEndo fun i ↦ φ i ^ m := by
  intro i
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [pow_succ]
    rw [Matrix.mul_assoc, hφ i, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

lemma IsEndo.mulVec {φ : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (hφ : C.IsEndo φ) (i : ℕ)
    (x : Fin (r i) → R) : φ (i + 1) *ᵥ (C.d i *ᵥ x) = C.d i *ᵥ (φ i *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hφ i]

lemma cyc_le_comap {φ : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (hφ : C.IsEndo φ) (i : ℕ) :
    C.cyc i ≤ (C.cyc i).comap (φ i).mulVecLin := fun x hx ↦ by
  change C.d i *ᵥ (φ i *ᵥ x) = 0
  rw [← hφ.mulVec, (C.mem_cyc).mp hx, Matrix.mulVec_zero]

lemma bd_le_comap {φ : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (hφ : C.IsEndo φ) :
    ∀ i, C.bd i ≤ (C.bd i).comap (φ i).mulVecLin
  | 0 => fun x hx ↦ by
    rw [C.bd_zero, Submodule.mem_bot] at hx
    rw [Submodule.mem_comap, hx, map_zero]
    exact zero_mem _
  | i + 1 => by
    rintro _ ⟨y, rfl⟩
    exact ⟨φ i *ᵥ y, (hφ.mulVec i y).symm⟩

/-- The endomorphism of the cocycles of degree `i` induced by an endomorphism of the complex. -/
def cycEndo {φ : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (hφ : C.IsEndo φ) (i : ℕ) :
    C.cyc i →ₗ[R] C.cyc i :=
  (φ i).mulVecLin.restrict (cyc_le_comap hφ i)

lemma bdIn_le_comap {φ : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (hφ : C.IsEndo φ) (i : ℕ) :
    C.bdIn i ≤ (C.bdIn i).comap (cycEndo hφ i) :=
  fun _ hx ↦ bd_le_comap hφ i hx

/-- The endomorphism of the cohomology of degree `i` induced by an endomorphism of the complex. -/
def Hendo {φ : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (hφ : C.IsEndo φ) (i : ℕ) :
    C.H i →ₗ[R] C.H i :=
  (C.bdIn i).mapQ _ (cycEndo hφ i) (bdIn_le_comap hφ i)

variable {S : Type v} [CommRing S] (f : R →+* S)

/-- Applying `f : R →+* S` to the coordinates of a vector, as an `f`-semilinear map. -/
def vmap (n : ℕ) : (Fin n → R) →ₛₗ[f] (Fin n → S) where
  toFun v := f ∘ v
  map_add' v w := funext fun j ↦ by simp
  map_smul' c v := funext fun j ↦ by simp

lemma vmap_mulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) R) (v : Fin n → R) :
    vmap f m (M *ᵥ v) = M.map f *ᵥ vmap f n v :=
  funext fun j ↦ RingHom.map_mulVec f M v j

variable {f} {C' : MatCx S r}

lemma vmap_mem_cyc (hd : ∀ i, (C.d i).map f = C'.d i) {i : ℕ} {z : Fin (r i) → R}
    (hz : z ∈ C.cyc i) : vmap f _ z ∈ C'.cyc i := by
  rw [mem_cyc, ← hd, ← vmap_mulVec, (C.mem_cyc).mp hz, map_zero]

lemma vmap_mem_bd (hd : ∀ i, (C.d i).map f = C'.d i) :
    ∀ {i : ℕ} {z : Fin (r i) → R}, z ∈ C.bd i → vmap f _ z ∈ C'.bd i
  | 0, z, hz => by
    rw [C.bd_zero, Submodule.mem_bot] at hz
    rw [hz, map_zero]
    exact zero_mem _
  | i + 1, _, ⟨y, rfl⟩ => ⟨vmap f _ y, by
    change C'.d i *ᵥ vmap f _ y = vmap f _ (C.d i *ᵥ y)
    rw [vmap_mulVec, hd]⟩

/-- The `f`-semilinear map on cocycles of degree `i` from `C` to `C'`, when the matrices of `C'` are the images under `f` of those of `C`. -/
def cycMap (hd : ∀ i, (C.d i).map f = C'.d i) (i : ℕ) : C.cyc i →ₛₗ[f] C'.cyc i :=
  ((vmap f (r i)).domRestrict (C.cyc i)).codRestrict (C'.cyc i) fun z ↦ vmap_mem_cyc hd z.2

/-- The `f`-semilinear map `C.H i → C'.H i` on cohomology, when the matrices of `C'` are the images under `f` of those of `C`. -/
def Hmap (hd : ∀ i, (C.d i).map f = C'.d i) (i : ℕ) : C.H i →ₛₗ[f] C'.H i :=
  (C.bdIn i).mapQ (C'.bdIn i) (cycMap hd i) fun _ hz ↦ vmap_mem_bd hd hz

lemma Hmap_cls (hd : ∀ i, (C.d i).map f = C'.d i) {i : ℕ} (z : C.cyc i) :
    Hmap hd i (C.cls z) = C'.cls (cycMap hd i z) := rfl

section Field

variable {K : Type u} [Field K] {C : MatCx K r} {φ : ∀ i, Matrix (Fin (r i)) (Fin (r i)) K}

lemma range_le_comap (hφ : C.IsEndo φ) (i : ℕ) :
    LinearMap.range (C.dl i) ≤ (LinearMap.range (C.dl i)).comap (φ (i + 1)).mulVecLin := by
  rintro _ ⟨y, rfl⟩
  exact ⟨φ i *ᵥ y, (hφ.mulVec i y).symm⟩

/-- Over a field, the trace of `φ (i + 1)` restricted to the range of `d i`. -/
def rangeTr (hφ : C.IsEndo φ) (i : ℕ) : K :=
  LinearMap.trace K (LinearMap.range (C.dl i)) ((φ (i + 1)).mulVecLin.restrict (range_le_comap hφ i))

/-- Over a field, the trace of an endomorphism on the coboundaries of degree `i` (zero in degree `0`). -/
def bdTr (hφ : C.IsEndo φ) : ℕ → K
  | 0 => 0
  | i + 1 => rangeTr hφ i

end Field

end MatCx

end WeilConjectures.TraceFormula


