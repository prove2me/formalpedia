-- Prove2me | Definitions.hex_dd.hex_f7.Def_HodgeComputerFormal_CechDeRham_Core
-- name    : HodgeComputerFormal_CechDeRham_Core
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T15:55:27.035324+00:00
-- url     : https://prove2.me/theorems/ddf70ab6-2f9c-5de5-83d1-3e0f16f34d3e
-- title:
--   Core: Lightweight Cochain Complexes over `K` & Algebraic de Rham Complex
-- statement:
--   Provides:
--   1. `HodgeComputer.CechDeRham.KComplex K`: `ℤ`-indexed cochain complexes of `K`-vector spaces, chain maps,
--   chain homotopies, cohomology `H n C`, quasi-isomorphisms, and `KComplex.ofNat`.
--   2. Universal algebraic de Rham exterior derivative on `ExteriorAlgebra A (KaehlerDifferential K A)`
--   via the parity-twisted super-dual algebra `E × E`, giving graded Leibniz rule, `d ∘ d = 0`,
--   preservation of exterior powers `⋀[A]^p Ω[A⁄K]`, wedge products, functoriality `deRhamMap`,
--   and the algebraic de Rham cochain complex `deRhamComplex K A`.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/Core.lean

import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Definitions.hex_58.hex_46.Def_HodgeComputerFormal_ExteriorAlgebraCompat
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# Core: Lightweight Cochain Complexes over `K` & Algebraic de Rham Complex

Provides:
1. `HodgeComputer.CechDeRham.KComplex K`: `ℤ`-indexed cochain complexes of `K`-vector spaces, chain maps,
   chain homotopies, cohomology `H n C`, quasi-isomorphisms, and `KComplex.ofNat`.
2. Universal algebraic de Rham exterior derivative on `ExteriorAlgebra A (KaehlerDifferential K A)`
   via the parity-twisted super-dual algebra `E × E`, giving graded Leibniz rule, `d ∘ d = 0`,
   preservation of exterior powers `⋀[A]^p Ω[A⁄K]`, wedge products, functoriality `deRhamMap`,
   and the algebraic de Rham cochain complex `deRhamComplex K A`.
-/

set_option autoImplicit false

noncomputable section

universe u v

namespace HodgeComputer.CechDeRham

/-! ## Part 1: Cochain Complexes of `K`-Vector Spaces -/

/-- A `ℤ`-indexed cochain complex of `K`-vector spaces. -/
structure KComplex (K : Type u) [CommRing K] where
  obj : ℤ → Type v
  [addCommGroup : ∀ n, AddCommGroup (obj n)]
  [module : ∀ n, Module K (obj n)]
  d : ∀ n : ℤ, obj n →ₗ[K] obj (n + 1)
  d_comp_d : ∀ n : ℤ, (d (n + 1)).comp (d n) = 0

attribute [instance] KComplex.addCommGroup KComplex.module

namespace KComplex

variable {K : Type u} [CommRing K]

/-- Differential from degree `i` to degree `j` when `i + 1 = j`. -/
def dEq (C : KComplex.{u, v} K) {i j : ℤ} (h : i + 1 = j) : C.obj i →ₗ[K] C.obj j :=
  h ▸ C.d i

@[simp]
lemma dEq_refl (C : KComplex.{u, v} K) (i : ℤ) : C.dEq (rfl : i + 1 = i + 1) = C.d i := rfl

lemma d_d (C : KComplex.{u, v} K) (n : ℤ) (x : C.obj n) :
    C.d (n + 1) (C.d n x) = 0 := by
  have h := LinearMap.congr_fun (C.d_comp_d n) x
  simpa using h

lemma d_dEq (C : KComplex.{u, v} K) {i j : ℤ} (h : i + 1 = j) (x : C.obj i) :
    C.d j (C.dEq h x) = 0 := by
  subst h
  exact C.d_d i x

/-- Transport an element across equal degrees. -/
def objEq (C : KComplex.{u, v} K) {i j : ℤ} (h : i = j) : C.obj i ≃ₗ[K] C.obj j :=
  h ▸ LinearEquiv.refl K (C.obj i)

@[simp]
lemma objEq_refl (C : KComplex.{u, v} K) (i : ℤ) :
    C.objEq (rfl : i = i) = LinearEquiv.refl K (C.obj i) := rfl

lemma objEq_d (C : KComplex.{u, v} K) {i j : ℤ} (h : i + 1 = j) (x : C.obj i) :
    C.objEq h (C.d i x) = C.dEq h x := by
  subst h
  rfl

/-- Helper object family for `KComplex.ofNat`. -/
def ofNatObj (X : ℕ → Type v) : ℤ → Type v
  | Int.ofNat m => X m
  | Int.negSucc _ => PUnit

instance ofNatObj.instAddCommGroup (X : ℕ → Type v) [∀ n, AddCommGroup (X n)] :
    ∀ n : ℤ, AddCommGroup (ofNatObj X n)
  | Int.ofNat m => inferInstanceAs (AddCommGroup (X m))
  | Int.negSucc _ => inferInstanceAs (AddCommGroup PUnit)

instance ofNatObj.instModule (X : ℕ → Type v) [∀ n, AddCommGroup (X n)] [∀ n, Module K (X n)] :
    ∀ n : ℤ, Module K (ofNatObj X n)
  | Int.ofNat m => inferInstanceAs (Module K (X m))
  | Int.negSucc _ => inferInstanceAs (Module K PUnit)

/-- Construct a `ℤ`-indexed `KComplex K` from a `ℕ`-indexed one by padding with `PUnit` in `< 0`. -/
def ofNat (X : ℕ → Type v) [∀ n, AddCommGroup (X n)] [∀ n, Module K (X n)]
    (d : ∀ n : ℕ, X n →ₗ[K] X (n + 1))
    (hd : ∀ n : ℕ, (d (n + 1)).comp (d n) = 0) : KComplex.{u, v} K where
  obj := ofNatObj X
  d := fun n => match n with
    | Int.ofNat m => d m
    | Int.negSucc _ => 0
  d_comp_d := fun n => match n with
    | Int.ofNat m => hd m
    | Int.negSucc 0 => LinearMap.ext fun _ => by simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero]
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

/-- The cocycles `Z^n(C) = ker (C.d n)`. -/
abbrev cycles (C : KComplex.{u, v} K) (n : ℤ) : Submodule K (C.obj n) :=
  LinearMap.ker (C.d n)

/-- The coboundaries `B^n(C) = range (C.dEq (sub_add_cancel n 1))` viewed inside `C.obj n`. -/
def boundaries (C : KComplex.{u, v} K) (n : ℤ) : Submodule K (C.obj n) :=
  LinearMap.range (C.dEq (sub_add_cancel n 1))

lemma boundaries_le_cycles (C : KComplex.{u, v} K) (n : ℤ) :
    C.boundaries n ≤ C.cycles n := by
  rintro x ⟨y, rfl⟩
  exact C.d_dEq (sub_add_cancel n 1) y

/-- The submodule of coboundaries inside cocycles `Z^n(C)`. -/
def boundariesInCycles (C : KComplex.{u, v} K) (n : ℤ) : Submodule K (C.cycles n) :=
  (C.boundaries n).comap (C.cycles n).subtype

/-- The `n`-th cohomology `K`-module `H^n(C) = Z^n(C) / B^n(C)`. -/
abbrev H (C : KComplex.{u, v} K) (n : ℤ) : Type v :=
  C.cycles n ⧸ C.boundariesInCycles n

/-- Quotient class of a cocycle in `H^n(C)`. -/
def mkH (C : KComplex.{u, v} K) (n : ℤ) (x : C.obj n) (hx : C.d n x = 0) : C.H n :=
  Submodule.Quotient.mk ⟨x, hx⟩

lemma mkH_eq_zero_iff (C : KComplex.{u, v} K) (n : ℤ) (x : C.obj n) (hx : C.d n x = 0) :
    C.mkH n x hx = 0 ↔ x ∈ C.boundaries n := by
  rw [mkH, Submodule.Quotient.mk_eq_zero]
  rfl

lemma mkH_eq_mkH_iff (C : KComplex.{u, v} K) (n : ℤ) (x y : C.obj n)
    (hx : C.d n x = 0) (hy : C.d n y = 0) :
    C.mkH n x hx = C.mkH n y hy ↔ x - y ∈ C.boundaries n := by
  rw [mkH, mkH, Submodule.Quotient.eq]
  rfl

lemma mem_boundaries_iff (C : KComplex.{u, v} K) (n : ℤ) (x : C.obj n) :
    x ∈ C.boundaries n ↔ ∃ y : C.obj (n - 1), C.dEq (sub_add_cancel n 1) y = x :=
  Iff.rfl

private lemma dEq_objEq (C : KComplex.{u, v} K) {i j k : ℤ}
    (h1 : i = j) (h2 : j + 1 = k) (h3 : i + 1 = k) (x : C.obj i) :
    C.dEq h2 (C.objEq h1 x) = C.dEq h3 x := by
  subst h1; subst h2; rfl

lemma mem_boundaries_succ_iff (C : KComplex.{u, v} K) (n : ℤ) (x : C.obj (n + 1)) :
    x ∈ C.boundaries (n + 1) ↔ ∃ y : C.obj n, C.d n y = x := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨C.objEq (add_sub_cancel_right n 1) y, ?_⟩
    exact C.dEq_objEq (add_sub_cancel_right n 1) rfl (sub_add_cancel (n + 1) 1) y
  · rintro ⟨y, rfl⟩
    refine ⟨C.objEq (add_sub_cancel_right n 1).symm y, ?_⟩
    exact C.dEq_objEq (add_sub_cancel_right n 1).symm (sub_add_cancel (n + 1) 1) rfl y

lemma H_subsingleton_iff (C : KComplex.{u, v} K) (n : ℤ) :
    Subsingleton (C.H n) ↔ C.cycles n ≤ C.boundaries n := by
  constructor
  · intro h x hx
    have h0 : C.mkH n x hx = 0 := Subsingleton.elim _ _
    exact (C.mkH_eq_zero_iff n x hx).mp h0
  · intro h
    refine ⟨fun a b => ?_⟩
    induction a using Submodule.Quotient.induction_on with | H a =>
    induction b using Submodule.Quotient.induction_on with | H b =>
    rw [Submodule.Quotient.eq]
    change (a.1 - b.1) ∈ C.boundaries n
    exact h (show C.d n (a.1 - b.1) = 0 by
      rw [map_sub, LinearMap.mem_ker.mp a.2, LinearMap.mem_ker.mp b.2, sub_self])

end KComplex

/-- A morphism (cochain map) between `KComplex K`s. -/
structure KChainMap {K : Type u} [CommRing K] (A B : KComplex.{u, v} K) where
  f : ∀ n : ℤ, A.obj n →ₗ[K] B.obj n
  comm : ∀ n : ℤ, (B.d n).comp (f n) = (f (n + 1)).comp (A.d n)

namespace KChainMap

variable {K : Type u} [CommRing K]

@[ext]
lemma ext {A B : KComplex.{u, v} K} {φ ψ : KChainMap A B}
    (h : ∀ n : ℤ, φ.f n = ψ.f n) : φ = ψ := by
  cases φ; cases ψ
  congr
  funext n
  exact h n

lemma comm_apply {A B : KComplex.{u, v} K} (φ : KChainMap A B) (n : ℤ) (x : A.obj n) :
    B.d n (φ.f n x) = φ.f (n + 1) (A.d n x) := by
  have h := LinearMap.congr_fun (φ.comm n) x
  simpa using h

lemma comm_dEq {A B : KComplex.{u, v} K} (φ : KChainMap A B) {i j : ℤ} (h : i + 1 = j)
    (x : A.obj i) : B.dEq h (φ.f i x) = φ.f j (A.dEq h x) := by
  subst h
  exact φ.comm_apply i x

/-- Identity chain map. -/
def id (A : KComplex.{u, v} K) : KChainMap A A where
  f := fun _ => LinearMap.id
  comm := fun _ => by ext; rfl

/-- Composition of chain maps. -/
def comp {A B C : KComplex.{u, v} K} (ψ : KChainMap B C) (φ : KChainMap A B) :
    KChainMap A C where
  f := fun n => (ψ.f n).comp (φ.f n)
  comm := fun n => by
    ext x
    simp [ψ.comm_apply, φ.comm_apply]

/-- Zero chain map. -/
def zero (A B : KComplex.{u, v} K) : KChainMap A B where
  f := fun _ => 0
  comm := fun _ => by ext; simp

/-- Induced map on cohomology `H^n(A) →ₗ[K] H^n(B)`. -/
def mapH {A B : KComplex.{u, v} K} (φ : KChainMap A B) (n : ℤ) :
    A.H n →ₗ[K] B.H n :=
  Submodule.mapQ (A.boundariesInCycles n) (B.boundariesInCycles n)
    ((φ.f n).restrict fun x hx => by
      simp only [KComplex.cycles, LinearMap.mem_ker] at hx ⊢
      rw [φ.comm_apply, hx, map_zero])
    (by
      rintro ⟨x, hx⟩ hbx
      change φ.f n x ∈ B.boundaries n
      obtain ⟨y, hy⟩ : x ∈ A.boundaries n := hbx
      exact ⟨φ.f (n - 1) y, by rw [φ.comm_dEq (sub_add_cancel n 1), hy]⟩)

@[simp]
lemma mapH_mkH {A B : KComplex.{u, v} K} (φ : KChainMap A B) (n : ℤ) (x : A.obj n)
    (hx : A.d n x = 0) :
    φ.mapH n (A.mkH n x hx) = B.mkH n (φ.f n x) (by rw [φ.comm_apply, hx, map_zero]) :=
  rfl

@[simp]
lemma mapH_id (A : KComplex.{u, v} K) (n : ℤ) :
    (KChainMap.id A).mapH n = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  induction x using Submodule.Quotient.induction_on with | H x =>
  rfl

lemma mapH_comp {A B C : KComplex.{u, v} K} (ψ : KChainMap B C) (φ : KChainMap A B) (n : ℤ) :
    (ψ.comp φ).mapH n = (ψ.mapH n).comp (φ.mapH n) := by
  refine LinearMap.ext fun x => ?_
  induction x using Submodule.Quotient.induction_on with | H x =>
  rfl

/-- A chain map is a quasi-isomorphism if it induces bijections on all cohomology groups. -/
def IsQuasiIso {A B : KComplex.{u, v} K} (φ : KChainMap A B) : Prop :=
  ∀ n : ℤ, Function.Bijective (φ.mapH n)

lemma IsQuasiIso.comp {A B C : KComplex.{u, v} K} {ψ : KChainMap B C} {φ : KChainMap A B}
    (hψ : ψ.IsQuasiIso) (hφ : φ.IsQuasiIso) : (ψ.comp φ).IsQuasiIso := fun n => by
  rw [mapH_comp]
  exact (hψ n).comp (hφ n)

/-- Extract the linear equivalence on `H^n` from a quasi-isomorphism. -/
def IsQuasiIso.equiv {A B : KComplex.{u, v} K} {φ : KChainMap A B} (h : φ.IsQuasiIso) (n : ℤ) :
    A.H n ≃ₗ[K] B.H n :=
  LinearEquiv.ofBijective (φ.mapH n) (h n)

end KChainMap

/-- A chain homotopy `h : φ ≃ ψ` satisfies `φ_n - ψ_n = d_{n-1} ∘ h_n + h_{n+1} ∘ d_n`. -/
structure KHomotopy {K : Type u} [CommRing K] {A B : KComplex.{u, v} K}
    (φ ψ : KChainMap A B) where
  h : ∀ n : ℤ, A.obj n →ₗ[K] B.obj (n - 1)
  eq : ∀ (n : ℤ) (x : A.obj n),
    φ.f n x - ψ.f n x =
      B.dEq (sub_add_cancel n 1) (h n x) +
      B.objEq (add_sub_cancel_right n 1) (h (n + 1) (A.d n x))

lemma KHomotopy.mapH_eq {K : Type u} [CommRing K] {A B : KComplex.{u, v} K}
    {φ ψ : KChainMap A B} (H : KHomotopy φ ψ) (n : ℤ) :
    φ.mapH n = ψ.mapH n := by
  refine LinearMap.ext fun x => ?_
  induction x using Submodule.Quotient.induction_on with | H x =>
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq]
  change φ.f n x.1 - ψ.f n x.1 ∈ B.boundaries n
  refine ⟨H.h n x.1, ?_⟩
  have heq := H.eq n x.1
  have hx : A.d n x.1 = 0 := x.2
  rw [hx, map_zero, map_zero, add_zero] at heq
  exact heq.symm

lemma KChainMap.isQuasiIso_of_homotopyEquiv {K : Type u} [CommRing K] {A B : KComplex.{u, v} K}
    (φ : KChainMap A B) (ψ : KChainMap B A)
    (h1 : KHomotopy (ψ.comp φ) (KChainMap.id A))
    (h2 : KHomotopy (φ.comp ψ) (KChainMap.id B)) :
    φ.IsQuasiIso := fun n => by
  refine ⟨Function.LeftInverse.injective (g := ψ.mapH n) fun x => ?_,
          Function.RightInverse.surjective (g := ψ.mapH n) fun y => ?_⟩
  · have := LinearMap.congr_fun (h1.mapH_eq n) x
    simpa [KChainMap.mapH_comp] using this
  · have := LinearMap.congr_fun (h2.mapH_eq n) y
    simpa [KChainMap.mapH_comp] using this

/-! ## Part 2: Universal Algebraic de Rham Algebra & Exterior Derivative -/

section DeRham

variable (K : Type u) [CommRing K] (A : Type v) [CommRing A] [Algebra K A]

/-- The full exterior algebra of Kähler differentials `⋀•_A Ω[A⁄K]`. -/
abbrev DeRhamAlg : Type v := ExteriorAlgebra A (KaehlerDifferential K A)

/-- The `p`-th module of Kähler `p`-forms `Ω^p_{A/K} = ⋀[A]^p Ω[A⁄K]`. -/
abbrev deRhamModule (p : ℕ) : Type v := ⋀[A]^p (KaehlerDifferential K A)

private lemma ιMulti_succ {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (k : ℕ) (v : Fin (k + 1) → M) :
    ExteriorAlgebra.ιMulti R (k + 1) v =
      ExteriorAlgebra.ι R (v 0) * ExteriorAlgebra.ιMulti R k (Fin.tail v) := by
  simp [ExteriorAlgebra.ιMulti_apply, Fin.tail, Matrix.vecTail]

/-- Parity involution `σ : E →ₐ[A] E` acting as `(-1)^p` on `⋀^p`. -/
def deRhamParity : DeRhamAlg K A →ₐ[A] DeRhamAlg K A :=
  ExteriorAlgebra.lift A ⟨-(ExteriorAlgebra.ι A), fun m => by simp⟩

@[simp]
lemma deRhamParity_ι (m : KaehlerDifferential K A) :
    deRhamParity K A (ExteriorAlgebra.ι A m) = -ExteriorAlgebra.ι A m := by
  simp [deRhamParity]

@[simp]
lemma deRhamParity_comp_self :
    (deRhamParity K A).comp (deRhamParity K A) = AlgHom.id A (DeRhamAlg K A) := by
  ext m
  simp

@[simp]
lemma deRhamParity_apply_self (x : DeRhamAlg K A) :
    deRhamParity K A (deRhamParity K A x) = x :=
  AlgHom.congr_fun (deRhamParity_comp_self K A) x

lemma deRhamParity_mul_ι_comm (x : DeRhamAlg K A) (m : KaehlerDifferential K A) :
    deRhamParity K A x * ExteriorAlgebra.ι A m = ExteriorAlgebra.ι A m * x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [AlgHom.commutes, Algebra.commutes]
  | ι v =>
    rw [deRhamParity_ι, neg_mul]
    have h := ExteriorAlgebra.ι_add_mul_swap (R := A) v m
    exact neg_eq_of_add_eq_zero_right h
  | add x y hx hy =>
    rw [map_add, add_mul, mul_add, hx, hy]
  | mul x y hx hy =>
    rw [map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]

private lemma deRhamParity_ιMulti (p : ℕ) (v : Fin p → KaehlerDifferential K A) :
    deRhamParity K A (ExteriorAlgebra.ιMulti A p v) =
      (-1 : ℤ) ^ p • ExteriorAlgebra.ιMulti A p v := by
  induction p with
  | zero =>
    simp [ExteriorAlgebra.ιMulti_apply]
  | succ k ih =>
    rw [ιMulti_succ, map_mul, deRhamParity_ι, ih (Fin.tail v)]
    rw [pow_succ, mul_comm, mul_smul, neg_mul, neg_one_smul, mul_smul_comm]

lemma deRhamParity_mem_exteriorPower {p : ℕ} {x : DeRhamAlg K A}
    (hx : x ∈ ⋀[A]^p (KaehlerDifferential K A)) :
    deRhamParity K A x = (-1 : ℤ) ^ p • x := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree A p] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨v, rfl⟩
    exact deRhamParity_ιMulti K A p v
  · simp
  · intro u v _ _ hu hv
    rw [map_add, hu, hv, smul_add]
  · intro a u _ hu
    rw [map_smul, hu, smul_comm]

/-- Auxiliary structure for the parity-twisted super-dual algebra `E × E`, where
`(x₁, y₁) * (x₂, y₂) = (x₁ * x₂, y₁ * x₂ + σ(x₁) * y₂)`. -/
structure DeRhamSuperDual where
  fst : DeRhamAlg K A
  snd : DeRhamAlg K A

namespace DeRhamSuperDual

variable {K A}

@[ext]
lemma ext {u v : DeRhamSuperDual K A} (h1 : u.fst = v.fst) (h2 : u.snd = v.snd) : u = v := by
  cases u; cases v; simp_all

instance : Zero (DeRhamSuperDual K A) := ⟨⟨0, 0⟩⟩
instance : One (DeRhamSuperDual K A) := ⟨⟨1, 0⟩⟩
instance : Add (DeRhamSuperDual K A) := ⟨fun u v => ⟨u.fst + v.fst, u.snd + v.snd⟩⟩
instance : Neg (DeRhamSuperDual K A) := ⟨fun u => ⟨-u.fst, -u.snd⟩⟩
instance : Sub (DeRhamSuperDual K A) := ⟨fun u v => ⟨u.fst - v.fst, u.snd - v.snd⟩⟩
instance : Mul (DeRhamSuperDual K A) :=
  ⟨fun u v => ⟨u.fst * v.fst, u.snd * v.fst + deRhamParity K A u.fst * v.snd⟩⟩

@[simp] lemma zero_fst : (0 : DeRhamSuperDual K A).fst = 0 := rfl
@[simp] lemma zero_snd : (0 : DeRhamSuperDual K A).snd = 0 := rfl
@[simp] lemma one_fst : (1 : DeRhamSuperDual K A).fst = 1 := rfl
@[simp] lemma one_snd : (1 : DeRhamSuperDual K A).snd = 0 := rfl
@[simp] lemma add_fst (u v : DeRhamSuperDual K A) : (u + v).fst = u.fst + v.fst := rfl
@[simp] lemma add_snd (u v : DeRhamSuperDual K A) : (u + v).snd = u.snd + v.snd := rfl
@[simp] lemma neg_fst (u : DeRhamSuperDual K A) : (-u).fst = -u.fst := rfl
@[simp] lemma neg_snd (u : DeRhamSuperDual K A) : (-u).snd = -u.snd := rfl
@[simp] lemma sub_fst (u v : DeRhamSuperDual K A) : (u - v).fst = u.fst - v.fst := rfl
@[simp] lemma sub_snd (u v : DeRhamSuperDual K A) : (u - v).snd = u.snd - v.snd := rfl
@[simp] lemma mul_fst (u v : DeRhamSuperDual K A) : (u * v).fst = u.fst * v.fst := rfl
@[simp] lemma mul_snd (u v : DeRhamSuperDual K A) :
    (u * v).snd = u.snd * v.fst + deRhamParity K A u.fst * v.snd := rfl

instance : Ring (DeRhamSuperDual K A) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  left_distrib a b c := by ext <;> simp [mul_add, add_assoc, add_left_comm]
  right_distrib a b c := by ext <;> simp [add_mul, map_add, add_assoc, add_left_comm]
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by
    ext
    · simp [mul_assoc]
    · simp [add_mul, mul_add, map_mul, mul_assoc, add_assoc]
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp

/-- The ring homomorphism `Φ : A →+* DeRhamSuperDual K A`, `a ↦ (a, ι(Da))`. -/
def phi : A →+* DeRhamSuperDual K A where
  toFun a := ⟨algebraMap A (DeRhamAlg K A) a, ExteriorAlgebra.ι A (KaehlerDifferential.D K A a)⟩
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp only [mul_snd, Derivation.leibniz, map_add, map_smul, AlgHom.commutes, Algebra.smul_def]
      rw [Algebra.commutes (r := b)]
      abel
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp [map_add]

lemma phi_comm (a : A) (u : DeRhamSuperDual K A) : phi a * u = u * phi a := by
  ext
  · simp [phi, Algebra.commutes]
  · simp only [mul_snd, phi, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, AlgHom.commutes]
    rw [deRhamParity_mul_ι_comm K A u.fst (KaehlerDifferential.D K A a),
        Algebra.commutes a u.snd, add_comm]

/-- `A`-algebra structure on `DeRhamSuperDual K A` via `Φ`. -/
@[instance_reducible]
def algA : Algebra A (DeRhamSuperDual K A) :=
  phi.toAlgebra' phi_comm

/-- `K`-algebra structure on `DeRhamSuperDual K A` via `Φ ∘ algebraMap K A`. -/
@[instance_reducible]
def algK : Algebra K (DeRhamSuperDual K A) :=
  (phi.comp (algebraMap K A)).toAlgebra' fun k u => phi_comm (algebraMap K A k) u

attribute [local instance] algA algK

lemma isScalarTowerKA : IsScalarTower K A (DeRhamSuperDual K A) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

attribute [local instance] isScalarTowerKA

/-- The `K`-derivation `δ : A → DeRhamSuperDual K A`, `a ↦ (ι(Da), 0)`. -/
def delta : Derivation K A (DeRhamSuperDual K A) where
  toFun a := ⟨ExteriorAlgebra.ι A (KaehlerDifferential.D K A a), 0⟩
  map_add' a b := by ext <;> simp [map_add]
  map_smul' k a := by
    ext
    · change ExteriorAlgebra.ι A (KaehlerDifferential.D K A (k • a)) =
        algebraMap A (DeRhamAlg K A) (algebraMap K A k) *
          ExteriorAlgebra.ι A (KaehlerDifferential.D K A a)
      rw [Derivation.map_smul, ← algebraMap_smul A k, map_smul, Algebra.smul_def]
    · change (0 : DeRhamAlg K A) =
        ExteriorAlgebra.ι A (KaehlerDifferential.D K A (algebraMap K A k)) *
          ExteriorAlgebra.ι A (KaehlerDifferential.D K A a) +
        deRhamParity K A (algebraMap A (DeRhamAlg K A) (algebraMap K A k)) * 0
      simp [Derivation.map_algebraMap]
  map_one_eq_zero' := by ext <;> simp
  leibniz' a b := by
    ext
    · change ExteriorAlgebra.ι A (KaehlerDifferential.D K A (a * b)) =
        algebraMap A (DeRhamAlg K A) a * ExteriorAlgebra.ι A (KaehlerDifferential.D K A b) +
        algebraMap A (DeRhamAlg K A) b * ExteriorAlgebra.ι A (KaehlerDifferential.D K A a)
      rw [Derivation.leibniz, map_add, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def]
    · change (0 : DeRhamAlg K A) =
        (ExteriorAlgebra.ι A (KaehlerDifferential.D K A a) *
          ExteriorAlgebra.ι A (KaehlerDifferential.D K A b) +
          deRhamParity K A (algebraMap A (DeRhamAlg K A) a) * 0) +
        (ExteriorAlgebra.ι A (KaehlerDifferential.D K A b) *
          ExteriorAlgebra.ι A (KaehlerDifferential.D K A a) +
          deRhamParity K A (algebraMap A (DeRhamAlg K A) b) * 0)
      simp [ExteriorAlgebra.ι_add_mul_swap]

/-- The lifted `A`-linear map `Ψ : Ω[A⁄K] →ₗ[A] DeRhamSuperDual K A`. -/
def psi : KaehlerDifferential K A →ₗ[A] DeRhamSuperDual K A :=
  delta.liftKaehlerDifferential

lemma psi_D (a : A) :
    psi (KaehlerDifferential.D K A a) =
      ⟨ExteriorAlgebra.ι A (KaehlerDifferential.D K A a), 0⟩ :=
  Derivation.liftKaehlerDifferential_comp_D delta a

lemma psi_fst (ω : KaehlerDifferential K A) :
    (psi ω).fst = ExteriorAlgebra.ι A ω := by
  have hmem : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨a, rfl⟩
    simp [psi_D]
  · simp
  · intro x y _ _ hx hy
    simp [map_add, hx, hy]
  · intro a x _ hx
    rw [map_smul, LinearMap.map_smul, Algebra.smul_def]
    change (phi a * psi x).fst = _
    simp [phi, hx, Algebra.smul_def]

lemma psi_snd_mem_two (ω : KaehlerDifferential K A) :
    (psi ω).snd ∈ ⋀[A]^2 (KaehlerDifferential K A) := by
  have hmem : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨a, rfl⟩
    simp [psi_D]
  · simp
  · intro x y _ _ hx hy
    simp [map_add, Submodule.add_mem _ hx hy]
  · intro a x _ hx
    rw [map_smul]
    change (phi a * psi x).snd ∈ _
    simp only [mul_snd, phi, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, AlgHom.commutes]
    rw [psi_fst]
    refine Submodule.add_mem _ ?_ ?_
    · have h1 : ExteriorAlgebra.ι A (KaehlerDifferential.D K A a) ∈
          ⋀[A]^1 (KaehlerDifferential K A) := by simp
      have h2 : ExteriorAlgebra.ι A x ∈ ⋀[A]^1 (KaehlerDifferential K A) := by simp
      simpa using SetLike.GradedMul.mul_mem h1 h2
    · rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ a hx

lemma psi_sq_zero (ω : KaehlerDifferential K A) : psi ω * psi ω = 0 := by
  ext
  · simp [psi_fst]
  · simp only [mul_snd, zero_snd, psi_fst, deRhamParity_ι, neg_mul]
    have h2 := psi_snd_mem_two ω
    have hcomm : (psi ω).snd * ExteriorAlgebra.ι A ω = ExteriorAlgebra.ι A ω * (psi ω).snd := by
      have hp := deRhamParity_mem_exteriorPower K A h2
      have h1 := deRhamParity_mul_ι_comm K A (psi ω).snd ω
      simpa [hp] using h1
    rw [hcomm, add_neg_cancel]

/-- The universal `A`-algebra hom `d̃ : E →ₐ[A] DeRhamSuperDual K A`. -/
def dTilde : DeRhamAlg K A →ₐ[A] DeRhamSuperDual K A :=
  ExteriorAlgebra.lift A ⟨psi, psi_sq_zero⟩

lemma dTilde_fst (x : DeRhamAlg K A) : (dTilde x).fst = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [AlgHom.commutes]
    rfl
  | ι ω =>
    simp [dTilde, psi_fst]
  | add x y hx hy =>
    simp [map_add, hx, hy]
  | mul x y hx hy =>
    simp [map_mul, hx, hy]

end DeRhamSuperDual

/-- The algebraic exterior derivative `d : ⋀• Ω[A⁄K] →ₗ[K] ⋀• Ω[A⁄K]`. -/
def deRhamTotalDiff : DeRhamAlg K A →ₗ[K] DeRhamAlg K A where
  toFun x := (DeRhamSuperDual.dTilde (K := K) (A := A) x).snd
  map_add' x y := by simp [map_add]
  map_smul' k x := by
    let _ := DeRhamSuperDual.algA (K := K) (A := A)
    let _ := DeRhamSuperDual.algK (K := K) (A := A)
    have _ := DeRhamSuperDual.isScalarTowerKA (K := K) (A := A)
    change (DeRhamSuperDual.dTilde (K := K) (A := A) ((algebraMap K A k) • x)).snd =
      k • (DeRhamSuperDual.dTilde (K := K) (A := A) x).snd
    rw [map_smul]
    change (DeRhamSuperDual.phi (algebraMap K A k) * DeRhamSuperDual.dTilde x).snd = _
    simp only [DeRhamSuperDual.mul_snd, DeRhamSuperDual.phi, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, Derivation.map_algebraMap, map_zero, zero_mul, zero_add, AlgHom.commutes]
    rw [← Algebra.smul_def, algebraMap_smul]

@[simp]
lemma deRhamTotalDiff_algebraMap (a : A) :
    deRhamTotalDiff K A (algebraMap A (DeRhamAlg K A) a) =
      ExteriorAlgebra.ι A (KaehlerDifferential.D K A a) := by
  let _ := DeRhamSuperDual.algA (K := K) (A := A)
  change (DeRhamSuperDual.dTilde (algebraMap A (DeRhamAlg K A) a)).snd = _
  rw [AlgHom.commutes]
  rfl

@[simp]
lemma deRhamTotalDiff_ι_D (a : A) :
    deRhamTotalDiff K A (ExteriorAlgebra.ι A (KaehlerDifferential.D K A a)) = 0 := by
  change (DeRhamSuperDual.dTilde (ExteriorAlgebra.ι A (KaehlerDifferential.D K A a))).snd = 0
  simp [DeRhamSuperDual.dTilde, DeRhamSuperDual.psi_D]

/-- Graded Leibniz rule on the full exterior algebra. -/
lemma deRhamTotalDiff_mul (x y : DeRhamAlg K A) :
    deRhamTotalDiff K A (x * y) =
      deRhamTotalDiff K A x * y + deRhamParity K A x * deRhamTotalDiff K A y := by
  change (DeRhamSuperDual.dTilde (x * y)).snd = _
  rw [map_mul, DeRhamSuperDual.mul_snd, DeRhamSuperDual.dTilde_fst, DeRhamSuperDual.dTilde_fst]
  rfl

lemma deRhamTotalDiff_parity (x : DeRhamAlg K A) :
    deRhamTotalDiff K A (deRhamParity K A x) = -deRhamParity K A (deRhamTotalDiff K A x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [AlgHom.commutes, deRhamTotalDiff_algebraMap, deRhamParity_ι, neg_neg]
  | ι ω =>
    have hmem : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨a, rfl⟩
      rw [deRhamParity_ι, map_neg, deRhamTotalDiff_ι_D, map_zero, neg_zero]
    · simp
    · intro u v _ _ hu hv
      simp only [map_add] at hu hv ⊢
      rw [hu, hv, neg_add]
    · intro a u _ hu
      rw [map_smul, Algebra.smul_def, map_mul, AlgHom.commutes, deRhamTotalDiff_mul,
          deRhamTotalDiff_mul, map_add, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes,
          deRhamTotalDiff_algebraMap, deRhamParity_ι, deRhamParity_ι]
      rw [deRhamParity_ι] at hu
      rw [hu]
      simp only [neg_mul, mul_neg]
      abel
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | mul x y hx hy =>
    rw [map_mul, deRhamTotalDiff_mul, deRhamTotalDiff_mul, map_add, map_mul, map_mul,
        deRhamParity_apply_self, hx, hy]
    simp only [neg_mul, mul_neg]
    abel

/-- `d ∘ d = 0` on the full exterior algebra. -/
lemma deRhamTotalDiff_comp_self (x : DeRhamAlg K A) :
    deRhamTotalDiff K A (deRhamTotalDiff K A x) = 0 := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [deRhamTotalDiff_algebraMap, deRhamTotalDiff_ι_D]
  | ι ω =>
    have hmem : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨a, rfl⟩
      rw [deRhamTotalDiff_ι_D, map_zero]
    · simp
    · intro u v _ _ hu hv
      simp [map_add, hu, hv]
    · intro a u _ hu
      rw [map_smul, Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap,
          AlgHom.commutes, map_add, deRhamTotalDiff_mul, deRhamTotalDiff_ι_D, zero_mul,
          zero_add, deRhamParity_ι, neg_mul, deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap,
          AlgHom.commutes, hu, mul_zero, add_zero, neg_add_cancel]
  | add x y hx hy =>
    simp [map_add, hx, hy]
  | mul x y hx hy =>
    rw [deRhamTotalDiff_mul, map_add, deRhamTotalDiff_mul, deRhamTotalDiff_mul,
        hx, hy, zero_mul, mul_zero, zero_add, add_zero, deRhamTotalDiff_parity,
        neg_mul, add_neg_cancel]

private lemma deRhamTotalDiff_ιMulti_mem (p : ℕ) (v : Fin p → KaehlerDifferential K A) :
    deRhamTotalDiff K A (ExteriorAlgebra.ιMulti A p v) ∈
      ⋀[A]^(p + 1) (KaehlerDifferential K A) := by
  induction p with
  | zero =>
    simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_zero, List.prod_nil]
    have h1 : (1 : DeRhamAlg K A) = algebraMap A (DeRhamAlg K A) 1 := by simp
    rw [h1, deRhamTotalDiff_algebraMap, Derivation.map_one_eq_zero, map_zero]
    exact Submodule.zero_mem _
  | succ k ih =>
    rw [ιMulti_succ, deRhamTotalDiff_mul]
    refine Submodule.add_mem _ ?_ ?_
    · have h2 : deRhamTotalDiff K A (ExteriorAlgebra.ι A (v 0)) ∈
          ⋀[A]^2 (KaehlerDifferential K A) := by
        change (DeRhamSuperDual.dTilde (ExteriorAlgebra.ι A (v 0))).snd ∈
          ⋀[A]^2 (KaehlerDifferential K A)
        simp only [DeRhamSuperDual.dTilde, ExteriorAlgebra.lift_ι_apply]
        exact DeRhamSuperDual.psi_snd_mem_two (v 0)
      have hk : ExteriorAlgebra.ιMulti A k (Fin.tail v) ∈
          ⋀[A]^k (KaehlerDifferential K A) :=
        ExteriorAlgebra.ιMulti_range A k (Set.mem_range_self _)
      have hmul := SetLike.GradedMul.mul_mem h2 hk
      rwa [show 2 + k = k + 1 + 1 by omega] at hmul
    · have h1 : deRhamParity K A (ExteriorAlgebra.ι A (v 0)) ∈
          ⋀[A]^1 (KaehlerDifferential K A) := by
        rw [deRhamParity_ι]
        exact Submodule.neg_mem _ (by simp)
      have hmul := SetLike.GradedMul.mul_mem h1 (ih (Fin.tail v))
      rwa [show 1 + (k + 1) = k + 1 + 1 by omega] at hmul

/-- `d` maps `⋀^p` into `⋀^{p+1}`. -/
lemma deRhamTotalDiff_mem_exteriorPower {p : ℕ} {x : DeRhamAlg K A}
    (hx : x ∈ ⋀[A]^p (KaehlerDifferential K A)) :
    deRhamTotalDiff K A x ∈ ⋀[A]^(p + 1) (KaehlerDifferential K A) := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree A p] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨v, rfl⟩
    exact deRhamTotalDiff_ιMulti_mem K A p v
  · simp
  · intro u v _ _ hu hv
    rw [map_add]
    exact Submodule.add_mem _ hu hv
  · intro a u hu hdu
    rw [ExteriorAlgebra.ιMulti_span_fixedDegree A p] at hu
    rw [Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap, AlgHom.commutes]
    refine Submodule.add_mem _ ?_ ?_
    · have h1 : ExteriorAlgebra.ι A (KaehlerDifferential.D K A a) ∈
          ⋀[A]^1 (KaehlerDifferential K A) := by simp
      have hmul := SetLike.GradedMul.mul_mem h1 hu
      rwa [show 1 + p = p + 1 by omega] at hmul
    · rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ a hdu

/-- The exterior derivative `d : Ω^p_{A/K} →ₗ[K] Ω^{p+1}_{A/K}`. -/
def deRhamDiff (p : ℕ) : deRhamModule K A p →ₗ[K] deRhamModule K A (p + 1) where
  toFun ω := ⟨deRhamTotalDiff K A ω.1, deRhamTotalDiff_mem_exteriorPower K A ω.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

@[simp]
lemma deRhamDiff_coe (p : ℕ) (ω : deRhamModule K A p) :
    (deRhamDiff K A p ω).1 = deRhamTotalDiff K A ω.1 := rfl

lemma deRhamDiff_comp_eq_zero (p : ℕ) :
    (deRhamDiff K A (p + 1)).comp (deRhamDiff K A p) = 0 := by
  ext ω
  exact deRhamTotalDiff_comp_self K A ω.1

/-- The `A`-bilinear wedge product `Ω^p_{A/K} →ₗ[A] Ω^q_{A/K} →ₗ[A] Ω^{p+q}_{A/K}`. -/
def deRhamWedge (p q : ℕ) :
    deRhamModule K A p →ₗ[A] deRhamModule K A q →ₗ[A] deRhamModule K A (p + q) where
  toFun α :=
    { toFun := fun β => ⟨α.1 * β.1, SetLike.GradedMul.mul_mem α.2 β.2⟩
      map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (mul_smul_comm _ _ _) }
  map_add' _ _ := by ext; exact add_mul _ _ _
  map_smul' _ _ := by ext; exact smul_mul_assoc _ _ _

@[simp]
lemma deRhamWedge_coe (p q : ℕ) (α : deRhamModule K A p) (β : deRhamModule K A q) :
    (deRhamWedge K A p q α β).1 = α.1 * β.1 := rfl

/-- Graded Leibniz rule for `deRhamDiff` and `deRhamWedge`. -/
lemma deRhamDiff_wedge (p q : ℕ) (α : deRhamModule K A p) (β : deRhamModule K A q) :
    (deRhamDiff K A (p + q) (deRhamWedge K A p q α β)).1 =
      (deRhamWedge K A (p + 1) q (deRhamDiff K A p α) β).1 +
      (-1 : ℤ) ^ p • (deRhamWedge K A p (q + 1) α (deRhamDiff K A q β)).1 := by
  simp only [deRhamDiff_coe, deRhamWedge_coe, deRhamTotalDiff_mul]
  rw [deRhamParity_mem_exteriorPower K A α.2, smul_mul_assoc]

/-- The algebraic de Rham cochain complex `Ω•_{A/K}` as a `KComplex K`. -/
def deRhamComplex : KComplex.{u, v} K :=
  KComplex.ofNat (fun p => deRhamModule K A p)
    (fun p => deRhamDiff K A p)
    (fun p => deRhamDiff_comp_eq_zero K A p)

end DeRham

/-! ## Part 3: Functoriality of Algebraic de Rham Complex -/

section Functoriality

variable {K : Type u} [CommRing K]
variable {A B C : Type v} [CommRing A] [CommRing B] [CommRing C]
variable [Algebra K A] [Algebra K B] [Algebra K C]

/-- Pushforward of Kähler differentials along `f : A →ₐ[K] B` without introducing global
`Algebra A B` diamonds. -/
def kaehlerMap (f : A →ₐ[K] B) :
    KaehlerDifferential K A →ₗ[K] KaehlerDifferential K B := by
  letI : Algebra A B := f.toRingHom.toAlgebra
  haveI : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun k => (f.commutes k).symm
  exact (KaehlerDifferential.map K K A B).restrictScalars K

lemma kaehlerMap_D (f : A →ₐ[K] B) (a : A) :
    kaehlerMap f (KaehlerDifferential.D K A a) = KaehlerDifferential.D K B (f a) := by
  let _ : Algebra A B := f.toRingHom.toAlgebra
  have _ : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun k => (f.commutes k).symm
  exact KaehlerDifferential.map_D K K A B a

lemma kaehlerMap_smul (f : A →ₐ[K] B) (a : A) (ω : KaehlerDifferential K A) :
    kaehlerMap f (a • ω) = f a • kaehlerMap f ω := by
  let _ : Algebra A B := f.toRingHom.toAlgebra
  have _ : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun k => (f.commutes k).symm
  exact (KaehlerDifferential.map K K A B).map_smul a ω

lemma kaehlerMap_id : kaehlerMap (AlgHom.id K A) = LinearMap.id := by
  apply LinearMap.ext
  intro ω
  have hmem : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨a, rfl⟩
    simp [kaehlerMap_D]
  · simp
  · intro x y _ _ hx hy; simp [map_add, hx, hy]
  · intro a x _ hx; simp [kaehlerMap_smul, hx]

lemma kaehlerMap_comp (g : B →ₐ[K] C) (f : A →ₐ[K] B) :
    kaehlerMap (g.comp f) = (kaehlerMap g).comp (kaehlerMap f) := by
  apply LinearMap.ext
  intro ω
  have hmem : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨a, rfl⟩
    simp [kaehlerMap_D]
  · simp
  · intro x y _ _ hx hy; simp [map_add, hx, hy]
  · intro a x _ hx; simp [kaehlerMap_smul, hx]

/-- Pushforward on the full exterior algebra `DeRhamAlg K A →ₐ[K] DeRhamAlg K B`. -/
def deRhamAlgMap (f : A →ₐ[K] B) : DeRhamAlg K A →ₐ[K] DeRhamAlg K B := by
  letI : Algebra A (DeRhamAlg K B) :=
    ((algebraMap B (DeRhamAlg K B)).comp f.toRingHom).toAlgebra' fun a x =>
      Algebra.commutes (f a) x
  letI : IsScalarTower K A (DeRhamAlg K B) :=
    IsScalarTower.of_algebraMap_eq fun k => by
      change algebraMap K (DeRhamAlg K B) k = algebraMap B (DeRhamAlg K B) (f (algebraMap K A k))
      rw [f.commutes, ← IsScalarTower.algebraMap_apply K B (DeRhamAlg K B)]
  let ιMap : KaehlerDifferential K A →ₗ[A] DeRhamAlg K B :=
    { toFun := fun ω => ExteriorAlgebra.ι B (kaehlerMap f ω)
      map_add' := fun _ _ => by simp [map_add]
      map_smul' := fun a x => by
        change ExteriorAlgebra.ι B (kaehlerMap f (a • x)) =
          algebraMap B (DeRhamAlg K B) (f a) * ExteriorAlgebra.ι B (kaehlerMap f x)
        rw [kaehlerMap_smul, map_smul, Algebra.smul_def] }
  exact (ExteriorAlgebra.lift A ⟨ιMap, fun _ => ExteriorAlgebra.ι_sq_zero _⟩).restrictScalars K

@[simp]
lemma deRhamAlgMap_algebraMap (f : A →ₐ[K] B) (a : A) :
    deRhamAlgMap f (algebraMap A (DeRhamAlg K A) a) = algebraMap B (DeRhamAlg K B) (f a) := by
  let _ : Algebra A (DeRhamAlg K B) :=
    ((algebraMap B (DeRhamAlg K B)).comp f.toRingHom).toAlgebra' fun a x =>
      Algebra.commutes (f a) x
  exact AlgHom.commutes (ExteriorAlgebra.lift A _) a

@[simp]
lemma deRhamAlgMap_ι (f : A →ₐ[K] B) (ω : KaehlerDifferential K A) :
    deRhamAlgMap f (ExteriorAlgebra.ι A ω) = ExteriorAlgebra.ι B (kaehlerMap f ω) := by
  dsimp only [deRhamAlgMap, AlgHom.coe_restrictScalars']
  rw [ExteriorAlgebra.lift_ι_apply]
  rfl

lemma deRhamAlgMap_id : deRhamAlgMap (AlgHom.id K A) = AlgHom.id K (DeRhamAlg K A) := by
  apply AlgHom.ext
  intro x
  induction x using ExteriorAlgebra.induction with
  | algebraMap a => simp
  | ι ω => simp [kaehlerMap_id]
  | add x y hx hy => simp [map_add, hx, hy]
  | mul x y hx hy => simp [map_mul, hx, hy]

lemma deRhamAlgMap_comp (g : B →ₐ[K] C) (f : A →ₐ[K] B) :
    deRhamAlgMap (g.comp f) = (deRhamAlgMap g).comp (deRhamAlgMap f) := by
  apply AlgHom.ext
  intro x
  induction x using ExteriorAlgebra.induction with
  | algebraMap a => simp
  | ι ω => simp [kaehlerMap_comp]
  | add x y hx hy => simp [map_add, hx, hy]
  | mul x y hx hy => simp [map_mul, hx, hy]

lemma deRhamAlgMap_parity (f : A →ₐ[K] B) (x : DeRhamAlg K A) :
    deRhamAlgMap f (deRhamParity K A x) = deRhamParity K B (deRhamAlgMap f x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a => simp [AlgHom.commutes]
  | ι ω => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | mul x y hx hy => simp [map_mul, hx, hy]

/-- `deRhamAlgMap` commutes with the algebraic exterior derivative `d`. -/
lemma deRhamAlgMap_totalDiff (f : A →ₐ[K] B) (x : DeRhamAlg K A) :
    deRhamAlgMap f (deRhamTotalDiff K A x) = deRhamTotalDiff K B (deRhamAlgMap f x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [deRhamTotalDiff_algebraMap, deRhamAlgMap_ι, kaehlerMap_D,
        deRhamAlgMap_algebraMap, deRhamTotalDiff_algebraMap]
  | ι ω =>
    have hmem : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨a, rfl⟩
      rw [deRhamTotalDiff_ι_D, map_zero, deRhamAlgMap_ι, kaehlerMap_D, deRhamTotalDiff_ι_D]
    · simp
    · intro u v _ _ hu hv
      simp [map_add, hu, hv]
    · intro a u _ hu
      rw [map_smul, Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap,
          AlgHom.commutes, map_add, map_mul, map_mul, map_mul, deRhamAlgMap_ι, kaehlerMap_D,
          deRhamAlgMap_algebraMap, hu, deRhamAlgMap_ι,
          deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap, AlgHom.commutes]
  | add x y hx hy =>
    simp [map_add, hx, hy]
  | mul x y hx hy =>
    rw [deRhamTotalDiff_mul, map_add, map_mul, map_mul, hx, hy, deRhamAlgMap_parity,
        map_mul, deRhamTotalDiff_mul]

private lemma deRhamAlgMap_ιMulti_mem (f : A →ₐ[K] B) (p : ℕ)
    (v : Fin p → KaehlerDifferential K A) :
    deRhamAlgMap f (ExteriorAlgebra.ιMulti A p v) ∈ ⋀[B]^p (KaehlerDifferential K B) := by
  induction p with
  | zero =>
    simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_zero, List.prod_nil, map_one]
    have h1 : (1 : DeRhamAlg K B) = ExteriorAlgebra.ιMulti B 0 Fin.elim0 := by
      simp [ExteriorAlgebra.ιMulti_apply]
    rw [h1]
    exact ExteriorAlgebra.ιMulti_range B 0 (Set.mem_range_self _)
  | succ k ih =>
    rw [ιMulti_succ, map_mul, deRhamAlgMap_ι]
    have h1 : ExteriorAlgebra.ι B (kaehlerMap f (v 0)) ∈ ⋀[B]^1 (KaehlerDifferential K B) := by
      simp
    have hmul := SetLike.GradedMul.mul_mem h1 (ih (Fin.tail v))
    rwa [show 1 + k = k + 1 by omega] at hmul

lemma deRhamAlgMap_mem_exteriorPower (f : A →ₐ[K] B) {p : ℕ} {x : DeRhamAlg K A}
    (hx : x ∈ ⋀[A]^p (KaehlerDifferential K A)) :
    deRhamAlgMap f x ∈ ⋀[B]^p (KaehlerDifferential K B) := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree A p] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨v, rfl⟩
    exact deRhamAlgMap_ιMulti_mem f p v
  · simp
  · intro u v _ _ hu hv
    rw [map_add]
    exact Submodule.add_mem _ hu hv
  · intro a u _ hu
    rw [Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap, ← Algebra.smul_def]
    exact Submodule.smul_mem _ (f a) hu

/-- Functorial pushforward on `p`-forms `Ω^p_{A/K} →ₗ[K] Ω^p_{B/K}`. -/
def deRhamMap (f : A →ₐ[K] B) (p : ℕ) : deRhamModule K A p →ₗ[K] deRhamModule K B p where
  toFun ω := ⟨deRhamAlgMap f ω.1, deRhamAlgMap_mem_exteriorPower f ω.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

@[simp]
lemma deRhamMap_coe (f : A →ₐ[K] B) (p : ℕ) (ω : deRhamModule K A p) :
    (deRhamMap f p ω).1 = deRhamAlgMap f ω.1 := rfl

lemma deRhamMap_id (p : ℕ) : deRhamMap (AlgHom.id K A) p = LinearMap.id := by
  ext ω
  exact AlgHom.congr_fun deRhamAlgMap_id ω.1

lemma deRhamMap_comp (g : B →ₐ[K] C) (f : A →ₐ[K] B) (p : ℕ) :
    deRhamMap (g.comp f) p = (deRhamMap g p).comp (deRhamMap f p) := by
  ext ω
  exact AlgHom.congr_fun (deRhamAlgMap_comp g f) ω.1

lemma deRhamMap_diff (f : A →ₐ[K] B) (p : ℕ) (ω : deRhamModule K A p) :
    deRhamMap f (p + 1) (deRhamDiff K A p ω) = deRhamDiff K B p (deRhamMap f p ω) :=
  Subtype.ext (deRhamAlgMap_totalDiff f ω.1)

lemma deRhamMap_wedge (f : A →ₐ[K] B) (p q : ℕ)
    (α : deRhamModule K A p) (β : deRhamModule K A q) :
    deRhamMap f (p + q) (deRhamWedge K A p q α β) =
      deRhamWedge K B p q (deRhamMap f p α) (deRhamMap f q β) :=
  Subtype.ext (map_mul _ _ _)

/-- Induced cochain map `Ω•_{A/K} → Ω•_{B/K}` on algebraic de Rham complexes. -/
def deRhamComplexMap (f : A →ₐ[K] B) :
    KChainMap (deRhamComplex K A) (deRhamComplex K B) where
  f := fun n => match n with
    | Int.ofNat p => deRhamMap f p
    | Int.negSucc _ => 0
  comm := fun n => match n with
    | Int.ofNat p => by
      ext ω
      exact (deRhamMap_diff f p ω).symm
    | Int.negSucc 0 => LinearMap.ext fun _ => by
      change (0 : deRhamModule K B 0) = deRhamMap f 0 (0 : deRhamModule K A 0)
      rw [map_zero]
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

lemma deRhamComplexMap_id :
    deRhamComplexMap (AlgHom.id K A) = KChainMap.id (deRhamComplex K A) := by
  apply KChainMap.ext
  intro n
  cases n with
  | ofNat p => exact deRhamMap_id (K := K) (A := A) p
  | negSucc _ => exact LinearMap.ext fun _ => rfl

lemma deRhamComplexMap_comp (g : B →ₐ[K] C) (f : A →ₐ[K] B) :
    deRhamComplexMap (g.comp f) = (deRhamComplexMap g).comp (deRhamComplexMap f) := by
  apply KChainMap.ext
  intro n
  cases n with
  | ofNat p => exact deRhamMap_comp g f p
  | negSucc _ => exact LinearMap.ext fun _ => rfl

end Functoriality

end HodgeComputer.CechDeRham


