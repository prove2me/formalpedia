-- Prove2me | Definitions.hex_a9.hex_61.Def_WeilConjectures_TraceFormula_MatrixComplexHomotopy
-- name    : WeilConjectures_TraceFormula_MatrixComplexHomotopy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T21:58:50.596393+00:00
-- url     : https://prove2.me/theorems/a96135e3-40f2-46f8-aea4-5a6341d6060c
-- title:
--   Maps, homotopies and homotopy equivalences of matrix complexes, and the maps they induce on cohomology
-- statement:
--   Let $R$ be a commutative ring. Matrix complexes $C$, $D$ of ranks $r$, $r'$ over $R$ are as in `MatrixComplex` (differentials $d^i_C\in M_{r_{i+1}\times r_i}(R)$ with $d^{i+1}d^i=0$, starting in degree $0$).
--
--   - A **map** $f:C\to D$ is a family $f^i\in M_{r'_i\times r_i}(R)$ with $f^{i+1}d^i_C=d^i_Df^i$. Identities and composites of maps are maps, and applying a ring map $\rho:R\to S$ to all entries sends maps to maps.
--   - For $s^i\in M_{r'_i\times r_{i+1}}(R)$, the **correction** is $h(s)^0=s^0d^0_C$ and $h(s)^{i+1}=d^i_Ds^i+s^{i+1}d^{i+1}_C$. Two families $f,g$ are **homotopic** if $g=f+h(s)$ for some $s$. This is an equivalence relation, compatible with composition by maps on either side and with change of rings; $h$ is additive in $s$ and commutes with $\rho$.
--   - A **homotopy equivalence** $C\simeq D$ is a pair of maps $f:C\to D$, $g:D\to C$ with $gf$ homotopic to the identity of $C$ and $fg$ homotopic to the identity of $D$. Homotopy equivalences have identities, inverses, composites and images under change of rings; a pair of mutually inverse maps is one.
--   - A map $f$ preserves cocycles and coboundaries and induces $R$-linear maps $H^i(f):H^i(C)\to H^i(D)$, functorial ($H^i(\mathrm{id})=\mathrm{id}$, $H^i(gf)=H^i(g)H^i(f)$). **Homotopic maps induce the same map on cohomology**, so a homotopy equivalence induces $R$-linear isomorphisms $H^i(C)\cong H^i(D)$.
--   - The maps $H^i(f)$ commute with the semilinear maps induced on cohomology by a change of rings $\rho$ (when the differentials and $f$ reduce to those of the target complexes).
--
--   Since the complexes start in degree $0$, the correction in degree $0$ has only the term $s^0d^0_C$; it agrees with the usual definition of a homotopy for complexes concentrated in non-negative degrees.
--
--   **Formalization Note.** Maps are recorded by their matrices and a separate predicate `IsHom`; endomorphisms in the sense of `MatrixComplex` (`IsEndo`) are exactly maps $C\to C$. $R$ lives in universe $u$, the target ring of a change of rings in universe $v$.
-- source:
--   Auxiliary statements of this formalization (homotopies of complexes of finite free modules, standard homological algebra); matrix complexes model perfect complexes as in P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, « Rapport sur la formule des traces », 4.3, pp. 91–92. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Maps, homotopies and homotopy equivalences of matrix complexes, and the maps they induce on cohomology -/

noncomputable section

open Matrix

namespace WeilConjectures.TraceFormula.Minimal

open WeilConjectures.TraceFormula

universe u v

variable {R : Type u} [CommRing R] {r r' r'' r''' : ℕ → ℕ}

/-- The family `f` is a map of matrix complexes `C → D`: `f (i + 1) * C.d i = D.d i * f i` for all `i`. -/
def IsHom (C : MatCx R r) (D : MatCx R r') (f : ∀ i, Matrix (Fin (r' i)) (Fin (r i)) R) : Prop :=
  ∀ i, f (i + 1) * C.d i = D.d i * f i

/-- The correction `s ↦ (s 0 * C.d 0, D.d i * s i + s (i + 1) * C.d (i + 1))` attached to a family of matrices `s` of degree `-1`. -/
def hcorr (C : MatCx R r) (D : MatCx R r') (s : ∀ i, Matrix (Fin (r' i)) (Fin (r (i + 1))) R) :
    ∀ i, Matrix (Fin (r' i)) (Fin (r i)) R
  | 0 => s 0 * C.d 0
  | i + 1 => D.d i * s i + s (i + 1) * C.d (i + 1)

/-- Two families `f`, `g` are homotopic: `g = f + hcorr C D s` for some `s`. -/
def Htpic (C : MatCx R r) (D : MatCx R r') (f g : ∀ i, Matrix (Fin (r' i)) (Fin (r i)) R) :
    Prop :=
  ∃ s : ∀ i, Matrix (Fin (r' i)) (Fin (r (i + 1))) R, ∀ i, g i = f i + hcorr C D s i

variable {C : MatCx R r} {D : MatCx R r'} {E : MatCx R r''} {F : MatCx R r'''}

lemma hcorr_zero : hcorr C D (fun _ ↦ 0) = fun _ ↦ 0 := by
  funext i
  cases i <;> simp [hcorr]

lemma hcorr_add (s t : ∀ i, Matrix (Fin (r' i)) (Fin (r (i + 1))) R) (i : ℕ) :
    hcorr C D (fun j ↦ s j + t j) i = hcorr C D s i + hcorr C D t i := by
  cases i with
  | zero => simp [hcorr, Matrix.add_mul]
  | succ i => simp only [hcorr, Matrix.add_mul, Matrix.mul_add]; abel

lemma hcorr_neg (s : ∀ i, Matrix (Fin (r' i)) (Fin (r (i + 1))) R) (i : ℕ) :
    hcorr C D (fun j ↦ - s j) i = - hcorr C D s i := by
  cases i with
  | zero => simp [hcorr]
  | succ i => simp only [hcorr, Matrix.neg_mul, Matrix.mul_neg]; abel

lemma hcorr_congr {C' : MatCx R r} {D' : MatCx R r'} (hC : ∀ i, C.d i = C'.d i)
    (hD : ∀ i, D.d i = D'.d i) (s : ∀ i, Matrix (Fin (r' i)) (Fin (r (i + 1))) R) :
    hcorr C D s = hcorr C' D' s := by
  funext i
  cases i with
  | zero => simp only [hcorr, hC]
  | succ i => simp only [hcorr, hC, hD]

namespace IsHom

lemma congr {C' : MatCx R r} {D' : MatCx R r'} {f : ∀ i, Matrix (Fin (r' i)) (Fin (r i)) R}
    (hf : IsHom C D f) (hC : ∀ i, C.d i = C'.d i) (hD : ∀ i, D.d i = D'.d i) : IsHom C' D' f :=
  fun i ↦ by rw [← hC, ← hD]; exact hf i

lemma one (C : MatCx R r) : IsHom C C fun _ ↦ 1 := fun i ↦ by rw [Matrix.one_mul, Matrix.mul_one]

lemma comp {f : ∀ i, Matrix (Fin (r' i)) (Fin (r i)) R} {g : ∀ i, Matrix (Fin (r'' i)) (Fin (r' i)) R}
    (hf : IsHom C D f) (hg : IsHom D E g) : IsHom C E fun i ↦ g i * f i := fun i ↦ by
  rw [Matrix.mul_assoc, hf i, ← Matrix.mul_assoc, hg i, Matrix.mul_assoc]

lemma mulVec {f : ∀ i, Matrix (Fin (r' i)) (Fin (r i)) R} (hf : IsHom C D f) (i : ℕ)
    (x : Fin (r i) → R) : f (i + 1) *ᵥ (C.d i *ᵥ x) = D.d i *ᵥ (f i *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hf i]

lemma endo_iff {φ : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} : IsHom C C φ ↔ C.IsEndo φ := Iff.rfl

lemma map {S : Type v} [CommRing S] (ρ : R →+* S) {f : ∀ i, Matrix (Fin (r' i)) (Fin (r i)) R}
    (hf : IsHom C D f) : IsHom (C.map ρ) (D.map ρ) fun i ↦ (f i).map ρ := fun i ↦ by
  simp only [MatCx.map_d]
  rw [← Matrix.map_mul, hf i, Matrix.map_mul]

end IsHom

lemma mul_hcorr {k : ∀ i, Matrix (Fin (r'' i)) (Fin (r' i)) R} (hk : IsHom D E k)
    (s : ∀ i, Matrix (Fin (r' i)) (Fin (r (i + 1))) R) (i : ℕ) :
    k i * hcorr C D s i = hcorr C E (fun j ↦ k j * s j) i := by
  cases i with
  | zero => simp only [hcorr, Matrix.mul_assoc]
  | succ i =>
    simp only [hcorr, Matrix.mul_add]
    rw [← Matrix.mul_assoc (k (i + 1)) (D.d i), hk i, Matrix.mul_assoc, Matrix.mul_assoc]

lemma hcorr_mul {C' : MatCx R r''} {k : ∀ i, Matrix (Fin (r i)) (Fin (r'' i)) R} (hk : IsHom C' C k)
    (s : ∀ i, Matrix (Fin (r' i)) (Fin (r (i + 1))) R) (i : ℕ) :
    hcorr C D s i * k i = hcorr C' D (fun j ↦ s j * k (j + 1)) i := by
  cases i with
  | zero => simp only [hcorr, Matrix.mul_assoc, hk 0]
  | succ i => simp only [hcorr, Matrix.add_mul, Matrix.mul_assoc, hk (i + 1)]

lemma hcorr_map {S : Type v} [CommRing S] (ρ : R →+* S)
    (s : ∀ i, Matrix (Fin (r' i)) (Fin (r (i + 1))) R) (i : ℕ) :
    (hcorr C D s i).map ρ = hcorr (C.map ρ) (D.map ρ) (fun j ↦ (s j).map ρ) i := by
  cases i with
  | zero => simp only [hcorr, Matrix.map_mul, MatCx.map_d]
  | succ i =>
    simp only [hcorr, MatCx.map_d]
    rw [Matrix.map_add _ (map_add ρ), Matrix.map_mul, Matrix.map_mul]

namespace Htpic

variable {f g h : ∀ i, Matrix (Fin (r' i)) (Fin (r i)) R}

lemma of_eq (hfg : ∀ i, f i = g i) : Htpic C D f g :=
  ⟨fun _ ↦ 0, fun i ↦ by rw [hcorr_zero, add_zero, hfg]⟩

lemma symm (hfg : Htpic C D f g) : Htpic C D g f := by
  obtain ⟨s, hs⟩ := hfg
  exact ⟨fun j ↦ - s j, fun i ↦ by rw [hcorr_neg, hs i, add_neg_cancel_right]⟩

lemma trans (hfg : Htpic C D f g) (hgh : Htpic C D g h) : Htpic C D f h := by
  obtain ⟨s, hs⟩ := hfg
  obtain ⟨t, ht⟩ := hgh
  exact ⟨fun j ↦ s j + t j, fun i ↦ by rw [hcorr_add, ht i, hs i, add_assoc]⟩

lemma congr {f' g' : ∀ i, Matrix (Fin (r' i)) (Fin (r i)) R} (hfg : Htpic C D f g)
    (hf : ∀ i, f i = f' i) (hg : ∀ i, g i = g' i) : Htpic C D f' g' :=
  ((of_eq hf).symm.trans hfg).trans (of_eq hg)

lemma congr_cx {C' : MatCx R r} {D' : MatCx R r'} (hfg : Htpic C D f g) (hC : ∀ i, C.d i = C'.d i)
    (hD : ∀ i, D.d i = D'.d i) : Htpic C' D' f g := by
  obtain ⟨s, hs⟩ := hfg
  exact ⟨s, fun i ↦ by rw [hs i, hcorr_congr hC hD]⟩

lemma comp_left {k : ∀ i, Matrix (Fin (r'' i)) (Fin (r' i)) R} (hk : IsHom D E k)
    (hfg : Htpic C D f g) : Htpic C E (fun i ↦ k i * f i) (fun i ↦ k i * g i) := by
  obtain ⟨s, hs⟩ := hfg
  exact ⟨fun j ↦ k j * s j, fun i ↦ by dsimp only; rw [hs i, Matrix.mul_add, mul_hcorr hk]⟩

lemma comp_right {C' : MatCx R r''} {k : ∀ i, Matrix (Fin (r i)) (Fin (r'' i)) R}
    (hk : IsHom C' C k) (hfg : Htpic C D f g) : Htpic C' D (fun i ↦ f i * k i) (fun i ↦ g i * k i) := by
  obtain ⟨s, hs⟩ := hfg
  exact ⟨fun j ↦ s j * k (j + 1), fun i ↦ by dsimp only; rw [hs i, Matrix.add_mul, hcorr_mul hk]⟩

lemma map {S : Type v} [CommRing S] (ρ : R →+* S) (hfg : Htpic C D f g) :
    Htpic (C.map ρ) (D.map ρ) (fun i ↦ (f i).map ρ) (fun i ↦ (g i).map ρ) := by
  obtain ⟨s, hs⟩ := hfg
  exact ⟨fun j ↦ (s j).map ρ, fun i ↦ by dsimp only; rw [hs i, Matrix.map_add _ (map_add ρ), hcorr_map]⟩

end Htpic

/-- A homotopy equivalence of matrix complexes: maps `f : C → D` and `g : D → C` with `g ∘ f` and `f ∘ g` homotopic to the identities. -/
structure HEquiv (C : MatCx R r) (D : MatCx R r') where

  f : ∀ i, Matrix (Fin (r' i)) (Fin (r i)) R

  g : ∀ i, Matrix (Fin (r i)) (Fin (r' i)) R
  hf : IsHom C D f
  hg : IsHom D C g
  gf : Htpic C C (fun _ ↦ 1) fun i ↦ g i * f i
  fg : Htpic D D (fun _ ↦ 1) fun i ↦ f i * g i

namespace HEquiv

/-- The identity homotopy equivalence. -/
@[simps]
def refl (C : MatCx R r) : HEquiv C C where
  f _ := 1
  g _ := 1
  hf := IsHom.one C
  hg := IsHom.one C
  gf := Htpic.of_eq fun _ ↦ (Matrix.mul_one _).symm
  fg := Htpic.of_eq fun _ ↦ (Matrix.mul_one _).symm

/-- The inverse homotopy equivalence, exchanging `f` and `g`. -/
@[simps]
def symm (K : HEquiv C D) : HEquiv D C where
  f := K.g
  g := K.f
  hf := K.hg
  hg := K.hf
  gf := K.fg
  fg := K.gf

/-- The composite of two homotopy equivalences. -/
@[simps]
def trans (K : HEquiv C D) (L : HEquiv D E) : HEquiv C E where
  f i := L.f i * K.f i
  g i := K.g i * L.g i
  hf := K.hf.comp L.hf
  hg := L.hg.comp K.hg
  gf := by
    have h := (L.gf.comp_left K.hg).comp_right K.hf
    refine K.gf.trans (h.congr (fun i ↦ ?_) fun i ↦ ?_)
    · rw [Matrix.mul_one]
    · simp only [Matrix.mul_assoc]
  fg := by
    have h := (K.fg.comp_left L.hf).comp_right L.hg
    refine L.fg.trans (h.congr (fun i ↦ ?_) fun i ↦ ?_)
    · rw [Matrix.mul_one]
    · simp only [Matrix.mul_assoc]

/-- The image of a homotopy equivalence under a ring homomorphism applied to all entries. -/
def map {S : Type v} [CommRing S] (ρ : R →+* S) (K : HEquiv C D) : HEquiv (C.map ρ) (D.map ρ) where
  f i := (K.f i).map ρ
  g i := (K.g i).map ρ
  hf := K.hf.map ρ
  hg := K.hg.map ρ
  gf := (K.gf.map ρ).congr (fun _ ↦ Matrix.map_one _ (map_zero ρ) (map_one ρ))
    fun _ ↦ Matrix.map_mul
  fg := (K.fg.map ρ).congr (fun _ ↦ Matrix.map_one _ (map_zero ρ) (map_one ρ))
    fun _ ↦ Matrix.map_mul

/-- The homotopy equivalence given by two mutually inverse maps of matrix complexes. -/
@[simps]
def ofInv (f : ∀ i, Matrix (Fin (r' i)) (Fin (r i)) R) (g : ∀ i, Matrix (Fin (r i)) (Fin (r' i)) R)
    (hf : IsHom C D f) (hg : IsHom D C g) (hgf : ∀ i, g i * f i = 1) (hfg : ∀ i, f i * g i = 1) :
    HEquiv C D where
  f := f
  g := g
  hf := hf
  hg := hg
  gf := Htpic.of_eq fun i ↦ (hgf i).symm
  fg := Htpic.of_eq fun i ↦ (hfg i).symm

end HEquiv

section Coh

variable {f : ∀ i, Matrix (Fin (r' i)) (Fin (r i)) R}

lemma mem_cyc_of_isHom (hf : IsHom C D f) {i : ℕ} {x : Fin (r i) → R} (hx : x ∈ C.cyc i) :
    f i *ᵥ x ∈ D.cyc i := by
  change D.d i *ᵥ (f i *ᵥ x) = 0
  rw [← hf.mulVec, (C.mem_cyc).mp hx, Matrix.mulVec_zero]

lemma mem_bd_of_isHom (hf : IsHom C D f) :
    ∀ {i : ℕ} {x : Fin (r i) → R}, x ∈ C.bd i → f i *ᵥ x ∈ D.bd i
  | 0, x, hx => by
    rw [C.bd_zero, Submodule.mem_bot] at hx
    rw [hx, Matrix.mulVec_zero]
    exact zero_mem _
  | i + 1, _, ⟨y, rfl⟩ => ⟨f i *ᵥ y, (hf.mulVec i y).symm⟩

/-- The `R`-linear map on cocycles of degree `i` induced by a map of matrix complexes. -/
def cycHom (hf : IsHom C D f) (i : ℕ) : C.cyc i →ₗ[R] D.cyc i :=
  (f i).mulVecLin.restrict fun _ hx ↦ mem_cyc_of_isHom hf hx

lemma cycHom_coe (hf : IsHom C D f) {i : ℕ} (z : C.cyc i) :
    (cycHom hf i z : Fin (r' i) → R) = f i *ᵥ (z : Fin (r i) → R) := rfl

/-- The `R`-linear map on cohomology of degree `i` induced by a map of matrix complexes. -/
def Hhom (hf : IsHom C D f) (i : ℕ) : C.H i →ₗ[R] D.H i :=
  (C.bdIn i).mapQ (D.bdIn i) (cycHom hf i) fun _ hz ↦ mem_bd_of_isHom hf hz

lemma Hhom_cls (hf : IsHom C D f) {i : ℕ} (z : C.cyc i) :
    Hhom hf i (C.cls z) = D.cls (cycHom hf i z) := rfl

lemma Hhom_eq_of_htpic {g : ∀ i, Matrix (Fin (r' i)) (Fin (r i)) R} (hf : IsHom C D f)
    (hg : IsHom C D g) (h : Htpic C D f g) (i : ℕ) : Hhom hg i = Hhom hf i := by
  obtain ⟨s, hs⟩ := h
  refine Submodule.linearMap_qext _ (LinearMap.ext fun z ↦ ?_)
  change D.cls (cycHom hg i z) = D.cls (cycHom hf i z)
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, D.cls_eq_zero_iff]
  have hz : C.d i *ᵥ (z : Fin (r i) → R) = 0 := z.2
  have hv : ((cycHom hg i z - cycHom hf i z : D.cyc i) : Fin (r' i) → R) =
      hcorr C D s i *ᵥ (z : Fin (r i) → R) := by
    change g i *ᵥ (z : Fin (r i) → R) - f i *ᵥ (z : Fin (r i) → R) = _
    rw [hs i, Matrix.add_mulVec, add_sub_cancel_left]
  rw [hv]
  cases i with
  | zero =>
    rw [MatCx.bd_zero, Submodule.mem_bot]
    change (s 0 * C.d 0) *ᵥ _ = 0
    rw [← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]
  | succ i =>
    refine ⟨s i *ᵥ (z : Fin (r (i + 1)) → R), ?_⟩
    change D.d i *ᵥ (s i *ᵥ _) = (D.d i * s i + s (i + 1) * C.d (i + 1)) *ᵥ _
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hz,
      Matrix.mulVec_zero, add_zero]

lemma Hhom_comp {g : ∀ i, Matrix (Fin (r'' i)) (Fin (r' i)) R} (hf : IsHom C D f)
    (hg : IsHom D E g) (i : ℕ) : Hhom (hf.comp hg) i = Hhom hg i ∘ₗ Hhom hf i := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun z ↦ ?_)
  change E.cls (cycHom (hf.comp hg) i z) = E.cls (cycHom hg i (cycHom hf i z))
  congr 1
  exact Subtype.ext (by simp [cycHom_coe, Matrix.mulVec_mulVec])

lemma Hhom_one (i : ℕ) : Hhom (IsHom.one C) i = LinearMap.id := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun z ↦ ?_)
  change C.cls (cycHom (IsHom.one C) i z) = C.cls z
  congr 1
  exact Subtype.ext (by simp [cycHom_coe])

lemma Hhom_comp_apply {g : ∀ i, Matrix (Fin (r'' i)) (Fin (r' i)) R} (hf : IsHom C D f)
    (hg : IsHom D E g) (i : ℕ) (x : C.H i) : Hhom (hf.comp hg) i x = Hhom hg i (Hhom hf i x) := by
  rw [Hhom_comp]; rfl

/-- The `R`-linear isomorphism on cohomology of degree `i` induced by a homotopy equivalence. -/
def HEquiv.Hiso (K : HEquiv C D) (i : ℕ) : C.H i ≃ₗ[R] D.H i where
  __ := Hhom K.hf i
  invFun := Hhom K.hg i
  left_inv x := by
    show Hhom K.hg i (Hhom K.hf i x) = x
    rw [← Hhom_comp_apply, Hhom_eq_of_htpic (IsHom.one C) _ K.gf, Hhom_one]; rfl
  right_inv x := by
    show Hhom K.hf i (Hhom K.hg i x) = x
    rw [← Hhom_comp_apply, Hhom_eq_of_htpic (IsHom.one D) _ K.fg, Hhom_one]; rfl

lemma HEquiv.Hiso_apply (K : HEquiv C D) (i : ℕ) (x : C.H i) : K.Hiso i x = Hhom K.hf i x := rfl

lemma Hmap_Hhom {S : Type v} [CommRing S] {ρ : R →+* S} {C' : MatCx S r} {D' : MatCx S r'}
    (hC : ∀ i, (C.d i).map ρ = C'.d i) (hD : ∀ i, (D.d i).map ρ = D'.d i)
    {f' : ∀ i, Matrix (Fin (r' i)) (Fin (r i)) S} (hf : IsHom C D f) (hf' : IsHom C' D' f')
    (hm : ∀ i, (f i).map ρ = f' i) (i : ℕ) (x : C.H i) :
    MatCx.Hmap hD i (Hhom hf i x) = Hhom hf' i (MatCx.Hmap hC i x) := by
  obtain ⟨z, rfl⟩ := C.cls_surjective i x
  rw [Hhom_cls, MatCx.Hmap_cls, MatCx.Hmap_cls, Hhom_cls]
  congr 1
  refine Subtype.ext ?_
  change MatCx.vmap ρ _ (f i *ᵥ (z : Fin (r i) → R)) = f' i *ᵥ MatCx.vmap ρ _ (z : Fin (r i) → R)
  rw [MatCx.vmap_mulVec, hm]

end Coh

end WeilConjectures.TraceFormula.Minimal


