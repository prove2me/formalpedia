-- Prove2me | Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes
-- name    : WeilConjectures_TraceFormula_ModuleComplexes
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T17:41:30.235327+00:00
-- url     : https://prove2.me/theorems/6b424abd-1c54-4d53-8730-d3931d5ef4a1
-- title:
--   Complexes of modules indexed by N, chain maps, homotopies and quasi-isomorphisms, with semilinear maps
-- statement:
--   - `Cx R`: a cochain complex of $R$-modules $X_i$, $i\in\mathbb N$, with $d^{i+1}d^i=0$; cocycles `cyc`, coboundaries `bd` (zero in degree $0$), cohomology $H^i$ and classes `cls`.
--   - `IsChain`: a family of semilinear maps (over a ring map $\sigma:R\to S$) commuting with the differentials; chain maps compose and induce maps on cocycles (`cycMap`) and on cohomology (`Hmap`), functorially.
--   - `hc s`: the correction $s^0d^0$, $d^is^i+s^{i+1}d^{i+1}$ of a family $s$ of degree $-1$; `Htp f g`: $g=f+hc(s)$ for some $s$; homotopy is an equivalence relation compatible with composition, and homotopic chain maps induce the same map on cohomology.
--   - `IsQIso`: elementwise quasi-isomorphism conditions; a quasi-isomorphism induces bijections on cohomology (`IsQIso.Hequiv`), and acyclicity is transported.
--
--   These are the module-level counterparts of `MatrixComplex` used to compare models of cohomology.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Complexes of modules indexed by N, chain maps, homotopies and quasi-isomorphisms, with semilinear maps -/

noncomputable section

namespace WeilConjectures.TraceFormula.Model

universe u u' u'' v v' v''

/-- A cochain complex of `R`-modules indexed by `ℕ`. -/
structure Cx (R : Type u) [CommRing R] where

  X : ℕ → Type v
  [acg : ∀ i, AddCommGroup (X i)]
  [mod : ∀ i, Module R (X i)]

  d : ∀ i, X i →ₗ[R] X (i + 1)
  d_d : ∀ i, d (i + 1) ∘ₗ d i = 0

attribute [instance] Cx.acg Cx.mod

namespace Cx

section Basic

variable {R : Type u} [CommRing R] (C : Cx.{u, v} R)

lemma d_d_apply (i : ℕ) (x : C.X i) : C.d (i + 1) (C.d i x) = 0 :=
  LinearMap.congr_fun (C.d_d i) x

/-- The cocycles of degree `i`. -/
def cyc (i : ℕ) : Submodule R (C.X i) := LinearMap.ker (C.d i)

/-- The coboundaries of degree `i` (zero in degree `0`). -/
def bd : ∀ i, Submodule R (C.X i)
  | 0 => ⊥
  | i + 1 => LinearMap.range (C.d i)

lemma mem_cyc {i : ℕ} {x : C.X i} : x ∈ C.cyc i ↔ C.d i x = 0 := Iff.rfl

lemma bd_zero : C.bd 0 = ⊥ := rfl

/-- The coboundaries of degree `i`, as a submodule of the cocycles. -/
def bdIn (i : ℕ) : Submodule R (C.cyc i) := (C.bd i).comap (C.cyc i).subtype

/-- The cohomology of degree `i`. -/
abbrev H (i : ℕ) : Type v := C.cyc i ⧸ C.bdIn i

/-- The class of a cocycle in cohomology. -/
abbrev cls {i : ℕ} (z : C.cyc i) : C.H i := Submodule.Quotient.mk z

lemma cls_surjective (i : ℕ) : Function.Surjective (C.cls (i := i)) :=
  Submodule.Quotient.mk_surjective _

lemma cls_eq_zero_iff {i : ℕ} (z : C.cyc i) : C.cls z = 0 ↔ (z : C.X i) ∈ C.bd i :=
  Submodule.Quotient.mk_eq_zero _

lemma cls_eq_cls_iff {i : ℕ} (z w : C.cyc i) :
    C.cls z = C.cls w ↔ ((z : C.X i) - w) ∈ C.bd i := by
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, cls_eq_zero_iff]
  rfl

end Basic

section Chain

variable {R : Type u} [CommRing R] {S : Type u'} [CommRing S] {T : Type u''} [CommRing T]
  {σ : R →+* S} {τ : S →+* T} {κ : R →+* T} [RingHomCompTriple σ τ κ]
  {C : Cx.{u, v} R} {D : Cx.{u', v'} S} {E : Cx.{u'', v''} T}

/-- A family of semilinear maps commuting with the differentials. -/
def IsChain (C : Cx.{u, v} R) (D : Cx.{u', v'} S) (f : ∀ i, C.X i →ₛₗ[σ] D.X i) : Prop :=
  ∀ i (x : C.X i), f (i + 1) (C.d i x) = D.d i (f i x)

variable {f g : ∀ i, C.X i →ₛₗ[σ] D.X i}

lemma IsChain.comp {k : ∀ i, D.X i →ₛₗ[τ] E.X i} (hf : IsChain C D f) (hk : IsChain D E k) :
    IsChain C E fun i ↦ (k i).comp (f i) := fun i x ↦ by
  simp only [LinearMap.comp_apply, hf i x, hk i (f i x)]

lemma mem_cyc_of_chain (hf : IsChain C D f) {i : ℕ} {x : C.X i} (hx : x ∈ C.cyc i) :
    f i x ∈ D.cyc i := by
  change D.d i (f i x) = 0
  rw [← hf i x, (C.mem_cyc).mp hx, map_zero]

lemma mem_bd_of_chain (hf : IsChain C D f) :
    ∀ {i : ℕ} {x : C.X i}, x ∈ C.bd i → f i x ∈ D.bd i
  | 0, x, hx => by
    rw [C.bd_zero, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact zero_mem _
  | i + 1, _, ⟨y, rfl⟩ => ⟨f i y, (hf i y).symm⟩

/-- The map on cocycles induced by a chain map. -/
def cycMap (hf : IsChain C D f) (i : ℕ) : C.cyc i →ₛₗ[σ] D.cyc i :=
  ((f i).domRestrict (C.cyc i)).codRestrict (D.cyc i) fun z ↦ mem_cyc_of_chain hf z.2

lemma cycMap_coe (hf : IsChain C D f) {i : ℕ} (z : C.cyc i) :
    (cycMap hf i z : D.X i) = f i z := rfl

/-- The map on cohomology induced by a chain map. -/
def Hmap (hf : IsChain C D f) (i : ℕ) : C.H i →ₛₗ[σ] D.H i :=
  (C.bdIn i).mapQ (D.bdIn i) (cycMap hf i) fun _ hz ↦ mem_bd_of_chain hf hz

lemma Hmap_cls (hf : IsChain C D f) {i : ℕ} (z : C.cyc i) :
    Hmap hf i (C.cls z) = D.cls (cycMap hf i z) := rfl

lemma Hmap_comp_apply {k : ∀ i, D.X i →ₛₗ[τ] E.X i} (hf : IsChain C D f) (hk : IsChain D E k)
    (i : ℕ) (x : C.H i) : Hmap (hf.comp hk) i x = Hmap hk i (Hmap hf i x) := by
  obtain ⟨z, rfl⟩ := C.cls_surjective i x
  rfl

lemma Hmap_congr (hf : IsChain C D f) (hg : IsChain C D g) (h : ∀ i x, f i x = g i x) (i : ℕ)
    (x : C.H i) : Hmap hf i x = Hmap hg i x := by
  obtain ⟨z, rfl⟩ := C.cls_surjective i x
  rw [Hmap_cls, Hmap_cls]
  congr 1
  exact Subtype.ext (h i z)

/-- The correction `s ∘ d + d ∘ s` attached to a family `s` of degree `-1`. -/
def hc (C : Cx.{u, v} R) (D : Cx.{u', v'} S) (s : ∀ i, C.X (i + 1) →ₛₗ[σ] D.X i) :
    ∀ i, C.X i →ₛₗ[σ] D.X i
  | 0 => (s 0).comp (C.d 0)
  | i + 1 => (D.d i).comp (s i) + (s (i + 1)).comp (C.d (i + 1))

lemma hc_zero_apply (s : ∀ i, C.X (i + 1) →ₛₗ[σ] D.X i) (x : C.X 0) :
    hc C D s 0 x = s 0 (C.d 0 x) := rfl

lemma hc_succ_apply (s : ∀ i, C.X (i + 1) →ₛₗ[σ] D.X i) (i : ℕ) (x : C.X (i + 1)) :
    hc C D s (i + 1) x = D.d i (s i x) + s (i + 1) (C.d (i + 1) x) := rfl

/-- Two families are homotopic: `g = f + hc s` for some `s`. -/
def Htp (C : Cx.{u, v} R) (D : Cx.{u', v'} S) (f g : ∀ i, C.X i →ₛₗ[σ] D.X i) : Prop :=
  ∃ s : ∀ i, C.X (i + 1) →ₛₗ[σ] D.X i, ∀ i x, g i x = f i x + hc C D s i x

lemma Htp.comp_left {k : ∀ i, D.X i →ₛₗ[τ] E.X i} (hk : IsChain D E k) (h : Htp C D f g) :
    Htp C E (fun i ↦ (k i).comp (f i)) fun i ↦ (k i).comp (g i) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨fun i ↦ (k i).comp (s i), fun i x ↦ ?_⟩
  simp only [LinearMap.comp_apply, hs i x, map_add]
  congr 1
  cases i with
  | zero => rfl
  | succ i => simp only [hc_succ_apply, map_add, LinearMap.comp_apply, hk i]

lemma Htp.comp_right {B : Cx.{u'', v''} T} {τ' : T →+* R} {κ' : T →+* S}
    [RingHomCompTriple τ' σ κ'] {k : ∀ i, B.X i →ₛₗ[τ'] C.X i} (hk : IsChain B C k)
    (h : Htp C D f g) : Htp B D (fun i ↦ (f i).comp (k i)) fun i ↦ (g i).comp (k i) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨fun i ↦ (s i).comp (k (i + 1)), fun i x ↦ ?_⟩
  simp only [LinearMap.comp_apply, hs i (k i x)]
  congr 1
  cases i with
  | zero => simp only [hc_zero_apply, LinearMap.comp_apply, hk 0 x]
  | succ i => simp only [hc_succ_apply, LinearMap.comp_apply, hk (i + 1) x]

lemma Htp.of_eq (h : ∀ i x, f i x = g i x) : Htp C D f g :=
  ⟨fun _ ↦ 0, fun i x ↦ by cases i <;> simp [hc_zero_apply, hc_succ_apply, h]⟩

lemma Htp.symm (h : Htp C D f g) : Htp C D g f := by
  obtain ⟨s, hs⟩ := h
  refine ⟨fun i ↦ - s i, fun i x ↦ ?_⟩
  rw [hs i x]
  cases i with
  | zero => simp [hc_zero_apply]
  | succ i => simp only [hc_succ_apply, LinearMap.neg_apply, map_neg]; abel

lemma Htp.trans {k : ∀ i, C.X i →ₛₗ[σ] D.X i} (h : Htp C D f g) (h' : Htp C D g k) :
    Htp C D f k := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht⟩ := h'
  refine ⟨fun i ↦ s i + t i, fun i x ↦ ?_⟩
  rw [ht i x, hs i x]
  cases i with
  | zero => simp only [hc_zero_apply, LinearMap.add_apply]; abel
  | succ i => simp only [hc_succ_apply, LinearMap.add_apply, map_add]; abel

lemma Htp.congr {f' g' : ∀ i, C.X i →ₛₗ[σ] D.X i} (h : Htp C D f g) (hf : ∀ i x, f i x = f' i x)
    (hg : ∀ i x, g i x = g' i x) : Htp C D f' g' :=
  ((Htp.of_eq hf).symm.trans h).trans (Htp.of_eq hg)

lemma IsChain.congr (hf : IsChain C D f) (h : ∀ i x, f i x = g i x) : IsChain C D g :=
  fun i x ↦ by rw [← h, ← h, hf i x]

end Chain

section QIso

variable {R : Type u} [CommRing R] {C : Cx.{u, v} R} {D : Cx.{u, v'} R} {E : Cx.{u, v''} R}

/-- Elementwise conditions for a chain map to be a quasi-isomorphism. -/
structure IsQIso (C : Cx.{u, v} R) (D : Cx.{u, v'} R) (f : ∀ i, C.X i →ₗ[R] D.X i) : Prop where
  inj0 : ∀ x : C.X 0, C.d 0 x = 0 → f 0 x = 0 → x = 0
  surj0 : ∀ y : D.X 0, D.d 0 y = 0 → ∃ x : C.X 0, C.d 0 x = 0 ∧ f 0 x = y
  inj : ∀ (i : ℕ) (x : C.X (i + 1)), C.d (i + 1) x = 0 → f (i + 1) x ∈ LinearMap.range (D.d i) →
    x ∈ LinearMap.range (C.d i)
  surj : ∀ (i : ℕ) (y : D.X (i + 1)), D.d (i + 1) y = 0 →
    ∃ x : C.X (i + 1), C.d (i + 1) x = 0 ∧ f (i + 1) x - y ∈ LinearMap.range (D.d i)

variable {f : ∀ i, C.X i →ₗ[R] D.X i}

lemma IsQIso.bijective_Hmap (hf : IsChain C D f) (hq : IsQIso C D f) (i : ℕ) :
    Function.Bijective (Hmap hf i) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z, rfl⟩ := C.cls_surjective i x
    rw [Hmap_cls, D.cls_eq_zero_iff, cycMap_coe] at hx
    rw [C.cls_eq_zero_iff]
    cases i with
    | zero =>
      rw [D.bd_zero, Submodule.mem_bot] at hx
      rw [C.bd_zero, Submodule.mem_bot]
      exact hq.inj0 _ z.2 hx
    | succ i => exact hq.inj i _ z.2 hx
  · intro y
    obtain ⟨w, rfl⟩ := D.cls_surjective i y
    cases i with
    | zero =>
      obtain ⟨x, hx, hxw⟩ := hq.surj0 _ w.2
      refine ⟨C.cls ⟨x, hx⟩, ?_⟩
      rw [Hmap_cls]
      congr 1
      exact Subtype.ext hxw
    | succ i =>
      obtain ⟨x, hx, hxw⟩ := hq.surj i _ w.2
      refine ⟨C.cls ⟨x, hx⟩, ?_⟩
      rw [Hmap_cls, D.cls_eq_cls_iff]
      exact hxw

/-- The isomorphism on cohomology induced by a quasi-isomorphism. -/
def IsQIso.Hequiv (hf : IsChain C D f) (hq : IsQIso C D f) (i : ℕ) : C.H i ≃ₗ[R] D.H i :=
  LinearEquiv.ofBijective (Hmap hf i) (hq.bijective_Hmap hf i)

variable {L : Cx.{u, v''} R} {w : ∀ i, D.X i →ₗ[R] L.X i}

lemma IsQIso.acyc_zero (hw : IsChain D L w) (hq : IsQIso D L w) (a : D.X 1) (b : L.X 0)
    (ha : D.d 1 a = 0) (hab : w 1 a = L.d 0 b) : ∃ a' : D.X 0, D.d 0 a' = a ∧ w 0 a' = b := by
  obtain ⟨a'', rfl⟩ := hq.inj 0 a ha ⟨b, hab.symm⟩
  have hz : L.d 0 (b - w 0 a'') = 0 := by rw [map_sub, ← hw 0 a'', hab, sub_self]
  obtain ⟨z, hz0, hzw⟩ := hq.surj0 _ hz
  refine ⟨a'' + z, ?_, ?_⟩
  · rw [map_add, hz0, add_zero]
  · rw [map_add, hzw, add_sub_cancel]

lemma IsQIso.acyc_succ (hw : IsChain D L w) (hq : IsQIso D L w) (i : ℕ) (a : D.X (i + 2))
    (b : L.X (i + 1)) (ha : D.d (i + 2) a = 0) (hab : w (i + 2) a = L.d (i + 1) b) :
    ∃ (a' : D.X (i + 1)) (b' : L.X i), D.d (i + 1) a' = a ∧ w (i + 1) a' + L.d i b' = b := by
  obtain ⟨a'', rfl⟩ := hq.inj (i + 1) a ha ⟨b, hab.symm⟩
  have hz : L.d (i + 1) (b - w (i + 1) a'') = 0 := by
    rw [map_sub, ← hw (i + 1) a'', hab, sub_self]
  obtain ⟨z, hz0, c, hc⟩ := hq.surj i _ hz
  refine ⟨a'' + z, -c, ?_, ?_⟩
  · rw [map_add, hz0, add_zero]
  · rw [map_neg, hc, map_add]
    abel

end QIso

end Cx

end WeilConjectures.TraceFormula.Model


