-- Prove2me | Definitions.hex_5e.hex_c2.Def_WeilConjectures_TraceFormula_MatrixComplexComplement
-- name    : WeilConjectures_TraceFormula_MatrixComplexComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:25:10.442911+00:00
-- url     : https://prove2.me/theorems/5ec2168e-0bd2-5502-9bf1-2fe5ba549767
-- title:
--   Cohomology of matrix complexes
-- statement:
--   For a matrix complex $C$: boundaries lie in cycles (`bd_le_cyc`); the endomorphism induced on cohomology is computed on classes (`Hendo_cls`) and is natural under base change of the ring (`Hmap_Hendo`); cohomology vanishes in degrees of rank $0$ (`subsingleton_H`).
--
--   **Formalization Note.** A complement to the published file `WeilConjectures_TraceFormula_MatrixComplex`, holding declarations of the same source module that the published file lacks.
-- source:
--   Auxiliary material of this formalization (ℓ-adic trace formula), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cohomology of matrix complexes -/

noncomputable section

namespace WeilConjectures.TraceFormula

open Matrix

universe u v

namespace MatCx

variable {R : Type u} [CommRing R] {r : ℕ → ℕ} (C : MatCx R r)

lemma bd_le_cyc : ∀ i, C.bd i ≤ C.cyc i
  | 0 => bot_le
  | i + 1 => by
    rintro _ ⟨y, rfl⟩
    change C.d (i + 1) *ᵥ (C.d i *ᵥ y) = 0
    rw [Matrix.mulVec_mulVec, C.d_d, Matrix.zero_mulVec]

variable {C}

lemma Hendo_cls {φ : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (hφ : C.IsEndo φ) {i : ℕ}
    (z : C.cyc i) : Hendo hφ i (C.cls z) = C.cls (cycEndo hφ i z) := rfl

variable {S : Type v} [CommRing S] (f : R →+* S)

variable {f} {C' : MatCx S r}

lemma Hmap_Hendo (hd : ∀ i, (C.d i).map f = C'.d i) {φ : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R}
    {φ' : ∀ i, Matrix (Fin (r i)) (Fin (r i)) S} (hφ : C.IsEndo φ) (hφ' : C'.IsEndo φ')
    (hm : ∀ i, (φ i).map f = φ' i) (i : ℕ) (x : C.H i) :
    Hmap hd i (Hendo hφ i x) = Hendo hφ' i (Hmap hd i x) := by
  obtain ⟨z, rfl⟩ := C.cls_surjective i x
  rw [Hendo_cls, Hmap_cls, Hmap_cls, Hendo_cls]
  congr 1
  refine Subtype.ext ?_
  change vmap f _ (φ i *ᵥ (z : Fin (r i) → R)) = φ' i *ᵥ vmap f _ (z : Fin (r i) → R)
  rw [vmap_mulVec, hm]

lemma subsingleton_H {i : ℕ} (h : r i = 0) : Subsingleton (C.H i) := by
  have : Subsingleton (Fin (r i) → R) := by rw [h]; infer_instance
  have : Subsingleton (C.cyc i) := inferInstance
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨x, rfl⟩ := C.cls_surjective i a
  obtain ⟨y, rfl⟩ := C.cls_surjective i b
  rw [Subsingleton.elim x y]

section Field

variable {K : Type u} [Field K] {C : MatCx K r} {φ : ∀ i, Matrix (Fin (r i)) (Fin (r i)) K}

lemma trace_eq_of_conj {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (e : A ≃ₗ[K] B) {f : A →ₗ[K] A} {g : B →ₗ[K] B} (h : e.toLinearMap ∘ₗ f = g ∘ₗ e.toLinearMap) :
    LinearMap.trace K A f = LinearMap.trace K B g := by
  have hg : e.conj f = g := by
    ext x
    have hx := LinearMap.congr_fun h (e.symm x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hx
    rw [LinearEquiv.conj_apply]
    exact hx
  rw [← hg, LinearMap.trace_conj']

lemma trace_eq_restrict_add_mapQ {B : Type*} [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    (W : Submodule K B) (g : B →ₗ[K] B) (hg : W ≤ W.comap g) :
    LinearMap.trace K B g =
      LinearMap.trace K W (g.restrict hg) + LinearMap.trace K (B ⧸ W) (W.mapQ W g hg) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property W.mkQ LinearMap.id W.mkQ_surjective
  have hs' : ∀ y, W.mkQ (s y) = y := fun y ↦ LinearMap.congr_fun hs y
  have hmem : ∀ x, (LinearMap.id - s ∘ₗ W.mkQ : B →ₗ[K] B) x ∈ W := fun x ↦ by
    rw [← Submodule.Quotient.mk_eq_zero, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, Submodule.Quotient.mk_sub, ← Submodule.mkQ_apply W (s _), hs',
      Submodule.mkQ_apply, sub_self]
  let rr : B →ₗ[K] W := (LinearMap.id - s ∘ₗ W.mkQ).codRestrict W hmem
  have hri : rr ∘ₗ W.subtype = LinearMap.id := by
    ext w
    change (w : B) - s (W.mkQ w) = w
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr w.2, map_zero, sub_zero]
  have hid : W.subtype ∘ₗ rr + s ∘ₗ W.mkQ = LinearMap.id := by
    ext x
    change ((x - s (W.mkQ x)) + s (W.mkQ x)) = x
    rw [sub_add_cancel]
  have hi : g ∘ₗ W.subtype = W.subtype ∘ₗ g.restrict hg := rfl
  have hp : W.mkQ ∘ₗ g = W.mapQ W g hg ∘ₗ W.mkQ := (Submodule.mapQ_mkQ W W g).symm
  have h₁ : LinearMap.trace K B (g ∘ₗ W.subtype ∘ₗ rr) = LinearMap.trace K W (g.restrict hg) := by
    rw [← LinearMap.comp_assoc, hi, LinearMap.comp_assoc,
      ← LinearMap.trace_comp_comm' W.subtype (g.restrict hg ∘ₗ rr), LinearMap.comp_assoc, hri,
      LinearMap.comp_id]
  have h₂ : LinearMap.trace K B (g ∘ₗ s ∘ₗ W.mkQ) =
      LinearMap.trace K (B ⧸ W) (W.mapQ W g hg) := by
    rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm' W.mkQ (g ∘ₗ s), ← LinearMap.comp_assoc,
      hp, LinearMap.comp_assoc, hs, LinearMap.comp_id]
  conv_lhs => rw [← LinearMap.comp_id g, ← hid, LinearMap.comp_add]
  rw [map_add, h₁, h₂]

theorem trace_deg (hφ : C.IsEndo φ) (i : ℕ) :
    Matrix.trace (φ i) = LinearMap.trace K (C.H i) (Hendo hφ i) + (bdTr hφ i + rangeTr hφ i) := by
  have h₀ : Matrix.trace (φ i) = LinearMap.trace K _ (φ i).mulVecLin := by
    rw [← Matrix.toLin'_apply', Matrix.trace_toLin'_eq]
  have h₁ := trace_eq_restrict_add_mapQ (C.cyc i) (φ i).mulVecLin (cyc_le_comap hφ i)
  have h₂ := trace_eq_restrict_add_mapQ (C.bdIn i) (cycEndo hφ i) (bdIn_le_comap hφ i)
  have h₃ : LinearMap.trace K (C.bdIn i) ((cycEndo hφ i).restrict (bdIn_le_comap hφ i)) =
      bdTr hφ i := by
    cases i with
    | zero =>
      have : Subsingleton (C.bdIn 0) := by
        refine ⟨fun a b ↦ Subtype.ext (Subtype.ext ?_)⟩
        have ha := a.2
        have hb := b.2
        change ((a : C.cyc 0) : Fin (r 0) → K) ∈ (⊥ : Submodule K _) at ha
        change ((b : C.cyc 0) : Fin (r 0) → K) ∈ (⊥ : Submodule K _) at hb
        rw [Submodule.mem_bot] at ha hb
        rw [ha, hb]
      rw [show (cycEndo hφ 0).restrict (bdIn_le_comap hφ 0) = 0 from
        LinearMap.ext fun _ ↦ Subsingleton.elim _ _, map_zero]
      rfl
    | succ i =>
      let e : C.bdIn (i + 1) ≃ₗ[K] LinearMap.range (C.dl i) :=
        Submodule.comapSubtypeEquivOfLe (p := LinearMap.range (C.dl i)) (q := C.cyc (i + 1))
          (C.bd_le_cyc (i + 1))
      show _ = rangeTr hφ i
      unfold rangeTr
      exact trace_eq_of_conj (A := C.bdIn (i + 1)) (B := LinearMap.range (C.dl i)) e
        (LinearMap.ext fun _ ↦ rfl)
  have h₄ : LinearMap.trace K ((Fin (r i) → K) ⧸ C.cyc i)
      ((C.cyc i).mapQ (C.cyc i) (φ i).mulVecLin (cyc_le_comap hφ i)) = rangeTr hφ i := by
    refine trace_eq_of_conj (C.dl i).quotKerEquivRange ?_
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x ↦ Subtype.ext ?_)
    exact (hφ.mulVec i x).symm
  rw [h₀, h₁, show (φ i).mulVecLin.restrict (cyc_le_comap hφ i) = cycEndo hφ i from rfl, h₂, h₃,
    show (C.cyc i).mapQ (C.cyc i) (φ i).mulVecLin (cyc_le_comap hφ i) =
      (C.cyc i).mapQ (C.cyc i) (φ i).mulVecLin (cyc_le_comap hφ i) from rfl, h₄, Hendo]
  ring

lemma telescope (hφ : C.IsEndo φ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (-1 : K) ^ i * (bdTr hφ i + rangeTr hφ i) =
      (-1) ^ n * rangeTr hφ n := by
  induction n with
  | zero => simp [bdTr]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    change _ + _ * (rangeTr hφ n + _) = _
    ring

end Field

end MatCx

end WeilConjectures.TraceFormula


