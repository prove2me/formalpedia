-- Prove2me | Definitions.hex_c8.hex_6d.Def_WeilConjectures_TraceFormula_CorollaryLamCx
-- name    : WeilConjectures_TraceFormula_CorollaryLamCx
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:04:29.719374+00:00
-- url     : https://prove2.me/theorems/c86d04ab-b623-5aae-8b51-b71ae3f52f22
-- title:
--   Complexes of n-torsion abelian groups as concrete complexes of Z/n-modules
-- statement:
--   A cochain complex $K$ of abelian groups whose terms in degrees $\ge0$ are killed by $n$ gives a concrete complex of $\mathbb Z/n$-modules indexed by $\mathbb N$ (`abCx K n hK`), with the same differentials (`abCx_d_apply`).
-- source:
--   Auxiliary material of this formalization (ℓ-adic trace formula), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Complexes of n-torsion abelian groups as concrete complexes of Z/n-modules -/

noncomputable section

namespace WeilConjectures.TraceFormula.Lam

open CategoryTheory CategoryTheory.Limits WeilConjectures.TraceFormula.Model

universe v

section AbCx

variable (K : CochainComplex Ab.{v} ℤ) (n : ℕ) [NeZero n]
  (hK : ∀ (q : ℕ) (x : K.X (q : ℤ)), n • x = 0)

abbrev abMod (q : ℕ) : Module (ZMod n) (K.X (q : ℤ)) := AddCommGroup.zmodModule (hK q)

omit [NeZero n] in
lemma ab_d_d_apply (i j k : ℤ) (x : K.X i) : K.d j k (K.d i j x) = 0 :=
  congrArg (fun f ↦ f.hom x) (K.d_comp_d i j k)

def abCx : Cx.{0, v} (ZMod n) where
  X q := K.X (q : ℤ)
  mod q := abMod K n hK q
  d q :=
    letI := abMod K n hK q
    letI := abMod K n hK (q + 1)
    (K.d (q : ℤ) ((q + 1 : ℕ) : ℤ)).hom.toZModLinearMap n
  d_d q := by
    let := abMod K n hK q
    let := abMod K n hK (q + 1)
    let := abMod K n hK (q + 1 + 1)
    exact LinearMap.ext fun x ↦ ab_d_d_apply K _ _ _ x

omit [NeZero n] in
lemma abCx_d_apply (q : ℕ) (x : (abCx K n hK).X q) :
    (abCx K n hK).d q x = K.d (q : ℤ) ((q + 1 : ℕ) : ℤ) x := rfl

abbrev abSc (q : ℕ) : ShortComplex Ab.{v} := K.sc' ((q : ℤ) - 1) (q : ℤ) ((q + 1 : ℕ) : ℤ)

variable {K n hK}

omit [NeZero n] in

lemma mem_range_abSc_iff (hK0 : IsZero (K.X (-1))) (q : ℕ) (x : (abCx K n hK).X q) :
    (∃ y : K.X ((q : ℤ) - 1), K.d ((q : ℤ) - 1) (q : ℤ) y = x) ↔ x ∈ (abCx K n hK).bd q := by
  cases q with
  | zero =>
    have hK0' : IsZero (K.X (((0 : ℕ) : ℤ) - 1)) := hK0.of_iso (K.XIsoOfEq (by simp))
    have h0 : K.d (((0 : ℕ) : ℤ) - 1) ((0 : ℕ) : ℤ) = 0 := hK0'.eq_of_src _ _
    change _ ↔ x ∈ (⊥ : Submodule (ZMod n) ((abCx K n hK).X 0))
    rw [Submodule.mem_bot]
    constructor
    · rintro ⟨y, rfl⟩
      rw [h0]
      rfl
    · rintro rfl
      exact ⟨0, map_zero _⟩
  | succ q =>
    change _ ↔ x ∈ LinearMap.range ((abCx K n hK).d q)
    have h : ((q + 1 : ℕ) : ℤ) - 1 = (q : ℤ) := by omega
    have hd : ∀ y, K.d (((q + 1 : ℕ) : ℤ) - 1) ((q + 1 : ℕ) : ℤ) ((K.XIsoOfEq h).inv y) =
        K.d (q : ℤ) ((q + 1 : ℕ) : ℤ) y := fun y ↦
      congrArg (fun F ↦ F.hom y) (HomologicalComplex.XIsoOfEq_inv_comp_d K h ((q + 1 : ℕ) : ℤ))
    have hy : ∀ y, (K.XIsoOfEq h).inv ((K.XIsoOfEq h).hom y) = y := fun y ↦
      congrArg (fun F ↦ F.hom y) (K.XIsoOfEq h).hom_inv_id
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨(K.XIsoOfEq h).hom y, ?_⟩
      change K.d (q : ℤ) ((q + 1 : ℕ) : ℤ) ((K.XIsoOfEq h).hom y) = _
      rw [← hd, hy]
    · rintro ⟨y, rfl⟩
      exact ⟨(K.XIsoOfEq h).inv y, hd y⟩

variable (n hK)

def abQuotEquiv (hK0 : IsZero (K.X (-1))) (q : ℕ) :
    ((AddMonoidHom.ker (abSc K q).g.hom) ⧸ AddMonoidHom.range (abSc K q).abToCycles) ≃+
      (abCx K n hK).H q :=
  QuotientAddGroup.congr _ ((abCx K n hK).bdIn q).toAddSubgroup
    { toFun := fun z ↦ ⟨z.1, z.2⟩
      invFun := fun z ↦ ⟨z.1, z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl } (by
      ext ⟨x, hx⟩
      constructor
      · rintro ⟨_, ⟨y, rfl⟩, h⟩
        change x ∈ (abCx K n hK).bd q
        rw [← mem_range_abSc_iff hK0 q x]
        exact ⟨y, congrArg Subtype.val h⟩
      · intro hmem
        change x ∈ (abCx K n hK).bd q at hmem
        obtain ⟨y, hy⟩ := (mem_range_abSc_iff hK0 q x).mpr hmem
        exact ⟨_, ⟨y, rfl⟩, Subtype.ext hy⟩)

omit [NeZero n] in
lemma abQuotEquiv_mk (hK0 : IsZero (K.X (-1))) (q : ℕ) (z : AddMonoidHom.ker (abSc K q).g.hom) :
    abQuotEquiv n hK hK0 q (QuotientAddGroup.mk z) = (abCx K n hK).cls ⟨z.1, z.2⟩ := rfl

def abHomEquiv (hK0 : IsZero (K.X (-1))) (q : ℕ) : K.homology (q : ℤ) ≃+ (abCx K n hK).H q :=
  ((K.homologyIsoSc' ((q : ℤ) - 1) (q : ℤ) ((q + 1 : ℕ) : ℤ) (by simp) (by simp)) ≪≫
      (abSc K q).abHomologyIso).addCommGroupIsoToAddEquiv.trans (abQuotEquiv n hK hK0 q)

end AbCx

section Natural

variable {K K' : CochainComplex Ab.{v} ℤ} (φ : K ⟶ K') (q : ℕ)

lemma hom_comm_apply (i j : ℤ) (x : K.X i) : K'.d i j (φ.f i x) = φ.f j (K.d i j x) :=
  congrArg (fun F ↦ F.hom x) (φ.comm i j)

def kerMap : AddMonoidHom.ker (abSc K q).g.hom →+ AddMonoidHom.ker (abSc K' q).g.hom where
  toFun z := ⟨φ.f (q : ℤ) (z.1 : K.X (q : ℤ)), by
    exact (hom_comm_apply φ (q : ℤ) ((q + 1 : ℕ) : ℤ) z.1).trans
      ((congrArg (φ.f ((q + 1 : ℕ) : ℤ)) z.2).trans (map_zero _))⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

lemma range_le_kerMap :
    AddMonoidHom.range (abSc K q).abToCycles ≤
      (AddMonoidHom.range (abSc K' q).abToCycles).comap (kerMap φ q) := by
  rintro _ ⟨y, rfl⟩
  refine ⟨φ.f ((q : ℤ) - 1) (y : K.X ((q : ℤ) - 1)), Subtype.ext ?_⟩
  exact hom_comm_apply φ _ _ (y : K.X ((q : ℤ) - 1))

def abMapData : ShortComplex.LeftHomologyMapData
    ((HomologicalComplex.shortComplexFunctor' Ab.{v} (ComplexShape.up ℤ) ((q : ℤ) - 1) (q : ℤ)
      ((q + 1 : ℕ) : ℤ)).map φ) (abSc K q).abLeftHomologyData (abSc K' q).abLeftHomologyData where
  φK := AddCommGrpCat.ofHom (kerMap φ q)
  φH := AddCommGrpCat.ofHom (QuotientAddGroup.map _ _ (kerMap φ q) (range_le_kerMap φ q))
  commi := by
    ext
    rfl
  commf' := by
    ext y
    exact Subtype.ext (hom_comm_apply φ _ _ (y : K.X ((q : ℤ) - 1))).symm
  commπ := by
    ext
    rfl

variable {n n' : ℕ} [NeZero n] [NeZero n'] {hK : ∀ (q : ℕ) (x : K.X (q : ℤ)), n • x = 0}
  {hK' : ∀ (q : ℕ) (x : K'.X (q : ℤ)), n' • x = 0}

end Natural

end WeilConjectures.TraceFormula.Lam


