-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.exists_compactified_nbhd
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:16:23.986053+00:00
-- url     : https://prove2.me/submissions/44dcc5f8-1e04-4edf-a4f1-f9dd0a23d2e1

import Mathlib
import Definitions.hex_ca.hex_8f.Def_WeilConjectures_Etale_CurveCdReduced
import Definitions.hex_a3.hex_ad.Def_WeilConjectures_CurveTrace_LccCurveCompactificationHeavy
import Theorems.hex_2c.hex_e1.Thm_WeilConjectures_PoincareDuality_isFinite_of_extension
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Theorems.hex_f9.hex_0b.Thm_AlgebraicGeometry_exists_comp_eq_of_isOpenImmersion_of_isProper_of_isDiscreteValuationRing_stalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.exists_compactified_nbhd`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section FundCurve

variable {K : Type} [Field K] [IsAlgClosed K] {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K))
  (i : Zc ⟶ Xb) [IsClosedImmersion i] [IsProper g]

theorem exists_isClopen_isConnected_mem {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.NoetherianSpace α] (x : α) :
    ∃ Z : Set α, IsClopen Z ∧ x ∈ Z ∧ IsConnected Z := by
  let S : Set (TopologicalSpace.Closeds α) := {Z | IsClopen (Z : Set α) ∧ x ∈ (Z : Set α)}
  have hS : S.Nonempty := ⟨⊤, isClopen_univ, trivial⟩
  obtain ⟨Z, ⟨hZc, hxZ⟩, hmin⟩ := (wellFounded_lt (α := TopologicalSpace.Closeds α)).has_min S hS

  have key : ∀ A B : Set α, IsOpen A → IsOpen B → (Z : Set α) ⊆ A ∪ B →
      ((Z : Set α) ∩ (A ∩ B)) = ∅ → x ∈ B → (Z : Set α) ⊆ B := by
    intro A B hA hB hAB hdisj hxB
    have hZB : (Z : Set α) ∩ B = (Z : Set α) \ A := by
      ext y
      constructor
      · rintro ⟨hyZ, hyB⟩
        exact ⟨hyZ, fun hyA ↦ (Set.eq_empty_iff_forall_notMem.1 hdisj) y ⟨hyZ, hyA, hyB⟩⟩
      · rintro ⟨hyZ, hyA⟩
        exact ⟨hyZ, (hAB hyZ).resolve_left hyA⟩
    have hcl : IsClopen ((Z : Set α) ∩ B) := by
      refine ⟨?_, hZc.isOpen.inter hB⟩
      rw [hZB]
      exact hZc.isClosed.sdiff hA
    let Z' : TopologicalSpace.Closeds α := ⟨(Z : Set α) ∩ B, hcl.isClosed⟩
    have heq : Z' = Z := by
      by_contra h
      exact hmin Z' ⟨hcl, hxZ, hxB⟩ (lt_of_le_of_ne (fun y hy ↦ hy.1) h)
    intro y hy
    have : y ∈ (Z' : Set α) := by rw [heq]; exact hy
    exact this.2
  refine ⟨Z, hZc, hxZ, ⟨x, hxZ⟩, ?_⟩
  rw [isPreconnected_iff_subset_of_disjoint]
  intro A B hA hB hAB hdisj
  by_cases hxA : x ∈ A
  · left
    refine key B A hB hA (fun y hy ↦ (hAB hy).symm) ?_ hxA
    rw [Set.inter_comm B A]
    exact hdisj
  · exact Or.inr (key A B hA hB hAB hdisj ((hAB hxZ).resolve_left hxA))

theorem isDVR_stalk_of_not_mem_range {k : Type} [Field k] {C U : Scheme.{0}}
    (d : C ⟶ Spec (.of k)) [IsIntegral C] [SmoothOfRelativeDimension 1 d] (u : U ⟶ C)
    [IsOpenImmersion u] [IsIntegral U] (x : C) (hx : x ∉ Set.range u.base) :
    IsDiscreteValuationRing (C.presheaf.stalk x) := by
  apply WeilConjectures.Curve.isDVR_stalk d x
  rcases TraceFormula.Finiteness.isClosed_or_eq_genericPoint d x with hcl | rfl
  · exact hcl
  · exact (hx ⟨genericPoint U, genericPoint_eq_of_isOpenImmersion u⟩).elim

include g in

/-- Compactified neighbourhoods on a curve -/
theorem _root_.solution [SmoothOfRelativeDimension 1 (jCompl i ≫ g)] {V : Scheme.{0}}
    (j : V ⟶ (openCompl i).toScheme) [AlgebraicGeometry.Etale j] (v : V) :
    ∃ (V₁ : Scheme.{0}) (h₁ : V₁ ⟶ V) (_ : IsOpenImmersion h₁) (C : Scheme.{0})
      (d : C ⟶ Spec (.of K)) (_ : IsIntegral C) (_ : IsProper d) (_ : SmoothOfRelativeDimension 1 d)
      (D : Scheme.{0}) (iD : D ⟶ C) (_ : IsClosedImmersion iD) (_ : IsFinite (iD ≫ d))
      (e : V₁ ⟶ (openCompl iD).toScheme) (_ : IsIso e) (f : C ⟶ Xb) (_ : IsFinite f),
      IsAffine V₁ ∧ v ∈ Set.range h₁ ∧ e ≫ jCompl iD ≫ f = h₁ ≫ j ≫ jCompl i := by
  haveI : SmoothOfRelativeDimension 0 j := by rwa [← Etale.iff_smoothOfRelativeDimension_zero]
  haveI : SmoothOfRelativeDimension 1 (j ≫ jCompl i ≫ g) := by
    have h' : SmoothOfRelativeDimension (0 + 1) (j ≫ jCompl i ≫ g) := inferInstance
    simpa only [Nat.zero_add] using h'
  haveI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (j ≫ jCompl i ≫ g)

  have hstK : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (.of K)) [Smooth t] (x : T),
      IsDomain (T.presheaf.stalk x) := by
    intro T t _ x
    let e : Γ(Spec (.of K), ⊤) ≃+* K := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
    haveI : IsDomain Γ(Spec (.of K), ⊤) := MulEquiv.isDomain K e.toMulEquiv
    haveI : IsIntegrallyClosed Γ(Spec (.of K), ⊤) := IsIntegrallyClosed.of_equiv e.symm
    exact (AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk t x).1

  obtain ⟨R, ι, hι, ⟨a, rfl⟩, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (U := ⊤) (x := v) trivial
  haveI := hι
  haveI : SmoothOfRelativeDimension 0 ι := inferInstance
  haveI : SmoothOfRelativeDimension 1 (ι ≫ j ≫ jCompl i ≫ g) := by
    have h' : SmoothOfRelativeDimension (0 + 1) (ι ≫ j ≫ jCompl i ≫ g) := inferInstance
    simpa only [Nat.zero_add] using h'
  haveI : IsLocallyNoetherian (Spec R) := LocallyOfFiniteType.isLocallyNoetherian (ι ≫ j ≫ jCompl i ≫ g)
  haveI : IsNoetherian (Spec R) := {}
  obtain ⟨Z, hZc, haZ, hZ⟩ := exists_isClopen_isConnected_mem a
  let Wo : (Spec R).Opens := ⟨Z, hZc.isOpen⟩
  haveI : Smooth (ι ≫ j ≫ jCompl i ≫ g) := SmoothOfRelativeDimension.smooth 1 _
  haveI hWint : IsIntegral Wo.toScheme :=
    Etale.CurveCd.isIntegral_of_isConnected (hstK (ι ≫ j ≫ jCompl i ≫ g)) Wo hZ

  obtain ⟨S, κ, hκ, ⟨b, hb⟩, hκW⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (U := Wo) (x := a) haZ
  haveI := hκ
  let κ' : Spec S ⟶ Wo.toScheme := IsOpenImmersion.lift Wo.ι κ (by
    rw [Scheme.Opens.range_ι]; exact hκW)
  have hκ' : κ' ≫ Wo.ι = κ := IsOpenImmersion.lift_fac _ _ _
  haveI : IsOpenImmersion (κ' ≫ Wo.ι) := by rw [hκ']; infer_instance
  haveI : IsOpenImmersion κ' := IsOpenImmersion.of_comp κ' Wo.ι
  haveI : Nonempty (Spec S) := ⟨b⟩
  haveI : IsIntegral (Spec S) := isIntegral_of_isOpenImmersion κ'
  let h₁ : Spec S ⟶ V := κ ≫ ι
  let c₁ : Spec S ⟶ Spec (.of K) := h₁ ≫ j ≫ jCompl i ≫ g
  haveI : SmoothOfRelativeDimension 1 c₁ := by
    have h' : SmoothOfRelativeDimension (0 + 1) (κ ≫ ι ≫ j ≫ jCompl i ≫ g) := inferInstance
    simpa only [Nat.zero_add, c₁, h₁, Category.assoc] using h'

  obtain ⟨C, d, u, hC, hd, hs, hu, hud, D, iD, hiD, hrange, hDf⟩ :=
    CurveTrace.CurveExtension.exists_finite_boundary_compactification c₁
  haveI := hC; haveI := hd; haveI := hs; haveI := hu; haveI := hiD; haveI := hDf

  have hsub : Set.range u.base ⊆ Set.range (jCompl iD).base := by
    rw [Scheme.Opens.range_ι]
    intro x hx
    change x ∉ Set.range iD.base
    rw [hrange]
    exact fun h ↦ h hx
  let e : Spec S ⟶ (openCompl iD).toScheme := IsOpenImmersion.lift (jCompl iD) u hsub
  have he : e ≫ jCompl iD = u := IsOpenImmersion.lift_fac _ _ _
  haveI : IsOpenImmersion (e ≫ jCompl iD) := by rw [he]; infer_instance
  haveI : IsOpenImmersion e := IsOpenImmersion.of_comp e (jCompl iD)
  haveI : IsIso e := by
    rw [isIso_iff_isOpenImmersion_and_epi_base]
    refine ⟨inferInstance, (TopCat.epi_iff_surjective _).mpr fun y ↦ ?_⟩
    have hy : (jCompl iD).base y ∈ Set.range u.base := by
      have : (jCompl iD).base y ∉ Set.range iD.base := y.2
      rw [hrange] at this
      simpa using this
    obtain ⟨x, hx⟩ := hy
    refine ⟨x, (jCompl iD).isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, he, hx]

  obtain ⟨f, hfg, huf⟩ :=
    AlgebraicGeometry.exists_comp_eq_of_isOpenImmersion_of_isProper_of_isDiscreteValuationRing_stalk
      d u (isDVR_stalk_of_not_mem_range d u) g (h₁ ≫ j ≫ jCompl i) (by simpa only [Category.assoc, c₁] using hud.symm)
  haveI : IsProper (f ≫ g) := hfg ▸ hd
  haveI : IsProper f := IsProper.of_comp f g
  haveI : QuasiCompact d := inferInstance
  haveI : SmoothOfRelativeDimension 0 (u ≫ f) := by
    rw [huf]
    have h' : SmoothOfRelativeDimension (0 + (0 + (0 + 0))) (κ ≫ ι ≫ j ≫ jCompl i) := inferInstance
    simpa only [Nat.zero_add, h₁, Category.assoc] using h'
  have hf : IsFinite f := isFinite_of_extension d f u c₁ b
  refine ⟨Spec S, h₁, inferInstance, C, d, hC, hd, hs, D, iD, hiD, hDf, e, inferInstance, f, hf,
    inferInstance, ⟨b, ?_⟩, ?_⟩
  · simp only [h₁, Scheme.Hom.comp_apply, hb]
  · rw [reassoc_of% he, huf]

section Functoriality

set_option backward.isDefEq.respectTransparency false

variable {U V V₁ W : Scheme.{0}}
  (j : V ⟶ U)
  [AlgebraicGeometry.Etale j]
  (h₁ : V₁ ⟶ V)
  [AlgebraicGeometry.Etale h₁]
  (h₂ : W ⟶ V₁)
  [AlgebraicGeometry.Etale h₂]

end Functoriality

end FundCurve

end WeilConjectures.PoincareDuality
end

end
