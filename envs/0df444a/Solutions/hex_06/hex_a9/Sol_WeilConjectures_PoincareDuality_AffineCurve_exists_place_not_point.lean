-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.AffineCurve.exists_place_not_point
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:24:16.865525+00:00
-- url     : https://prove2.me/submissions/8b40838f-5dd3-4932-8e8e-eaf13ce356a1

import Mathlib
import Definitions.hex_c2.hex_05.Def_WeilConjectures_PoincareDuality_CurveDualityOpenDivisors

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.AffineCurve.exists_place_not_point`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve Opposite FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality.OpenDivisors

namespace WeilConjectures.PoincareDuality.AffineCurve

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [IsAlgClosed k] {U : Scheme.{0}} [IsIntegral U] [IsAffine U]
  (d : U ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d]

lemma ord_nonneg_of_mem {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)
    (a : v.toValuationSubring) : 0 ≤ v.ord (a : F) := by
  rcases eq_or_ne (a : F) 0 with h | h
  · rw [h, Place.ord_zero]
  · have h1 : v.adicValuation (a : F) ≤ 1 := by
      rw [v.adicValuation_coe]
      exact v.heightOneSpectrum.intValuation_le_one a
    exact (v.adicValuation_le_one_iff.mp h1).resolve_left h

omit [IsAffine U] in

lemma ord_germ_nonneg [Nonempty (⊤ : U.Opens)] (y : Points d) (g : Γ(U, ⊤)) :
    letI := ffAlg d
    0 ≤ (placeOf d y).ord (U.germToFunctionField ⊤ g) := by
  letI := ffAlg d
  have hmem : U.germToFunctionField ⊤ g ∈ (placeOf d y).toValuationSubring.toSubring := by
    rw [← placeOf_spec]
    exact ⟨_, Scheme.algebraMap_germ_eq_germToFunctionField U (U := ⊤) trivial g⟩
  exact ord_nonneg_of_mem (placeOf d y) ⟨_, hmem⟩

omit [IsAffine U] in

lemma ord_germ_pos [Nonempty (⊤ : U.Opens)] (y : Points d) (g : Γ(U, ⊤))
    (hg : U.germToFunctionField ⊤ g ≠ 0)
    (hu : ¬ IsUnit (U.presheaf.germ ⊤ (y.1 (default : Spec (CommRingCat.of k))) trivial g)) :
    letI := ffAlg d
    0 < (placeOf d y).ord (U.germToFunctionField ⊤ g) := by
  letI := ffAlg d
  set y₀ := y.1 (default : Spec (CommRingCat.of k))
  set v := placeOf d y
  set s := U.presheaf.germ ⊤ y₀ trivial g
  have hs : algebraMap (U.presheaf.stalk y₀) U.functionField s = U.germToFunctionField ⊤ g :=
    Scheme.algebraMap_germ_eq_germToFunctionField U (U := ⊤) trivial g
  have hrange := placeOf_spec d y
  have hmem : U.germToFunctionField ⊤ g ∈ v.toValuationSubring.toSubring := by
    rw [← hrange]; exact ⟨s, hs⟩
  let a : v.toValuationSubring := ⟨_, hmem⟩
  refine lt_of_le_of_ne (ord_nonneg_of_mem v a) fun h0 ↦ hu ?_
  have hval : v.adicValuation (a : U.functionField) = 1 := by
    rw [v.adicValuation_eq_exp_neg_ord hg, ← h0]; rfl
  obtain ⟨b, hb⟩ := ((v.adicValuation_coe_eq_one_iff a).mp hval).exists_right_inv
  have hbmem : (b : U.functionField) ∈ (algebraMap (U.presheaf.stalk y₀) U.functionField).range := by
    rw [hrange]; exact b.2
  obtain ⟨t, ht⟩ := hbmem
  have hinj : Function.Injective (algebraMap (U.presheaf.stalk y₀) U.functionField) :=
    IsFractionRing.injective _ _
  have hst : s * t = 1 := hinj (by
    rw [map_mul, map_one, hs, ht]
    exact congrArg Subtype.val hb)
  exact ⟨⟨s, t, hst, by rw [mul_comm]; exact hst⟩, rfl⟩

/-- An affine curve misses a place -/
theorem _root_.solution :
    letI := ffAlg d
    ∃ v : Place k U.functionField, ∀ x : Points d, placeOf d x ≠ v := by
  letI := ffAlg d
  haveI := hasPrincipalDivisors_ff d
  haveI := WeilConjectures.isCurveOver_functionField d
  by_contra hcon
  push_neg at hcon
  have hU : IsAffineOpen (⊤ : U.Opens) := isAffineOpen_top U
  haveI : Nonempty (⊤ : U.Opens) := ⟨⟨genericPoint U, trivial⟩⟩
  obtain ⟨m, hm, hm0⟩ := exists_maximal_ne_bot d hU
  obtain ⟨g, hgm, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm0

  let p₀ : Spec Γ(U, ⊤) := ⟨m, hm.isPrime⟩
  let x₀ : U := hU.fromSpec p₀
  have hcl : IsClosed ({x₀} : Set U) := by
    have hp : IsClosed ({p₀} : Set (Spec Γ(U, ⊤))) :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr hm
    haveI : IsClosedImmersion hU.fromSpec := by
      rw [IsAffineOpen.fromSpec_top]; infer_instance
    have := hU.fromSpec.isClosedEmbedding.isClosedMap _ hp
    rwa [Set.image_singleton] at this
  have hx₀ : x₀ ∉ U.basicOpen g := by
    intro h
    have h' : p₀ ∈ hU.fromSpec ⁻¹ᵁ U.basicOpen g := h
    rw [hU.fromSpec_preimage_basicOpen] at h'
    exact h' hgm
  haveI : Smooth d := SmoothOfRelativeDimension.smooth 1 d
  let p := (pointEquivClosedPoint d).symm ⟨x₀, hcl⟩
  let t : Points d := ⟨p.val, by
    change (p.val ≫ 𝟙 U) ≫ d = 𝟙 _
    rw [Category.comp_id]
    exact p.property⟩
  have ht : t.val default = x₀ := by
    have he : toSection d t = p := rfl
    rw [← pointEquiv_toSection d t, he, Equiv.apply_symm_apply]

  set gF := U.germToFunctionField ⊤ g
  have hgF : gF ≠ 0 := fun h ↦ hg0 (Scheme.germToFunctionField_injective U ⊤
    (h.trans (map_zero _).symm))
  have hut : ¬ IsUnit (U.presheaf.germ ⊤ (t.1 (default : Spec (CommRingCat.of k))) trivial g) := by
    intro h
    apply hx₀
    rw [← ht]
    exact (Scheme.mem_basicOpen U g _ trivial).mpr h
  obtain ⟨D, hD, hdeg⟩ := HasPrincipalDivisors.exists_divisor (K := k) gF hgF
  have hnn : ∀ v, 0 ≤ D v := fun v ↦ by
    obtain ⟨y, rfl⟩ := hcon v
    rw [hD]; exact ord_germ_nonneg d y g
  have hpos : 0 < D (placeOf d t) := by rw [hD]; exact ord_germ_pos d t g hgF hut
  have hsum : Divisor.degree D = ∑ v ∈ D.support, D v := by
    rw [Divisor.degree, Finsupp.liftAddHom_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [AddMonoidHom.coe_mulRight, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one,
      mul_one]
  have : 0 < ∑ v ∈ D.support, D v :=
    Finset.sum_pos' (fun v _ ↦ hnn v)
      ⟨placeOf d t, Finsupp.mem_support_iff.mpr hpos.ne', hpos⟩
  omega

end WeilConjectures.PoincareDuality.AffineCurve
end

end
