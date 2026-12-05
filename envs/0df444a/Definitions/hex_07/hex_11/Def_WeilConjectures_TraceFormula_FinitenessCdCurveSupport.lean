-- Prove2me | Definitions.hex_07.hex_11.Def_WeilConjectures_TraceFormula_FinitenessCdCurveSupport
-- name    : WeilConjectures_TraceFormula_FinitenessCdCurveSupport
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:09:29.25658+00:00
-- url     : https://prove2.me/theorems/0711dc4d-b6bf-5769-af81-6f4387856933
-- title:
--   Sheaves with vanishing generic stalks
-- statement:
--   - `GenericZero X R`: every geometric stalk of $R$ at the generic point of $X$ is zero; then each section vanishes on an étale neighbourhood of each geometric point over the generic point (`exists_eq_zero_of_genericZero`).
--   - Over a Dedekind domain, a nonzero element lies in finitely many primes (`finite_setOf_mem`), and finitely many nonzero primes can be avoided (`exists_avoid`).
--   - `map_eq_zero_of_range`, `etale_left`: restriction of sections and étaleness of maps in the small étale site.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_52.hex_2d.Def_WeilConjectures_Etale_GenericLeray
import Definitions.hex_16.hex_bb.Def_WeilConjectures_TraceFormula_FinitenessCdCurvePoints

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Sheaves with vanishing generic stalks -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

lemma finite_setOf_mem {B : Type} [CommRing B] [IsDedekindDomain B] {s : B} (hs : s ≠ 0) :
    {P : PrimeSpectrum B | s ∈ P.asIdeal}.Finite := by
  have hI : Ideal.span {s} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact hs
  refine ((Ideal.finite_factors hI).image
    (fun v : IsDedekindDomain.HeightOneSpectrum B ↦ (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum B))).subset
    fun P hP ↦ ?_
  have hne : P.asIdeal ≠ ⊥ := fun h ↦ hs (by simpa [h] using hP)
  refine ⟨⟨P.asIdeal, P.isPrime, hne⟩, ?_, rfl⟩
  exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hP)

lemma exists_avoid {B : Type} [CommRing B] [IsDedekindDomain B] {S : Set (PrimeSpectrum B)}
    (hS : S.Finite) (hS0 : ∀ P ∈ S, P.asIdeal ≠ ⊥) (q : PrimeSpectrum B) (hq : q ∉ S) :
    ∃ t : B, t ∉ q.asIdeal ∧ ∀ P ∈ S, t ∈ P.asIdeal := by
  classical
  have hex : ∀ P ∈ S, ∃ t ∈ P.asIdeal, t ∉ q.asIdeal := by
    intro P hP
    by_contra hcon
    push Not at hcon
    have hmax : P.asIdeal.IsMaximal := Ideal.IsPrime.isMaximal P.isPrime (hS0 P hP)
    have heq : P.asIdeal = q.asIdeal := hmax.eq_of_le q.isPrime.ne_top hcon
    exact hq (PrimeSpectrum.ext heq ▸ hP)
  choose! τ hτP hτq using hex
  refine ⟨∏ P ∈ hS.toFinset, τ P, ?_, fun P hP ↦ ?_⟩
  · intro hmem
    obtain ⟨P, hP, hPq⟩ := (Ideal.IsPrime.prod_mem_iff (hp := q.isPrime)).mp hmem
    exact hτq P (hS.mem_toFinset.mp hP) hPq
  · rw [← Finset.prod_erase_mul _ _ (hS.mem_toFinset.mpr hP)]
    exact Ideal.mul_mem_left _ _ (hτP P hP)

lemma map_eq_zero_of_range {X : Scheme.{0}} (R : SmallEtaleAbelianSheaf X) {V W V' : X.Etale}
    (kW : W ⟶ V) (m : V' ⟶ V) (hm : Set.range m.left ⊆ Set.range kW.left)
    (a : ToType (R.obj.obj (op V))) (ha : R.obj.map kW.op a = 0) : R.obj.map m.op a = 0 := by
  refine isSeparated_ofArrows R (P := fun _ : Unit ↦ pullback kW m)
    (fun _ ↦ pullback.snd kW m) ?_ (fun _ ↦ ?_)
  · refine Set.eq_univ_of_forall fun z ↦ Set.mem_iUnion.2 ⟨(), ?_⟩
    obtain ⟨w, hw⟩ := hm ⟨z, rfl⟩
    obtain ⟨t, -, ht2⟩ := Scheme.Pullback.exists_preimage_pullback w z hw
    obtain ⟨e, -, he⟩ := exists_lift_pb kW m (pullback.fst kW.left m.left)
      (pullback.snd kW.left m.left) pullback.condition
    exact ⟨e t, by rw [← Scheme.Hom.comp_apply, he, ht2]⟩
  · rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, ← pullback.condition,
      op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ha, map_zero, map_zero]

variable {k : Type} [Field k] {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  [SmoothOfRelativeDimension 1 c]

attribute [local instance] Curve.rightAlg Curve.genericField

variable (X) in

/-- All geometric stalks of `R` at the generic point vanish. -/
def GenericZero (R : SmallEtaleAbelianSheaf X) : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsSepClosed Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ Spec X.functionField),
    Subsingleton (ToType ((Scheme.pointSmallEtale (ξ ≫ genericMap X)).sheafFiber.obj R))

variable {R : SmallEtaleAbelianSheaf X}

lemma exists_eq_zero_of_genericZero (hR : GenericZero X R) {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (ξ : Spec (CommRingCat.of Ω) ⟶ Spec X.functionField) {V : X.Etale}
    (x : (Scheme.pointSmallEtale (ξ ≫ genericMap X)).fiber.obj V) (a : ToType (R.obj.obj (op V))) :
    ∃ (W : X.Etale) (f : W ⟶ V) (w : (Scheme.pointSmallEtale (ξ ≫ genericMap X)).fiber.obj W),
      (Scheme.pointSmallEtale (ξ ≫ genericMap X)).fiber.map f w = x ∧ R.obj.map f.op a = 0 := by
  obtain ⟨W, f, w, hw, h⟩ := ((Scheme.pointSmallEtale (ξ ≫ genericMap X)).toPresheafFiber_eq_iff'
    V x a 0).1 ((hR Ω ξ).elim _ _)
  exact ⟨W, f, w, hw, h.trans (map_zero _)⟩

omit [IsIntegral X] in
lemma etale_left {V W : X.Etale} (f : V ⟶ W) : AlgebraicGeometry.Etale f.left := by
  have : AlgebraicGeometry.Etale V.hom := V.prop
  have : AlgebraicGeometry.Etale W.hom := W.prop
  have h : f.left ≫ W.hom = V.hom := MorphismProperty.Over.w f
  have : AlgebraicGeometry.Etale (f.left ≫ W.hom) := by rw [h]; infer_instance
  exact AlgebraicGeometry.Etale.of_comp f.left W.hom

end WeilConjectures.TraceFormula.Finiteness


