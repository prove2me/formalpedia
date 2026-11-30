-- Prove2me | solution 1 for GlobalTheory.reduced_fibres_almost_all_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:29:05.979827+00:00
-- url     : https://prove2.me/submissions/79fe7f63-4bb3-4cf7-a477-d50e997f8454

import Mathlib
import Definitions.hex_1a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedFibresAlmostAllOfSeparableDedekindCurve

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (k A : Type) [Field k] [IsAlgClosed k] [CommRing A] [IsDedekindDomain A] [Algebra k A] (y : A), (Polynomial.aeval (R := k) y).Finite → Function.Injective (Polynomial.aeval (R := k) y) → Algebra.IsSeparable (IntermediateField.adjoin k {algebraMap A (FractionRing A) y}) (FractionRing A) → ∃ δ : k[X], δ ≠ 0 ∧ ∀ α : k, δ.eval α ≠ 0 → ∀ Q : Ideal A, Q.IsMaximal → y - algebraMap k A α ∉ Q ^ 2 := by
  intro k A _ _ _ _ _ y hfin hinj hsep
  letI : Algebra k[X] A := (Polynomial.aeval (R := k) y).toRingHom.toAlgebra
  have hmap : ∀ p : k[X], algebraMap k[X] A p = Polynomial.aeval y p := fun p => rfl
  haveI : IsScalarTower k k[X] A := IsScalarTower.of_algebraMap_eq (fun c => by
    rw [hmap, Polynomial.algebraMap_apply, Polynomial.aeval_C]; rfl)
  haveI : Module.Finite k[X] A := hfin
  haveI : FaithfulSMul k[X] A := (faithfulSMul_iff_algebraMap_injective k[X] A).mpr hinj
  letI : Algebra (FractionRing k[X]) (FractionRing A) := FractionRing.liftAlgebra k[X] (FractionRing A)
  haveI : IsScalarTower k[X] (FractionRing k[X]) (FractionRing A) :=
    FractionRing.isScalarTower_liftAlgebra k[X] (FractionRing A)
  set L := FractionRing A
  set K := FractionRing k[X]
  set ybar : L := algebraMap A L y
  set E := IntermediateField.adjoin k {ybar}
  have hpoly : ∀ p : k[X], algebraMap K L (algebraMap k[X] K p) = algebraMap A L (Polynomial.aeval y p) := by
    intro p
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k[X] A L]; rfl
  have hpolyE : ∀ p : k[X], algebraMap A L (Polynomial.aeval y p) ∈ E := by
    intro p
    have : algebraMap A L (Polynomial.aeval y p) = Polynomial.aeval ybar p := by
      rw [Polynomial.aeval_algebraMap_apply]
    rw [this]
    have hy : ybar ∈ E := IntermediateField.mem_adjoin_simple_self k ybar
    have := Polynomial.aeval_algHom_apply E.val (⟨ybar, hy⟩ : E) p
    simp only [IntermediateField.coe_val] at this
    rw [show ybar = ((⟨ybar, hy⟩ : E) : L) from rfl, this]
    exact (Polynomial.aeval (⟨ybar, hy⟩ : E) p).2
  have hrange : ∀ z : K, algebraMap K L z ∈ E := by
    intro z
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := k[X]) z
    rw [map_div₀, hpoly, hpoly]
    exact div_mem (hpolyE a) (hpolyE b)
  let f : K →+* E := (algebraMap K L).codRestrict E hrange
  have hf : ∀ z : K, (f z : L) = algebraMap K L z := fun z => rfl
  let S : IntermediateField k L := (algebraMap K L).fieldRange.toIntermediateField (fun c =>
    ⟨algebraMap k[X] K (Polynomial.C c), by
      rw [hpoly, Polynomial.aeval_C, ← IsScalarTower.algebraMap_apply]⟩)
  have hES : E ≤ S := IntermediateField.adjoin_simple_le_iff.2
    ⟨algebraMap k[X] K Polynomial.X, by rw [hpoly, Polynomial.aeval_X]⟩
  have hsurj : Function.Surjective f := by
    intro e
    obtain ⟨z, hz⟩ := hES e.2
    exact ⟨z, Subtype.ext (by rw [hf]; exact hz)⟩
  let e₁ : E ≃+* K := (RingEquiv.ofBijective f ⟨f.injective, hsurj⟩).symm
  have he : (algebraMap K L).comp (e₁ : E →+* K) = (RingEquiv.refl L : L →+* L).comp (algebraMap E L) := by
    ext x
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe, RingEquiv.refl_apply]
    rw [← hf]
    change ((RingEquiv.ofBijective f ⟨f.injective, hsurj⟩) ((RingEquiv.ofBijective f ⟨f.injective, hsurj⟩).symm x) : L) = _
    rw [RingEquiv.apply_symm_apply]; rfl
  haveI : Algebra.IsSeparable K L := Algebra.IsSeparable.of_equiv_equiv e₁ (RingEquiv.refl L) he
  have hD := differentIdeal_ne_bot (A := k[X]) (B := A)
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD
  have hc := Ideal.comap_ne_bot_of_integral_mem hd0 hd (Algebra.IsIntegral.isIntegral (R := k[X]) d)
  obtain ⟨δ, hδ, hδ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
  refine ⟨δ, hδ0, fun α hα Q hQ hmem' => hα ?_⟩
  have hmem : algebraMap k[X] A (X - C α) ∈ Q ^ 2 := by
    rw [hmap, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; exact hmem'
  set p : Ideal k[X] := Ideal.span {X - C α} with hpdef
  haveI hpmax : p.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C α)
  have hp0 : p ≠ ⊥ := by
    rw [hpdef, Ne, Ideal.span_singleton_eq_bot]; exact X_sub_C_ne_zero α
  have hP : Q ^ 2 ∣ p.map (algebraMap k[X] A) := by
    rw [Ideal.dvd_iff_le, hpdef, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨y, hy, rfl⟩
    rw [Set.mem_singleton_iff] at hy
    subst hy; exact hmem
  have hdiv := pow_sub_one_dvd_differentIdeal (A := k[X]) (B := A) Q 2 hp0 hP
  rw [show 2 - 1 = 1 from rfl, pow_one, Ideal.dvd_iff_le] at hdiv
  have hδQ : δ ∈ Q.comap (algebraMap k[X] A) := hdiv hδ
  have hXQ : X - C α ∈ Q.comap (algebraMap k[X] A) :=
    Ideal.mem_comap.mpr (Ideal.pow_le_self two_ne_zero hmem)
  have hle : p ≤ Q.comap (algebraMap k[X] A) := by
    rw [hpdef, Ideal.span_le, Set.singleton_subset_iff]; exact hXQ
  have heq : p = Q.comap (algebraMap k[X] A) :=
    hpmax.eq_of_le (hQ.isPrime.comap _).ne_top hle
  rw [← heq, hpdef, Ideal.mem_span_singleton, dvd_iff_isRoot] at hδQ
  exact hδQ
end GlobalTheory
