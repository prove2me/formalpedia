-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.mem_range_stalk_of_ord_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:13:14.286301+00:00
-- url     : https://prove2.me/submissions/c917c501-6386-46ba-8048-5b4b6d59a344

import Mathlib
import Definitions.hex_a8.hex_d5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisor
import Definitions.hex_0e.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorLocal
import Theorems.hex_b1.hex_05.Thm_GroundTheory_Arith_SchemeCoh_PrimeDivisor_ord_nonneg_iff
import Theorems.hex_c8.hex_6c.Thm_GroundTheory_Arith_SchemeCoh_mem_range_of_forall_prime
import Theorems.hex_4a.hex_d9.Thm_GroundTheory_Arith_SchemeCoh_height_span_prime
import Theorems.hex_fc.hex_b8.Thm_GroundTheory_Arith_SchemeCoh_affine_fromSpec_mem
import Theorems.hex_91.hex_7c.Thm_GroundTheory_Arith_SchemeCoh_affine_fromSpec_specializes_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory AlgebraicGeometry IsDedekindDomain TopologicalSpace Topology
universe u
variable {X : Scheme.{u}}
variable [IsIntegral X] [IsLocallyNoetherian X] [IsLocallyFactorial X]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (x : X) (f : X.functionField)
    (h : ∀ Z : PrimeDivisor X, Z.point ⤳ x → 0 ≤ Z.ord f) :
    f ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range := by
  by_cases hf0 : f = 0
  · exact ⟨0, by simp [hf0]⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hne : Nonempty U := ⟨⟨x, hxU⟩⟩
  obtain ⟨p, rfl⟩ : ∃ p, hU.fromSpec p = x := ⟨_, hU.fromSpec_primeIdealOf ⟨x, hxU⟩⟩
  have : p.asIdeal.IsPrime := PrimeSpectrum.isPrime p
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec p, affine_fromSpec_mem hU p⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk (hU.fromSpec p)) p.asIdeal :=
    hU.isLocalization_stalk' p (affine_fromSpec_mem hU p)
  have := IsLocallyFactorial.ufm_stalk (X := X) (hU.fromSpec p)
  apply mem_range_of_forall_prime
  intro π hπ
  have hQ : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  set q : Spec Γ(X, U) := ⟨(Ideal.span {π}).comap (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec p))), Ideal.comap_isPrime _ _⟩
  have hqp : q.asIdeal ≤ p.asIdeal := by
    rw [← IsLocalization.AtPrime.under_maximalIdeal (X.presheaf.stalk (hU.fromSpec p)) p.asIdeal]
    apply Ideal.comap_mono
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (IsLocalRing.mem_maximalIdeal π).mpr hπ.not_isUnit
  have hqh : q.asIdeal.height = 1 := by
    change (Ideal.under Γ(X, U) (Ideal.span {π})).height = 1
    rw [IsLocalization.height_under p.asIdeal.primeCompl, height_span_prime hπ]
  have hzx : hU.fromSpec q ⤳ hU.fromSpec p := (affine_fromSpec_specializes_iff hU q p).mpr hqp
  have : q.asIdeal.IsPrime := PrimeSpectrum.isPrime q
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec q, affine_fromSpec_mem hU q⟩
  have hlocq : IsLocalization.AtPrime (X.presheaf.stalk (hU.fromSpec q)) q.asIdeal :=
    hU.isLocalization_stalk' q (affine_fromSpec_mem hU q)
  have hdim : ringKrullDim (X.presheaf.stalk (hU.fromSpec q)) = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height q.asIdeal, hqh]
    rfl
  let Z : PrimeDivisor X := ⟨hU.fromSpec q, hdim⟩
  have hmem : f ∈ (algebraMap (X.presheaf.stalk (hU.fromSpec q)) X.functionField).range :=
    (Z.ord_nonneg_iff hf0).mp (h Z hzx)
  obtain ⟨w, hw⟩ := hmem
  obtain ⟨⟨b', t'⟩, rfl⟩ := IsLocalization.mk'_surjective q.asIdeal.primeCompl w
  have hcompat : ∀ (y : Spec Γ(X, U)) (a : Γ(X, U)),
      letI := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec y, affine_fromSpec_mem hU y⟩
      algebraMap (X.presheaf.stalk (hU.fromSpec y)) X.functionField
        (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec y)) a) = X.germToFunctionField U a :=
    fun y a => Scheme.algebraMap_germ_eq_germToFunctionField X (affine_fromSpec_mem hU y) a
  have hft : f * X.germToFunctionField U t' = X.germToFunctionField U b' := by
    rw [← hw, ← hcompat q t', ← hcompat q b', ← map_mul]
    congr 1
    exact IsLocalization.mk'_spec _ _ _
  refine ⟨algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) b',
    algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) t', ?_, ?_⟩
  · intro hdvd
    apply t'.2
    change algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) t' ∈ Ideal.span {π}
    exact Ideal.mem_span_singleton.mpr hdvd
  · rw [hcompat p t', hcompat p b', hft]
end GroundTheory.Arith.SchemeCoh
