-- Prove2me | solution 1 for GlobalTheory.FactorDepth.exists_cdvr_centred_trdegGe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:23:44.065669+00:00
-- url     : https://prove2.me/submissions/567850e5-556a-4d28-863a-104ed5d01367

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_72.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationRingPrimeDominanceStatement
import Definitions.hex_84.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteDvrPointLifting
import Theorems.hex_3a.hex_05.Thm_GlobalTheory_FactorDepth_trdegGe_map_of_ringHom
import Theorems.hex_84.hex_3b.Thm_GlobalTheory_FactorDepth_exists_specializes_over_closedPoint
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_c0.hex_82.Thm_GlobalTheory_T_valuation_ring_prime_dominance
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FactorDepth
open GlobalTheory GlobalTheory.FactorDepth
namespace GlobalTheory.FactorDepth
theorem _root_.solution (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    (X : Scheme.{0}) (s : X ⟶ Sp O) [IsProper s] (K : Type) [Field K] (g : Sp K ⟶ X) [IsPreimmersion g]
    (a : O →+* K) (ha : Function.Injective a) (hg : g ≫ s = spMap a) (d : ℕ)
    (hd : letI := a.toAlgebra; (d : Cardinal) ≤ Algebra.trdeg O K) :
    ∃ (T : CDVR) (yt : Sp T.V ⟶ X) (ψ : K →+* T.Fr) (b : O →+* T.V), IsLocalHom b ∧ yt ≫ s = spMap b ∧
      spMap (algebraMap T.V T.Fr) ≫ yt = spMap ψ ≫ g ∧ TrdegGe (X.residueField (yt (closedPoint T.V))) d := by
  obtain ⟨ξ, hξ, hs⟩ := exists_specializes_over_closedPoint O X s (g (closedPoint K))
  obtain ⟨A, _, j, _, p, rfl⟩ : ∃ (A : Type) (_ : CommRing A) (j : Sp A ⟶ X) (_ : IsOpenImmersion j)
      (p : PrimeSpectrum A), j p = ξ := by
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ ξ) isOpen_univ
    have hU : IsAffineOpen U := hU
    have : ξ ∈ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact hxU
    obtain ⟨p, hp⟩ := this
    exact ⟨Γ(X, U), inferInstance, hU.fromSpec, inferInstanceAs (IsOpenImmersion hU.fromSpec), p, hp⟩
  have hr : Set.range g ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x (closedPoint K)]
    exact hξ.mem_open j.isOpenEmbedding.isOpen_range ⟨p, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : A →+* K, spMap φ ≫ j = g :=
    ⟨(Spec.preimage (IsOpenImmersion.lift j g hr)).hom, by
      rw [spMap, CommRingCat.ofHom_hom, Spec.map_preimage, IsOpenImmersion.lift_fac]⟩
  obtain ⟨α, hα⟩ : ∃ α : O →+* A, spMap α = j ≫ s :=
    ⟨(Spec.preimage (j ≫ s)).hom, by rw [spMap, CommRingCat.ofHom_hom, Spec.map_preimage]⟩
  have hcomp : φ.comp α = a := by
    have : spMap (φ.comp α) = spMap a := by
      rw [← hg, ← hφ, Category.assoc, ← hα, spMap, CommRingCat.ofHom_comp, Spec.map_comp]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this)
  let _ := a.toAlgebra
  let _ := φ.toAlgebra
  let _ := α.toAlgebra
  have : IsScalarTower O A K := IsScalarTower.of_algebraMap_eq' hcomp.symm
  have hft : Algebra.FiniteType O A :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := CommRingCat.ofHom α)).mp
      (show LocallyOfFiniteType (spMap α) from hα ▸ inferInstance)
  have hpre : IsPreimmersion (spMap φ) := by
    have : IsPreimmersion (spMap φ ≫ j) := hφ ▸ inferInstance
    exact IsPreimmersion.of_comp _ j
  have hst : φ.SurjectiveOnStalks := ((IsPreimmersion.SpecMap_iff (CommRingCat.ofHom φ)).1 hpre).2
  have hfr : ∀ x : K, ∃ u v : A, algebraMap A K v ≠ 0 ∧ x * algebraMap A K v = algebraMap A K u := fun x => by
    obtain ⟨u, v, c, hc, hv, e⟩ := RingHom.surjectiveOnStalks_iff_forall_ideal.1 hst ⊥ bot_ne_top x
    refine ⟨u, v, hv, mul_left_cancel₀ (show c ≠ 0 from hc) ?_⟩
    rw [mul_comm x, ← mul_assoc]
    exact e
  have hker : RingHom.ker (algebraMap A K) ≤ p.asIdeal := by
    have h1 : j (spMap φ (closedPoint K)) ⤳ j p := by
      rw [← hφ] at hξ
      exact hξ
    have h2 := (PrimeSpectrum.le_iff_specializes (PrimeSpectrum.comap φ (closedPoint K)) p).mpr
      (j.isOpenEmbedding.isInducing.specializes_iff.mp h1)
    exact fun x hx => h2 (show φ x ∈ (closedPoint K).asIdeal from (show φ x = 0 from hx) ▸ Ideal.zero_mem _)
  have hmax : (maximalIdeal O).map (algebraMap O A) ≤ p.asIdeal := by
    have h1 : (j ≫ s) p = closedPoint O := hs
    rw [← hα] at h1
    exact Ideal.map_le_iff_le_comap.2 (congrArg PrimeSpectrum.asIdeal h1).ge
  obtain ⟨T, f, ψ, e, hl, ht⟩ := GlobalTheory.T.valuation_ring_prime_dominance O A K ha hfr p.asIdeal p.isPrime hker hmax d hd
  refine ⟨T, spMap f ≫ j, ψ, f.comp α, hl, ?_, ?_, ?_⟩
  · rw [Category.assoc, ← hα, spMap, spMap, spMap, CommRingCat.ofHom_comp, Spec.map_comp]
  · rw [← hφ, ← Category.assoc, ← Category.assoc, spMap, spMap, spMap, spMap, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, e]
  · let q : Sp A := PrimeSpectrum.comap f (closedPoint T.V)
    exact trdegGe_map_of_ringHom (k := q.asIdeal.ResidueField) (k' := X.residueField (j q))
      ((Scheme.Spec.residueFieldIso (.of A) q).inv ≫ inv (j.residueFieldMap q)).hom ht
end GlobalTheory.FactorDepth
