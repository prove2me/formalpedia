-- Prove2me | solution 1 for GlobalTheory.HensNbhd.exists_finite_etale_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:03:19.346918+00:00
-- url     : https://prove2.me/submissions/6bbf6172-34a3-4a4a-b936-6044a913648b

import Mathlib
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_32.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteEtaleOfEtale
import Theorems.hex_de.hex_d7.Thm_GlobalTheory_HensNbhd_exists_finite_etale_of_etale
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_c4.hex_c3.Thm_GlobalTheory_Conormal_map_comp
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_3a.hex_de.Thm_GlobalTheory_ThetaCone_isPrime
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HensNbhd
namespace GlobalTheory.HensNbhd
theorem _root_.solution : ∀ (R : Type) [CommRing R] [HenselianLocalRing R] [IsNoetherianRing R] (U : Scheme.{0}) (u : U ⟶ Sp R),
    Etale u → closedPoint R ∈ Set.range u →
    ∃ (R' : Type) (_ : CommRing R') (_ : IsLocalRing R') (ρ : R →+* R') (_ : IsLocalHom ρ),
      ρ.Finite ∧ ρ.Etale ∧ (maximalIdeal R).map ρ = maximalIdeal R' ∧
      (letI := (ResidueField.map ρ).toAlgebra; Algebra.IsSeparable (ResidueField R) (ResidueField R')) ∧
      (IsAdicComplete (maximalIdeal R) R → IsAdicComplete (maximalIdeal R') R') ∧
      ∃ σ : Sp R' ⟶ U, σ ≫ u = spMap ρ := by
  intro R _ _ _ U u hu ⟨s, hs⟩
  obtain ⟨V, hV, hsV, -⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp U.isBasis_affineOpens) (show s ∈ (⊤ : U.Opens) from trivial)
  have hV' : IsAffineOpen V := hV
  obtain ⟨t, rfl⟩ : s ∈ Set.range hV'.fromSpec := by rw [hV'.range_fromSpec]; exact hsV
  let f := hV'.fromSpec ≫ u
  have hf : Etale f := inferInstance
  let φ := Spec.preimage f
  have hφ : Spec.map φ = f := Spec.map_preimage f
  have het : RingHom.Etale φ.hom := by
    rw [← HasRingHomProperty.Spec_iff (P := @Etale), hφ]; exact hf
  letI := φ.hom.toAlgebra
  haveI : Algebra.Etale R Γ(U, V) := het
  have hq : t.asIdeal.comap (algebraMap R Γ(U, V)) = maximalIdeal R := by
    have h1 : (Spec.map φ) t = closedPoint R := by
      rw [hφ, ← hs]; rfl
    exact congrArg PrimeSpectrum.asIdeal h1
  haveI : t.asIdeal.IsPrime := t.isPrime
  obtain ⟨R', i1, i2, ρ, i3, h1, h2, h3, h4, h5, ψ, hψ⟩ :=
    exists_finite_etale_of_etale R Γ(U, V) t.asIdeal hq
  refine ⟨R', i1, i2, ρ, i3, h1, h2, h3, h4, h5, Spec.map (CommRingCat.ofHom ψ) ≫ hV'.fromSpec, ?_⟩
  rw [Category.assoc]
  change Spec.map (CommRingCat.ofHom ψ) ≫ f = _
  rw [← hφ, ← Spec.map_comp, ← hψ]
  rfl
end GlobalTheory.HensNbhd
