-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MixZ.CycleRat.multAt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:49:29.959904+00:00
-- url     : https://prove2.me/submissions/c59f5d25-ad86-41da-8bbe-1387e81d94e4

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_20.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointIdealMultiprojectivePrime
import Definitions.hex_82.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemPointIdealIffEvalCoordsZero
import Definitions.hex_cc.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpecializesIffPointIdealLe
import Definitions.hex_62.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiprojectivePrimeEqPointIdeal
import Definitions.hex_44.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermRepMetricSmooth
import Definitions.hex_5a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComplexPointLiftsToMulticone
import Definitions.hex_18.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictedFormNonzeroOnGenericPoint
import Definitions.hex_2e.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HolomorphicLiftGivesHolomorphicSection
import Definitions.hex_61.hex_ba.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypC
import Definitions.hex_1c.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagOrd
import Definitions.hex_0e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumLengthMulLogCardEqNegLogAdicAbvNorm
import Definitions.hex_aa.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitChartMult
import Definitions.hex_fd.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MinimalPrimesMap
import Definitions.hex_78.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCycleOfRational
import Theorems.hex_8a.hex_63.Thm_GlobalTheory_CompanionTheory_MixZ_CycleRat_phi_X_chart
import Theorems.hex_d0.hex_38.Thm_GlobalTheory_CompanionTheory_MixZ_CycleRat_phi_surjective
import Theorems.hex_72.hex_07.Thm_GlobalTheory_CompanionTheory_MixZ_CycleRat_cone_of_isMultiHomog
import Theorems.hex_7d.hex_ad.Thm_GlobalTheory_CompanionTheory_MixZ_CycleRat_cone_eq_zero_iff
import Theorems.hex_3d.hex_bf.Thm_GlobalTheory_CompanionTheory_MixZ_CycleRat_mem_ptIdeal_iff_mem_qOf
import Theorems.hex_9b.hex_8c.Thm_GlobalTheory_CompanionTheory_MixZ_CycleRat_map_ptIdeal_eq
import Theorems.hex_79.hex_87.Thm_GlobalTheory_CompanionTheory_MixZ_CycleRat_mem_genericPoint_iff
import Theorems.hex_bf.hex_d5.Thm_GlobalTheory_CompanionTheory_MixZ_CycleRat_localQuotLength_congr
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_49.hex_c5.Thm_GlobalTheory_CompanionTheory_MPDict_isMultiProjPrime_ptIdeal
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_64.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_OrbitChartMult_multAt_eq_localQuotLength_of_083cc3b8006e
import Theorems.hex_f5.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_OrbitChartMult_weightedHomogeneousComponent_mem_of_isMultiHomogIdeal_91ec1ac4e335
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open ReciprocityTheory.ChartRestriction.G.Geo (MRing HermLine IsMultiHomog IsMultiHomogIdeal IsRelevant IsMultiProjPrime divSupp multAt)
open ReciprocityTheory.ChartRestriction.G.AI.I2 (IsRatSectionOn)
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ GlobalTheory.CompanionTheory.MixZ.CycleRat
variable {m : ℕ} {n : Fin (m + 1) → ℕ} {X : Scheme.{0}} [IsIntegral X] {i : X ⟶ MP ℤ m n}
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.OrbitChartMult
variable [IsClosedImmersion i] (c : ∀ k, Bk n k)
namespace GlobalTheory.CompanionTheory.MixZ.CycleRat
theorem _root_.solution {z : X} (hz : z ∈ i ⁻¹ᵁ mchart c) {s : Pol n} {a : Fin (m + 1) → ℕ} (hs : IsMultiHomog s a) :
    multAt (ptIdeal (i (genericPoint X)) ⊔ Ideal.span {s}) (ptIdeal (i z)) =
      localQuotLength (qOf c hz) (phi i c s) := by
  have hη : genericPoint X ∈ i ⁻¹ᵁ mchart c := gen_mem hz
  have hV := isMultiProjPrime_ptIdeal m n (i z)
  have : (ptIdeal (i z)).IsPrime := hV.1
  have e := map_ptIdeal_eq c hz
  have : ((ptIdeal (i z)).map (phi i c)).IsPrime := e ▸ inferInstance
  have hXV : ∀ k, (MvPolynomial.X ⟨k, c k⟩ : Pol n) ∉ ptIdeal (i z) := fun k h => by
    have h1 := (mem_ptIdeal_iff_mem_qOf c hz ((geoMultiHomog_iff _ _).2
      (isWeightedHomogeneous_X ℤ (coordDeg n) ⟨k, c k⟩))).1 h
    rw [phi_X_chart] at h1
    exact (Ideal.ne_top_iff_one _).1 (Ideal.IsPrime.ne_top inferInstance) h1
  haveI : Nonempty (i ⁻¹ᵁ mchart c) := ⟨⟨z, hz⟩⟩
  have key := multAt_eq_localQuotLength_of (phi i c) (cone (phi i c))
    (fun hF => cone_of_isMultiHomog _ ((geoMultiHomog_iff _ _).2 hF)) (ptIdeal (i z)) (phi_surjective c)
    (ptIdeal (i (genericPoint X)))
    (cone_eq_zero_iff _ (isMultiProjPrime_ptIdeal m n _).2.1 fun s a hs => mem_genericPoint_iff c hη hs)
    (fun v hv e => weightedHomogeneousComponent_mem_of_isMultiHomogIdeal hV.2.1 hv e)
    (fun hF hm => (mem_ptIdeal_iff_mem_qOf c hz ((geoMultiHomog_iff _ _).2 hF)).2 (e ▸ hm))
    c (phi_X_chart c) hXV ((geoMultiHomog_iff s a).1 hs)
  exact key.trans (localQuotLength_congr e _)
end GlobalTheory.CompanionTheory.MixZ.CycleRat
