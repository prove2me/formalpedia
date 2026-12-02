-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Small.ReadFinTest.exists_algPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:43:51.158575+00:00
-- url     : https://prove2.me/submissions/5d0faa51-4035-4dac-b201-dff9f7b35a36

import Mathlib
import Definitions.hex_6f.hex_f9.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ReadsRootsFinZero
import Definitions.hex_41.hex_0e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ExistsAlgPtOff
import Theorems.hex_71.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_Small_ReadFinTest_aeval_inst
import Theorems.hex_0f.hex_f5.Thm_GlobalTheory_CompanionTheory_Ar_Small_ReadFinTest_exists_algHom
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_79.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Small_GenFrame_rdHom_apply
import Theorems.hex_f1.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_Small_labelFin_val
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Small.GenFrame.rdHom_apply
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Small.labelFin_val
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Small.ReadFinTest
open MvPolynomial NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj (Rul Ix ex sec ramOverZ)
open GlobalTheory.CompanionTheory.Ar.Ref (pjSys UnifAll)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Small.ReadFinTest
theorem _root_.solution [CharZero Ω] (y : (Σ k, ι k) → Ω) (hy : IsRelevant (mCoordIdeal y)) {u : MRing ι}
    (hu : u ∉ mCoordIdeal y) (p : ℕ) [Fact p.Prime] : ∃ z ∈ algPts p (mCoordIdeal y), aeval z u ≠ 0 := by
  classical
  choose i hi using hy
  let F := FractionRing (MvPolynomial K Ω)
  let φ : MRing ι →+* F := (algebraMap (MvPolynomial K Ω) F).comp (mConeMap y).toRingHom
  have hφ : ∀ f, φ f = 0 ↔ f ∈ mCoordIdeal y := fun f =>
    map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial K Ω) F)
  haveI : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial K Ω) F)
  let v : MRing ι := u * ∏ k, X ⟨k, i k⟩
  have hv : φ v ≠ 0 := by
    rw [map_mul, map_prod]
    exact mul_ne_zero (fun h => hu ((hφ _).1 h)) (Finset.prod_ne_zero_iff.2 fun k _ h => hi k ((hφ _).1 h))
  let s : Finset F := insert (φ v)⁻¹ (Finset.univ.image fun q => φ (X q))
  let B := Algebra.adjoin ℚ (s : Set F)
  haveI : Algebra.FiniteType ℚ B := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_adjoin_finset s)
  have hX : ∀ q, φ (X q) ∈ B := fun q => Algebra.subset_adjoin (by simp [s])
  have hvi : (φ v)⁻¹ ∈ B := Algebra.subset_adjoin (by simp [s])
  obtain ⟨ψ, hψ⟩ := exists_algHom B p
  let χ : MRing ι →ₐ[ℤ] B := aeval fun q => ⟨φ (X q), hX q⟩
  have hχ : ∀ f, (χ f : F) = φ f := fun f => by
    have : (B.val.toRingHom.comp χ.toRingHom) = φ := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun q => ?_)
      · simp
      · simp [χ]
    exact DFunLike.congr_fun this f
  let z : (Σ k, ι k) → PadicAlgCl p := fun q => ψ ⟨φ (X q), hX q⟩
  have hz : ∀ f, aeval z f = ψ (χ f) := fun f => by
    have : (aeval z : MRing ι →ₐ[ℤ] PadicAlgCl p).toRingHom = ψ.toRingHom.comp χ.toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun q => ?_)
      · simp
      · simp [χ, z]
    exact DFunLike.congr_fun this f
  have hzv : aeval z v ≠ 0 := by
    rw [hz]
    have : χ v * ⟨_, hvi⟩ = 1 := Subtype.ext (by simpa [hχ] using mul_inv_cancel₀ hv)
    exact left_ne_zero_of_mul_eq_one (by rw [← map_mul, this, map_one])
  rw [map_mul, map_prod] at hzv
  refine ⟨z, ⟨⟨fun k => ⟨i k, ?_⟩, fun f hf => ?_⟩, fun q => ?_⟩, left_ne_zero_of_mul hzv⟩
  · simpa using Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hzv) k (Finset.mem_univ _)
  · refine (aeval_inst _ _ z f).trans ((hz f).trans ?_)
    rw [show χ f = 0 from Subtype.ext (by rw [hχ]; exact (hφ f).2 hf), map_zero]
  · exact hψ _
end GlobalTheory.CompanionTheory.Ar.Small.ReadFinTest
