-- Prove2me | solution 1 for GlobalTheory.SqIntRep.memLp_coef_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:46:50.078758+00:00
-- url     : https://prove2.me/submissions/c9c706ba-d121-43a2-aca5-88c3d79cf0cb

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_4b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalar
import Definitions.hex_61.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SchurOrthogonalityIndefiniteUnitaryGroup
import Definitions.hex_78.hex_35.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SchurOrthogonalitySquareIntegrable
import Theorems.hex_83.hex_39.Thm_GlobalTheory_SqIntRep_mem_coefGraph
import Theorems.hex_a4.hex_cf.Thm_GlobalTheory_SqIntRep_isClosed_coefGraph
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_94.hex_5c.Thm_GlobalTheory_SchurOrth_inner_rep
import Theorems.hex_cf.hex_30.Thm_GlobalTheory_hilbert_schur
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
open MeasureTheory
open scoped InnerProductSpace
open GlobalTheory
open GlobalTheory.SqIntRep
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type} [Group G] [MeasurableSpace G] {μ : Measure G}
namespace GlobalTheory.SqIntRep
theorem _root_.solution [CompleteSpace H] [MeasurableMul G] [μ.IsMulRightInvariant]
    (π : G →* (H →L[ℂ] H)) (hπ : ∀ g v, ‖π g v‖ = ‖v‖)
    (hirr : ∀ S : Submodule ℂ H, IsClosed (S : Set H) → (∀ g, ∀ v ∈ S, π g v ∈ S) → S = ⊥ ∨ S = ⊤)
    {w v₀ : H} (hv₀ : v₀ ≠ 0) (h : MemLp (fun g => ⟪w, π g v₀⟫_ℂ) 2 μ) (v : H) :
    MemLp (fun g => ⟪w, π g v⟫_ℂ) 2 μ := by
  set Γ := coefGraph μ π w with hΓ
  haveI : CompleteSpace Γ := (isClosed_coefGraph (μ := μ) π w).completeSpace_coe
  let ρ : G → (Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ) := fun g =>
    Lp.compMeasurePreservingₗᵢ ℂ (fun x => x * g) (measurePreserving_mul_right μ g)
  have hρ : ∀ g (a : H) (f : Lp ℂ 2 μ), WithLp.toLp 2 (a, f) ∈ Γ →
      WithLp.toLp 2 (π g a, ρ g f) ∈ Γ := by
    intro g a f hf
    have h1 : (f : G → ℂ) =ᵐ[μ] fun x => ⟪w, π x a⟫_ℂ := hf
    have h2 := (measurePreserving_mul_right μ g).quasiMeasurePreserving.ae_eq_comp h1
    have h3 := Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_right μ g)
    change ((ρ g f : Lp ℂ 2 μ) : G → ℂ) =ᵐ[μ] fun x => ⟪w, π x (π g a)⟫_ℂ
    refine (h3.trans h2).trans (Filter.Eventually.of_forall fun x => ?_)
    simp [map_mul]
  have huniq : ∀ (a : H) (f f' : Lp ℂ 2 μ), WithLp.toLp 2 (a, f) ∈ Γ → WithLp.toLp 2 (a, f') ∈ Γ →
      f = f' := by
    intro a f f' hf hf'
    have h1 : (f : G → ℂ) =ᵐ[μ] fun x => ⟪w, π x a⟫_ℂ := hf
    have h2 : (f' : G → ℂ) =ᵐ[μ] fun x => ⟪w, π x a⟫_ℂ := hf'
    exact Lp.ext (h1.trans h2.symm)
  have hinv : ∀ g (a : H), π g (π g⁻¹ a) = a := fun g a => by
    rw [← ContinuousLinearMap.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  let ι : H →L[ℂ] WithLp 2 (H × Lp ℂ 2 μ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ H (Lp ℂ 2 μ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℂ H (Lp ℂ 2 μ))
  have hι : ∀ a, ι a = WithLp.toLp 2 (a, 0) := fun a => rfl
  let A : H →L[ℂ] H := (WithLp.fstL 2 ℂ H (Lp ℂ 2 μ)).comp (Γ.starProjection.comp ι)
  have hA : ∀ a, A a = (Γ.starProjection (ι a)).fst := fun a => rfl
  have hcomm : ∀ g, π g * A = A * π g := by
    intro g
    ext a
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, hA, hA]
    set p := Γ.starProjection (ι a) with hp
    have hpm : WithLp.toLp 2 (p.fst, p.snd) ∈ Γ := Γ.starProjection_apply_mem _
    have key : Γ.starProjection (ι (π g a)) = WithLp.toLp 2 (π g p.fst, ρ g p.snd) := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hρ g _ _ hpm) fun q hq => ?_
      have hq' : WithLp.toLp 2 (q.fst, q.snd) ∈ Γ := hq
      have h1 := hρ g⁻¹ _ _ hq'
      have h2 := hρ g _ _ h1
      rw [hinv] at h2
      have h3 : ρ g (ρ g⁻¹ q.snd) = q.snd := huniq _ _ _ h2 hq'
      have h4 := Submodule.starProjection_inner_eq_zero (K := Γ) (ι a) _ h1
      rw [← hp, WithLp.prod_inner_apply] at h4
      rw [WithLp.prod_inner_apply]
      change ⟪a - p.fst, π g⁻¹ q.fst⟫_ℂ + ⟪0 - p.snd, ρ g⁻¹ q.snd⟫_ℂ = 0 at h4
      change ⟪π g a - π g p.fst, q.fst⟫_ℂ + ⟪0 - ρ g p.snd, q.snd⟫_ℂ = 0
      rw [SchurOrth.inner_rep π hπ, inv_inv, map_sub, ← (ρ g).inner_map_map, h3, map_sub,
        map_zero] at h4
      exact h4
    rw [key]
    rfl
  obtain ⟨c, hc⟩ := hilbert_schur H G π hπ hirr A hcomm
  have hc0 : c ≠ 0 := by
    rintro rfl
    set p := Γ.starProjection (ι v₀) with hp
    have hp1 : p.fst = 0 := by rw [← hA, hc]; simp
    have hm : WithLp.toLp 2 (v₀, h.toLp _) ∈ Γ := h.coeFn_toLp
    have hpm : WithLp.toLp 2 (p.fst, p.snd) ∈ Γ := Γ.starProjection_apply_mem _
    rw [hp1] at hpm
    have hp2 : p.snd = 0 := huniq 0 _ _ hpm Γ.zero_mem
    have h4 := Submodule.starProjection_inner_eq_zero (K := Γ) (ι v₀) _ hm
    rw [← hp, WithLp.prod_inner_apply] at h4
    change ⟪v₀ - p.fst, v₀⟫_ℂ + ⟪0 - p.snd, h.toLp _⟫_ℂ = 0 at h4
    rw [hp1, hp2] at h4
    simp at h4
    exact hv₀ h4
  have hv : (Γ.starProjection (ι (c⁻¹ • v))).fst = v := by
    rw [← hA, hc]; simp [smul_smul, hc0]
  have hm := mem_coefGraph.1 (Γ.starProjection_apply_mem (ι (c⁻¹ • v)))
  rw [hv] at hm
  exact (Lp.memLp _).ae_eq hm
end GlobalTheory.SqIntRep
