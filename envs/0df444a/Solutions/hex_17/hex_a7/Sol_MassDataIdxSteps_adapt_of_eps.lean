-- Prove2me | solution 1 for MassDataIdxSteps.adapt_of_eps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:35:29.867134+00:00
-- url     : https://prove2.me/submissions/774047ad-062e-4a2a-b3a4-b29b752b4caa

import Definitions.hex_23.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_PsiVIteOne
import Definitions.hex_9a.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteAdelicComparison_AdelicLatticeToLocalLattices
import Definitions.hex_6f.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MatRMulMatC
import Theorems.hex_43.hex_0c.Thm_MassDataIdxSteps_colV_lat
import Theorems.hex_12.hex_b9.Thm_MassDataIdxSteps_rowV_lat
import Theorems.hex_d0.hex_af.Thm_MassDataIdxSteps_sgnV_int
import Theorems.hex_f5.hex_0d.Thm_MassDataIdxSteps_sgnV_sq
import Theorems.hex_64.hex_ad.Thm_MassDataIdxSteps_matR_mul_matC
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e4.hex_a0.Thm_MassDataIdxSteps_firstCoords_mul_GL
import Theorems.hex_2e.hex_d9.Thm_MassDataIdxSteps_latBasis_mulGL
import Theorems.hex_db.hex_ab.Thm_MassDataIdxSteps_latCrd_of
import Theorems.hex_d4.hex_a7.Thm_MassDataIdxSteps_rc_cong
import Theorems.hex_d7.hex_16.Thm_MassDataIdxSteps_secondCoords_mul_GL
import Theorems.hex_68.hex_2a.Thm_PIW_MassDataColumns_secondProj_weight_vector_zero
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


section
noncomputable section
namespace MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxRed MassDataIdxSpl Matrix
  MassDataIdxFrA MassDataIdxAdA
open scoped TensorProduct
section Loc
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
  (Q : GL (IdxD D) (FpX X p))
private theorem isUnit_of_mul_eq_one_add_smul_maximalIdeal {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [CommRing A]
    [IsLocalRing A] (g : A) (hg : g ∈ IsLocalRing.maximalIdeal A) (R C Z : Matrix ι ι A)
    (h : R * C = 1 + g • Z) : IsUnit C := by
  have hm : (R * C).map (IsLocalRing.residue A) = 1 := by
    rw [h]
    ext i j
    have h0 : IsLocalRing.residue A g = 0 := (IsLocalRing.residue_eq_zero_iff g).mpr hg
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, h0,
      zero_mul, add_zero, Matrix.one_apply]
    split_ifs <;> simp
  have h1 : IsUnit (R * C).det := by
    apply IsUnit.of_map (IsLocalRing.residue A)
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hm, Matrix.det_one]
    exact isUnit_one
  rw [Matrix.det_mul] at h1
  exact (Matrix.isUnit_iff_isUnit_det C).mpr (isUnit_of_mul_isUnit_right h1)
end Loc
end MassDataIdxSteps
end
end

set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxRed MassDataIdxSpl Matrix
  MassDataIdxFrA MassDataIdxAdA
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
  (Q : GL (IdxD D) (FpX X p))
set_option maxHeartbeats 800000
namespace MassDataIdxSteps
theorem _root_.solution (hθ : IsSplitEquiv X p θ) (hε : θ (epsP X p) = (1, 0)) (hL : LatBasis X p θ (reindex₂ X p Q)) :
    ∃ Q' : GL (IdxD D) (FpX X p), LatBasis X p θ (reindex₂ X p Q') ∧ AdaptA X p θ Q' := by
  classical
  have hgA : ((gA X p : OvA X p) : FpX X p) = ((gOf p : ℕ) : FpX X p) := map_natCast (OvA X p).subtype _
  have hT : Formalism.L2.SG.TypedSets.IsTyped X.B.I.F (D.host.g 0) (D.host.g 1) p.1 := by
    have h := p.2
    unfold Formalism.L2.SG.TypedSets.typSet at h
    split_ifs at h with hf
    · exact hf.mem_toFinset.mp h
    · simp at h
  unfold Formalism.L2.SG.TypedSets.IsTyped at hT
  have hmem : ((gOf p : ℕ) : 𝓞 X.B.I.F) ∈ p.1.asIdeal := by
    unfold Formalism.L2.SG.TypedSets.gOf
    split_ifs with h0
    · exact h0
    · exact hT.resolve_left h0
  have hlt : Valued.v ((gOf p : ℕ) : FpX X p) < 1 := by
    have h2 : ((gOf p : ℕ) : FpX X p) = (((gOf p : ℕ) : X.B.I.F) : FpX X p) := by
      first
        | exact (map_natCast (algebraMap X.B.I.F (FpX X p)) _).symm
        | exact (map_natCast (IsDedekindDomain.HeightOneSpectrum.coeRingHom p.1) _).symm
        | (norm_cast; done)
        | (simp; done)
    rw [h2, IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
      ← map_natCast (algebraMap (𝓞 X.B.I.F) X.B.I.F),
      IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hmem
  have hg : (gA X p : OvA X p) ∈ IsLocalRing.maximalIdeal (OvA X p) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    have hv1 : Valued.v (((u⁻¹ : (OvA X p)ˣ) : OvA X p) : FpX X p) ≤ 1 := ((u⁻¹ : (OvA X p)ˣ) : OvA X p).2
    have hmul : ((gOf p : ℕ) : FpX X p) * (((u⁻¹ : (OvA X p)ˣ) : OvA X p) : FpX X p) = 1 := by
      rw [← hgA, ← hu]
      exact congrArg Subtype.val u.mul_inv
    have h3 := congrArg Valued.v hmul
    rw [map_mul, map_one] at h3
    have h4 := (mul_le_of_le_one_right' hv1).trans_lt hlt
    rw [h3] at h4
    exact lt_irrefl _ h4
  have hC : ∀ i t, matC X p θ Q i t ∈ OvA X p := fun i t =>
    ((latCrd_of (X := X) (p := p) (θ := θ) (Q := Q) hL _).mp (colV_lat X p t)).1 i
  have hR : ∀ s i, matR X p θ Q s i ∈ OvA X p := fun s i =>
    mul_mem (sgnV_int X p s) (((latCrd_of (X := X) (p := p) (θ := θ) (Q := Q) hL _).mp (rowV_lat X p s)).2 i)
  choose zf hz using fun s t => rc_cong (X := X) (p := p) (θ := θ) (Q := Q) hθ hε hL s t
  let Ci : Matrix (IdxD D) (IdxD D) (OvA X p) := fun i t => ⟨matC X p θ Q i t, hC i t⟩
  let Ri : Matrix (IdxD D) (IdxD D) (OvA X p) := fun s i => ⟨matR X p θ Q s i, hR s i⟩
  let Zi : Matrix (IdxD D) (IdxD D) (OvA X p) := fun s t => zf s t
  have eR : Ri.map (OvA X p).subtype = matR X p θ Q := by ext; rfl
  have eC : Ci.map (OvA X p).subtype = matC X p θ Q := by ext; rfl
  have hRC : Ri * Ci = 1 + (gA X p) • Zi := by
    apply Matrix.map_injective (f := (OvA X p).subtype) (fun a b hab => Subtype.ext hab)
    show (Ri * Ci).map (OvA X p).subtype = (1 + gA X p • Zi).map (OvA X p).subtype
    rw [Matrix.map_mul, eR, eC]
    have hgA' : (OvA X p).subtype (gA X p) = ((gOf p : ℕ) : FpX X p) := hgA
    refine Matrix.ext fun s t => ?_
    rw [(matR_mul_matC X p θ Q s t).trans (hz s t)]
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul,
      Matrix.one_apply, hgA']
    split_ifs <;> simp [Zi]
  have hU : IsUnit Ci := isUnit_of_mul_eq_one_add_smul_maximalIdeal (gA X p) hg Ri Ci Zi hRC
  let c : GL (IdxD D) (OvA X p) := hU.unit
  have hcC : ((glK (OvA X p) c : GL (IdxD D) (FpX X p)) : Matrix (IdxD D) (IdxD D) (FpX X p)) =
      matC X p θ Q := eC
  have hcol : ∀ t, crd1 X p θ (Q * glK (OvA X p) c) (PI.FinKW.vecV X.B.I p.1 (colV X t)) = Pi.single t 1 := by
    intro t
    rw [firstCoords_mul_GL (X := X) (p := p) (θ := θ) (Q := Q)]
    have e : crd1 X p θ Q (PI.FinKW.vecV X.B.I p.1 (colV X t)) =
        ((glK (OvA X p) c : GL (IdxD D) (FpX X p)) : Matrix (IdxD D) (IdxD D) (FpX X p)) *ᵥ Pi.single t 1 := by
      rw [hcC]
      funext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, matC]
    rw [e, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  have hrow : ∀ s t, crd2 X p θ (Q * glK (OvA X p) c) (PI.FinKW.vecV X.B.I p.1 (rowV X s)) t =
      sgnV X p s * ((1 : Matrix (IdxD D) (IdxD D) (FpX X p)) s t + ((gOf p : ℕ) : FpX X p) * (zf s t : FpX X p)) := by
    intro s t
    rw [secondCoords_mul_GL (X := X) (p := p) (θ := θ) (Q := Q), hcC, ← hz s t, ← mul_assoc, sgnV_sq X p s, one_mul]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, matC]
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine ⟨Q * glK (OvA X p) c, latBasis_mulGL (X := X) (p := p) (θ := θ) (Q := Q) hL c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    exact ⟨0, fun _ => zero_mem _, by rw [show X.e0 a = colV X (Sum.inl a) from rfl, hcol]; simp⟩
  · exact ⟨0, fun _ => zero_mem _, by
      rw [show X.z0 = colV X zI from rfl, hcol]; simp⟩
  · intro i
    exact ⟨0, fun _ => zero_mem _, by
      rw [show X.bw i = colV X (wI i) from rfl, hcol]; simp⟩
  · intro a
    have hs : X.e0 a = rowV X (Sum.inr (Sum.inr (Fin.rev a)) : IdxD D) := by simp [rowV]
    refine ⟨fun t => zf (Sum.inr (Sum.inr (Fin.rev a))) t, fun t => (zf _ t).2, ?_⟩
    funext t
    rw [hs, hrow]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hgA, Matrix.one_apply, Pi.single_apply, sgnV]
    by_cases h : (Sum.inr (Sum.inr (Fin.rev a)) : IdxD D) = t
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h)]; ring
  · have hs : X.z0 = rowV X zI := rfl
    refine ⟨fun t => -(zf zI t : FpX X p), fun t => neg_mem (zf zI t).2, ?_⟩
    funext t
    rw [hs, hrow]
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hgA, Matrix.one_apply, Pi.single_apply]
    have : sgnV X p zI = -1 := rfl
    rw [this]
    by_cases h : zI = t
    · subst h; simp; ring
    · rw [if_neg h, if_neg (Ne.symm h)]; ring
  · intro i
    exact PIW.MassDataColumns.secondProj_weight_vector_zero (X := X) (p := p) (θ := θ) hε i
end MassDataIdxSteps
