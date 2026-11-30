-- Prove2me | solution 1 for PI.AmpRootHaarW.rstab_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:40:46.444964+00:00
-- url     : https://prove2.me/submissions/8c21726b-95b9-47f0-8524-0bb79e053bc2

import Definitions.hex_a4.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_NegOnePowMulSelf
import Definitions.hex_f2.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_ContinuousRootCoords
import Definitions.hex_78.hex_a5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_ReverseCauchySchwarzHolds
import Definitions.hex_b7.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_MatEqZeroOfSpan
import Theorems.hex_9f.hex_0d.Thm_PI_AmpRootHaarW_zhat_mulVec_inj
import Theorems.hex_27.hex_c8.Thm_PI_AmpRootHaarW_rstab_fix
import Theorems.hex_d3.hex_45.Thm_PI_AmpRootHaarW_gramM_eq
import Theorems.hex_68.hex_58.Thm_PI_AmpRootHaarW_perp_esI
import Theorems.hex_b9.hex_86.Thm_PI_AmpRootHaarW_mat_eq_zero_of_span
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_66.hex_9c.Thm_PI_AmpRootCommon_flagMat_diag
import Theorems.hex_ba.hex_93.Thm_PI_AmpRootCommon_flagMat_upper
import Theorems.hex_5c.hex_32.Thm_PI_AmpRootCommon_flag_rel
import Theorems.hex_36.hex_c0.Thm_PI_AmpRootCommon_mul_Fm
import Theorems.hex_bc.hex_98.Thm_PI_AmpRootCommon_uh_mul_inv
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
open Matrix
noncomputable section
open PI PI.AmpRootHaarW
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon PI.AmpRootJacW
variable {k r : ℕ}
namespace PI.AmpRootHaarW
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hz' : inWb k r z')
    {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hg : g ∈ UH (Hpk k r))
    {p : Point ℂ (r + 1)} (hP : ZhatO k r z z' g = ptMat p) (hdet : (gramM k r z z' g).det ≠ 0)
    {a b : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (ha : a ∈ RStab k r g) (hb : b ∈ RStab k r g)
    (hab : flagMat k r z a = flagMat k r z b) : a = b := by
  have hx : g⁻¹ * a * g ∈ Nset k r := ha.2
  have hy : g⁻¹ * b * g ∈ Nset k r := hb.2
  have hra := flag_rel hz hz' hg ha
  have hrb := flag_rel hz hz' hg hb
  rw [hab] at hra
  have hUd : IsUnit (flagMat k r z b)ᴴ.det := by
    rw [Matrix.det_conjTranspose, Matrix.det_of_upperTriangular (flagMat_upper hb.1),
      Finset.prod_eq_one fun i _ => flagMat_diag hb.1 i, star_one]
    exact isUnit_one
  have hZ : Zhat k r z z' g * (flagMat k r z' (g⁻¹ * a * g) - flagMat k r z' (g⁻¹ * b * g)) = 0 := by
    have e : (flagMat k r z b)ᴴ * (Zhat k r z z' g *
        (flagMat k r z' (g⁻¹ * a * g) - flagMat k r z' (g⁻¹ * b * g))) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hra, hrb, sub_self]
    have e2 := congrArg (fun M => ((flagMat k r z b)ᴴ)⁻¹ * M) e
    simp only [Matrix.mul_zero] at e2
    rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hUd, Matrix.one_mul] at e2
  have hM : flagMat k r z' (g⁻¹ * a * g) - flagMat k r z' (g⁻¹ * b * g) = 0 := by
    ext i c
    have hcol : (fun l => (flagMat k r z' (g⁻¹ * a * g) - flagMat k r z' (g⁻¹ * b * g)) l c) = 0 := by
      apply zhat_mulVec_inj hP
      funext m
      have := congrFun (congrFun hZ m) c
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    exact congrFun hcol i
  have hfl' := sub_eq_zero.mp hM
  have hcols : ∀ j, a *ᵥ gramVec k r z z' g j = b *ᵥ gramVec k r z z' g j := by
    intro j
    rcases j with c | c
    · have hA := mul_Fm hz ha.1
      have hB := mul_Fm hz hb.1
      have hAB : a * Fm k r z = b * Fm k r z := by rw [hA, hB, hab]
      funext m
      have := congrFun (congrFun hAB m) c
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fm, gramVec] using this
    · have hA := mul_Fm hz' hx
      have hB := mul_Fm hz' hy
      have hAB : (g⁻¹ * a * g) * Fm k r z' = (g⁻¹ * b * g) * Fm k r z' := by rw [hA, hB, hfl']
      have hgg : g * g⁻¹ = 1 := uh_mul_inv hg
      have key : ∀ e : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ,
          e *ᵥ (g *ᵥ fvec k r z' c) = g *ᵥ ((g⁻¹ * e * g) *ᵥ fvec k r z' c) := by
        intro e
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hgg,
          Matrix.one_mul]
      show a *ᵥ (g *ᵥ fvec k r z' c) = b *ᵥ (g *ᵥ fvec k r z' c)
      rw [key a, key b]
      congr 1
      funext m
      have := congrFun (congrFun hAB m) c
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fm] using this
  have hd1 : (a - b) * GV k r z z' g = 0 := by
    ext m j
    have := congrFun (hcols j) m
    simp only [Matrix.mul_apply, Matrix.sub_apply, GV, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
      Matrix.zero_apply]
    simp only [Matrix.mulVec, dotProduct] at this
    rw [this, sub_self]
  have hd2 : ∀ v, (GV k r z z' g)ᴴ *ᵥ (Hpk k r *ᵥ v) = 0 → (a - b) *ᵥ v = 0 := by
    intro v hv
    obtain ⟨h1, h2⟩ := perp_esI hg hv
    rw [Matrix.sub_mulVec, rstab_fix hz hg hP ha h1 h2, rstab_fix hz hg hP hb h1 h2, sub_self]
  have hdet' : IsUnit ((GV k r z z' g)ᴴ * (Hpk k r * GV k r z z' g)).det := by
    rw [← gramM_eq]
    exact isUnit_iff_ne_zero.mpr hdet
  exact sub_eq_zero.mp (mat_eq_zero_of_span (Hpk k r) (GV k r z z' g) hdet' (a - b) hd1 hd2)
end PI.AmpRootHaarW
