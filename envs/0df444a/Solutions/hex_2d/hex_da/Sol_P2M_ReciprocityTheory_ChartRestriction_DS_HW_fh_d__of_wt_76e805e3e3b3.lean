-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_DS_HW_fh_d__of_wt_76e805e3e3b3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:03:29.63495+00:00
-- url     : https://prove2.me/submissions/4bbfe67e-4280-48c1-80a9-eb74cda29bc4

import Definitions.hex_f5.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHCA
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_a6.hex_08.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHCB
import Theorems.hex_90.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_HW_fh_Jm_allPos
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fa.hex_d0.Thm_ReciprocityTheory_ChartRestriction_DS_HW_kcurve_spec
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
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {k : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (τ : KG (fun _ : Fin k => true) →* unitary (H →L[ℂ] H))
  (dτ : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] (H →L[ℂ] H))
  (hder : ∀ X, inK (fun _ : Fin k => true) X → ∀ γ : ℝ → KG (fun _ : Fin k => true),
    (∀ t : ℝ, toMK (γ t) = NormedSpace.exp ((t : ℂ) • X)) →
      HasDerivAt (fun t => ((τ (γ t) : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) (dτ X) 0)
  (σ : Matrix (Fin k) (Fin k) ℂ → (H →L[ℂ] H))
  (hσ : ∀ g : KG (fun _ : Fin k => true), σ (toMK g) = ((τ g : unitary (H →L[ℂ] H)) : H →L[ℂ] H))
include hder hσ
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution {μ : Fin k → ℝ} {v : H}
    (hv : Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset (fun _ : Fin k => true)) σ μ v) (a : Fin k) :
    dτ (Matrix.single a a 1) v = ((μ a : ℝ) : ℂ) • v := by
  have hJ : Jm (fun _ : Fin k => true) = 1 := fh_Jm_allPos
  have hX : inK (fun _ : Fin k => true) (Complex.I • Matrix.single a a 1) := by
    refine ⟨?_, by rw [hJ, Matrix.mul_one, Matrix.one_mul]⟩
    simp only [inG, hJ, Matrix.mul_one, Matrix.one_mul]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_single, star_one]
    simp [Complex.star_def, Complex.conj_I]
  obtain ⟨-, hγ, -⟩ := kcurve_spec (fun _ : Fin k => true) hX
  have hd1 := hder _ hX _ hγ
  have hd2 : HasDerivAt
      (fun t => ((τ (kcurve (fun _ : Fin k => true) (Complex.I • Matrix.single a a 1) t) :
        unitary (H →L[ℂ] H)) : H →L[ℂ] H) v) (dτ (Complex.I • Matrix.single a a 1) v) 0 :=
    ((ContinuousLinearMap.apply ℂ H v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd1
  let θ : ℝ → Fin k → ℝ := fun t b => if b = a then t else 0
  have hdiag : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • (Complex.I • Matrix.single a a (1 : ℂ))) =
      Matrix.diagonal (fun b => Complex.exp (((θ t b : ℝ) : ℂ) * Complex.I)) := by
    intro t
    have e1 : (t : ℂ) • (Complex.I • Matrix.single a a (1 : ℂ)) =
        Matrix.diagonal (fun b => ((θ t b : ℝ) : ℂ) * Complex.I) := by
      ext i j
      rcases eq_or_ne i j with rfl | hij
      · by_cases hia : i = a
        · subst hia
          simp [θ, Matrix.diagonal_apply, Matrix.single_apply, mul_comm]
        · simp [θ, Matrix.diagonal_apply, Matrix.single_apply, hia, Ne.symm hia]
      · simp [θ, Matrix.diagonal_apply, Matrix.single_apply, hij]
        rintro rfl rfl
        exact absurd rfl hij
    rw [e1, Matrix.exp_diagonal, Pi.exp_def, Complex.exp_eq_exp_ℂ]
  have hval : ∀ t : ℝ, ((τ (kcurve (fun _ : Fin k => true) (Complex.I • Matrix.single a a 1) t) :
      unitary (H →L[ℂ] H)) : H →L[ℂ] H) v = Complex.exp (((μ a * t : ℝ) : ℂ) * Complex.I) • v := by
    intro t
    have hm : Matrix.diagonal (fun b => Complex.exp (((θ t b : ℝ) : ℂ) * Complex.I)) ∈
        Formalism.REAL.Kset (fun _ : Fin k => true) := by
      rw [← hdiag t, ← hγ t]
      exact (kcurve (fun _ : Fin k => true) (Complex.I • Matrix.single a a 1) t).2
    rw [← hσ, hγ t, hdiag t, hv (θ t) hm]
    congr 3
    simp [θ]
  have hd3 : HasDerivAt (fun t : ℝ => Complex.exp (((μ a * t : ℝ) : ℂ) * Complex.I) • v)
      ((Complex.exp (((μ a * 0 : ℝ) : ℂ) * Complex.I) * (((μ a * 1 : ℝ) : ℂ) * Complex.I)) • v) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).const_mul (μ a)).ofReal_comp.mul_const Complex.I).cexp).smul_const v
  have hfun : (fun t => ((τ (kcurve (fun _ : Fin k => true) (Complex.I • Matrix.single a a 1) t) :
      unitary (H →L[ℂ] H)) : H →L[ℂ] H) v) =
      fun t : ℝ => Complex.exp (((μ a * t : ℝ) : ℂ) * Complex.I) • v := funext hval
  rw [hfun] at hd2
  have hu := hd2.unique hd3
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, mul_one] at hu
  rw [map_smul, ContinuousLinearMap.smul_apply, mul_comm, mul_smul] at hu
  exact smul_right_injective H Complex.I_ne_zero hu
end ReciprocityTheory.ChartRestriction.DS.HW
