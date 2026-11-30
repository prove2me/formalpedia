-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo.conj_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:30:44.105802+00:00
-- url     : https://prove2.me/submissions/25990ec0-0567-487e-8972-e2cf3561bc12

import Definitions.hex_90.hex_c8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_EquivariantL2Space
import Definitions.hex_61.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_UniqueU
import Definitions.hex_a4.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NChart
import Definitions.hex_57.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_IsCompactUnitaryMat
import Definitions.hex_2e.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportGeo
import Theorems.hex_af.hex_ea.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_uh_det
import Theorems.hex_6c.hex_c7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_uh_mul
import Theorems.hex_22.hex_7b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_uh_inv
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_inv_mulVec
import Theorems.hex_83.hex_e3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_fix_iff
import Theorems.hex_66.hex_07.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_colStd_iff
import Theorems.hex_9a.hex_c0.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_ColStd_inv
import Theorems.hex_98.hex_cb.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_ColStd_mul
import Theorems.hex_8c.hex_eb.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_ColStd_midM
import Theorems.hex_f8.hex_a1.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_MidM_mul
import Theorems.hex_9a.hex_46.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_midM_blockW
import Theorems.hex_74.hex_32.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_witt
import Theorems.hex_af.hex_a7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_MidM_lev0
import Theorems.hex_72.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_conj_mem_N
import Theorems.hex_6c.hex_59.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_herm_eq_Tz
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_f5.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_mul
import Theorems.hex_6e.hex_fd.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_mul
import Theorems.hex_b8.hex_73.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Hpk_apply
import Theorems.hex_03.hex_55.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_N_IsShear_inv
import Theorems.hex_95.hex_fe.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_flipB_val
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
open Matrix Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo
open Formalism.QuantumDeterminants ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.N
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo
theorem _root_.solution {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {c c' : Fin r → ℂ}
    (hz : inWb k r z) (hT : 0 < Tz k r z) (hc : ∀ a, c a ≠ 0)
    (hz' : inWb k r z') (hT' : 0 < Tz k r z') (hc' : ∀ a, c' a ≠ 0) :
    ∃ a : Mat k r, a ∈ UH (Hpk k r) ∧ IsUnit a.det ∧
      (∀ h, h ∈ UWset k r z ↔ a * h * a⁻¹ ∈ UWset k r z') ∧
      (∀ m, m ∈ Nset k r ↔ a * m * a⁻¹ ∈ Nset k r) ∧
      (∀ m ∈ Nset k r, Formalism.MainNotions.S.psiGen k r z' c' (a * m * a⁻¹) = Formalism.MainNotions.S.psiGen k r z c m) ∧
      (∀ g, Formalism.MainNotions.S.IsFrameW k r z g → ∃ g', Formalism.MainNotions.S.IsFrameW k r z' g' ∧
        ∀ h, a * (g * Formalism.MainNotions.S.blockW k r h * g⁻¹) * a⁻¹ = g' * Formalism.MainNotions.S.blockW k r h * g'⁻¹) := by
  set s : ℂ := ((Real.sqrt (Tz k r z) / Real.sqrt (Tz k r z') : ℝ) : ℂ) with hs
  have q1 := Real.sqrt_pos.mpr hT
  have q2 := Real.sqrt_pos.mpr hT'
  have hs0 : s ≠ 0 := by rw [hs]; exact_mod_cast (div_pos q1 q2).ne'
  obtain ⟨b, hb, hbc, hbz⟩ := witt (x := z) (y := s • z') hz (fun i hi => by simp [hz' i hi])
    (by
      have e : herm (Hpk k r) (s • z') (s • z') = s * s * herm (Hpk k r) z' z' := by
        simp only [herm, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, hs, Complex.star_def, Complex.conj_ofReal]; ring
      rw [e, herm_eq_Tz, herm_eq_Tz, hs]
      have : Real.sqrt (Tz k r z) / Real.sqrt (Tz k r z') *
          (Real.sqrt (Tz k r z) / Real.sqrt (Tz k r z')) * Tz k r z' = Tz k r z := by
        rw [div_mul_div_comm, Real.mul_self_sqrt hT.le, Real.mul_self_sqrt hT'.le]; field_simp
      rw [mul_neg]; exact_mod_cast congrArg Neg.neg this.symm)
    (by rw [herm_eq_Tz]; exact neg_ne_zero.mpr (by exact_mod_cast hT.ne'))
  let δ : ℕ → ℂ := fun p => s * ∏ j ∈ univ.filter (fun j : Fin r => p ≤ j.val), c j / c' j
  have hδ0 : ∀ p, δ p ≠ 0 := fun p =>
    mul_ne_zero hs0 (prod_ne_zero_iff.mpr fun j _ => div_ne_zero (hc j) (hc' j))
  have hδ : ∀ p : Fin r, δ p.val = δ (p.val + 1) * (c p / c' p) := fun p => by
    have : univ.filter (fun j : Fin r => p.val ≤ j.val) =
        insert p (univ.filter fun j : Fin r => p.val + 1 ≤ j.val) := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    simp only [δ]
    rw [this, prod_insert (by simp)]; ring
  have hδr : ∀ p : Fin r, ¬ p.val + 1 < r → δ (p.val + 1) = s := fun p h => by
    simp only [δ]
    rw [filter_eq_empty_iff.mpr (fun j _ => by have := j.isLt; omega), prod_empty, mul_one]
  let dv : Fin (2 * r + k + 1) → ℂ := fun i =>
    if i.val < r then δ i.val else if r + k < i.val then (star (δ (2 * r + k - i.val)))⁻¹ else 1
  have hdv0 : ∀ i, dv i ≠ 0 := fun i => by
    simp only [dv]; split_ifs
    · exact hδ0 _
    · exact inv_ne_zero (star_ne_zero.mpr (hδ0 _))
    · exact one_ne_zero
  have hdmid : ∀ i, ¬ Out k r i → dv i = 1 := fun i hi => by
    unfold Out at hi; simp only [dv]; rw [if_neg (by omega), if_neg (by omega)]
  set d : Mat k r := diagonal dv with hd
  have hdU : d ∈ UH (Hpk k r) := by
    show dᴴ * Hpk k r * d = Hpk k r
    ext i j
    rw [hd, diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul, Hpk_apply]
    split_ifs with h
    · subst h
      have hi := i.isLt
      have : star (dv i) * dv (flipB k r i) = 1 := by
        simp only [dv, flipB_val]
        split_ifs <;> first
          | omega
          | (rw [show 2 * r + k - (2 * r + k - i.val) = i.val by omega]
             exact mul_inv_cancel₀ (star_ne_zero.mpr (hδ0 _)))
          | (rw [star_inv₀, star_star]; exact inv_mul_cancel₀ (hδ0 _))
          | simp
      rw [Pi.star_apply]; linear_combination sgnB k r i * this
    · simp
  have hdi : d⁻¹ = diagonal fun i => (dv i)⁻¹ := Matrix.inv_eq_left_inv (by
    rw [hd, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact inv_mul_cancel₀ (hdv0 i))
  have hbM := hbc.midM hb
  have hbiM := (hbc.inv hb).midM (uh_inv hb)
  have haU : d * b ∈ UH (Hpk k r) := uh_mul hdU hb
  have had := uh_det haU
  have hai : (d * b)⁻¹ = b⁻¹ * d⁻¹ := Matrix.mul_inv_rev d b
  have hcol : ∀ j, Out k r j → (d * b) *ᵥ bvec j = dv j • bvec j := fun j hj => by
    rw [← Matrix.mulVec_mulVec, hbc j hj, hd]
    funext i; by_cases h : i = j <;> simp [bvec, Matrix.mulVec_diagonal, h]
  have haz : (d * b) *ᵥ z = s • z' := by
    rw [← Matrix.mulVec_mulVec, hbz, hd]
    funext i
    rw [Matrix.mulVec_diagonal]
    by_cases hi : Out k r i
    · simp [hz' i hi]
    · rw [hdmid i hi, one_mul]
  have l1 : Lev0 (d * b) := fun i j h => by rw [hd, Matrix.diagonal_mul, hbM.lev0 i j h, mul_zero]
  have l2 : Lev0 (d * b)⁻¹ := fun i j h => by
    rw [hai, hdi, Matrix.mul_diagonal, hbiM.lev0 i j h, zero_mul]
  have hback : ∀ X : Mat k r, (d * b)⁻¹ * (d * b * X * (d * b)⁻¹) * (d * b)⁻¹⁻¹ = X := fun X => by
    rw [Matrix.nonsing_inv_nonsing_inv _ had]
    simp only [Matrix.mul_assoc (d * b), Matrix.nonsing_inv_mul_cancel_left _ _ had]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ had, Matrix.mul_one]
  refine ⟨d * b, haU, had, fun h => ?_, fun m => ⟨conj_mem_N haU l1 l2, fun hm => ?_⟩,
    fun m _ => ?_, fun g hg => ?_⟩
  · have hfix : ColStd h ↔ ColStd (d * b * h * (d * b)⁻¹) :=
      forall_congr' fun j => imp_congr_right fun hj => fix_iff had (hdv0 j) (hcol j hj) h
    show (h ∈ UH _ ∧ _ ∧ _) ↔ (_ ∈ UH _ ∧ _ ∧ _)
    rw [← colStd_iff, ← colStd_iff, ← hfix, ← fix_iff had hs0 haz h]
    refine and_congr_left fun _ => ⟨fun hh => uh_mul (uh_mul haU hh) (uh_inv haU), fun hh => ?_⟩
    rw [← hback h]
    exact uh_mul (uh_mul (uh_inv haU) hh) (uh_inv (uh_inv haU))
  · rw [← hback m]
    exact conj_mem_N (uh_inv haU) l2 (by rwa [Matrix.nonsing_inv_nonsing_inv _ had]) hm
  · have hrow : ∀ (p : Fin r) (v : Fin (2 * r + k + 1) → ℂ),
        ((d * b) *ᵥ v) (eI k r p) = δ p.val * v (eI k r p) := fun p v => by
      have ho : Out k r (eI k r p) := Or.inl p.isLt
      rw [← Matrix.mulVec_mulVec, hd, Matrix.mulVec_diagonal]
      simp only [Matrix.mulVec, dotProduct, fun j => hbM (eI k r p) j (Or.inl ho), ite_mul, one_mul,
        zero_mul, sum_ite_eq, mem_univ, if_true]
      simp [dv, eI]
    unfold Formalism.MainNotions.S.psiGen
    congr 4
    refine sum_congr rfl fun p _ => ?_
    have hcp := hc' p
    unfold Formalism.MainNotions.S.ellA
    split_ifs with h
    · have ho : Out k r (eI k r ⟨p.val + 1, h⟩) := Or.inl h
      have e1 : ∀ X : Mat k r, X (eI k r p) (eI k r ⟨p.val + 1, h⟩) =
          (X *ᵥ bvec (eI k r ⟨p.val + 1, h⟩)) (eI k r p) := fun X => by simp [bvec]
      have e2 : dv (eI k r ⟨p.val + 1, h⟩) = δ (p.val + 1) := by simp [dv, eI, h]
      rw [e1 (d * b * m * (d * b)⁻¹), e1 m, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        inv_mulVec had (hdv0 _) (hcol _ ho), Matrix.mulVec_smul, hrow, e2, hδ p]
      have := hδ0 (p.val + 1)
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, inv_mulVec had hs0 haz,
        Matrix.mulVec_smul, hrow, hδ p, hδr p h]
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp
  · obtain ⟨hgU, hgc, hgz⟩ := hg
    rw [← colStd_iff] at hgc
    refine ⟨b * g, ⟨uh_mul hb hgU, (colStd_iff _).mp (hbc.mul hgc), ?_⟩, fun h => ?_⟩
    · have e : ((Real.sqrt (Tz k r z') : ℝ) : ℂ) = s⁻¹ * ((Real.sqrt (Tz k r z) : ℝ) : ℂ) := by
        rw [hs]; push_cast
        have : ((Real.sqrt (Tz k r z) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast q1.ne'
        field_simp
      rw [e, ← smul_smul, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, hgz, hbz, smul_smul,
        inv_mul_cancel₀ hs0, one_smul]
    · set Y := b * (g * Formalism.MainNotions.S.blockW k r h * g⁻¹) * b⁻¹ with hY
      have hYM : MidM Y := (hbM.mul (((hgc.midM hgU).mul (midM_blockW h)).mul
        ((hgc.inv hgU).midM (uh_inv hgU)))).mul hbiM
      have hcomm : d * Y = Y * d := by
        ext i j
        rw [hd, Matrix.diagonal_mul, Matrix.mul_diagonal]
        by_cases ho : Out k r i ∨ Out k r j
        · rw [hYM i j ho]; split_ifs with e
          · rw [e, mul_comm]
          · simp
        · rw [hdmid i (fun h => ho (Or.inl h)), hdmid j (fun h => ho (Or.inr h)), mul_comm]
      calc d * b * (g * Formalism.MainNotions.S.blockW k r h * g⁻¹) * (d * b)⁻¹ = d * Y * d⁻¹ := by
            rw [hai, hY]; simp only [Matrix.mul_assoc]
        _ = Y := by rw [hcomm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (uh_det hdU), Matrix.mul_one]
        _ = _ := by rw [hY, Matrix.mul_inv_rev]; simp only [Matrix.mul_assoc]
end ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo
