-- Prove2me | Definitions.hex_e6.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTurn
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTurn
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T21:08:42.739134+00:00
-- url     : https://prove2.me/theorems/e6f3c7c4-7b28-555e-ba2b-bc03142b8da6
-- title:
--   Frames Turn
-- statement:
--   Definitions and structural lemmas for Frames Turn, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesTurn.lean

import Definitions.hex_fc.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesMeas
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_60.hex_ac.Thm_Formalism_MainNotions_S_Pv_Frames_Hpk_ne_dT
import Theorems.hex_4c.hex_94.Thm_Formalism_MainNotions_S_Pv_Frames_conjI_eq_self
import Theorems.hex_35.hex_03.Thm_Formalism_MainNotions_S_Pv_Frames_conjT_tT
import Theorems.hex_8e.hex_d2.Thm_Formalism_MainNotions_S_Pv_Frames_conj_eq_self
import Theorems.hex_d2.hex_60.Thm_Formalism_MainNotions_S_Pv_Frames_dT_mid
import Theorems.hex_e5.hex_d0.Thm_Formalism_MainNotions_S_Pv_Frames_tT_inv
import Theorems.hex_37.hex_69.Thm_Formalism_MainNotions_S_Pv_Frames_tT_mul_tTi
import Theorems.hex_36.hex_53.Thm_Formalism_MainNotions_S_Pv_Frames_tT_unitary
import Theorems.hex_e4.hex_68.Thm_Formalism_MainNotions_S_Pv_Frames_tTi_mul_tT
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
set_option linter.unusedVariables false
noncomputable section
namespace Formalism.MainNotions.S.Pv.Frames
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.FrameBoundFromBesselTorus
variable {k r : ℕ}
theorem blockW_dT (h : Matrix (Fin k) (Fin k) ℂ) (i j : Fin (2 * r + k + 1)) (hne : blockW k r h i j ≠ 0) :
    dT k r i = dT k r j := by
  unfold blockW at hne
  split_ifs at hne with hi hj hij
  · rw [dT_mid i hi.1 hi.2.le, dT_mid j hj.1 hj.2.le]
  · exact absurd rfl hne
  · rw [hij]
  · exact absurd rfl hne
theorem frame_conj_fix {z : Fin (2 * r + k + 1) → ℂ} {g : Mx k r} (hg : IsFrameW k r z g) (h : Matrix (Fin k) (Fin k) ℂ) :
    tT k r * (g * blockW k r h * g⁻¹) * tTi k r = g * blockW k r h * g⁻¹ := by
  unfold IsFrameW at hg
  obtain ⟨hU, hfix, -⟩ := hg
  have hU' : gᴴ * Hpk k r * g = Hpk k r := hU
  have hb1 : ∀ e : Fin (2 * r + k + 1), bvec e e = 1 := fun e => by simp [bvec]
  have hb0 : ∀ e p : Fin (2 * r + k + 1), p ≠ e → bvec e p = 0 := fun e p hp => by
    simp [bvec, Pi.single_apply, hp]
  have hfixv : ∀ e : Fin (2 * r + k + 1), (e.val < r ∨ r + k < e.val) → g *ᵥ bvec e = bvec e := by
    intro e he
    have heL := e.isLt
    rcases he with he | he
    · have hee : e = eI k r ⟨e.val, he⟩ := Fin.ext rfl
      rw [hee]; exact (hfix _).1
    · have ha : 2 * r + k - e.val < r := by omega
      have hee : e = esI k r ⟨2 * r + k - e.val, ha⟩ :=
        Fin.ext (by show e.val = 2 * r + k - (2 * r + k - e.val); omega)
      rw [hee]; exact (hfix _).2
  have hcol : ∀ e : Fin (2 * r + k + 1), (e.val < r ∨ r + k < e.val) → ∀ i, g i e = bvec e i := by
    intro e he i
    have hi := congrFun (hfixv e he) i
    rw [← hi]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single e (fun b _ hb => by rw [hb0 e b hb, mul_zero])
      (fun h => absurd (Finset.mem_univ e) h), hb1, mul_one]
  have hHrow : ∀ q b : Fin (2 * r + k + 1), (q.val < r ∨ r + k < q.val) →
      Hpk k r q b = if q.val + b.val = 2 * r + k then 1 else 0 := by
    intro q b hq
    have := q.isLt
    have := b.isLt
    unfold Hpk
    split_ifs <;> first | rfl | (exfalso; omega)
  have hrow : ∀ i : Fin (2 * r + k + 1), (i.val < r ∨ r + k < i.val) → ∀ j, g i j = bvec i j := by
    intro i hi j
    have hiL := i.isLt
    obtain ⟨q, hqv⟩ : ∃ q : Fin (2 * r + k + 1), q.val = 2 * r + k - i.val := ⟨⟨2 * r + k - i.val, by omega⟩, rfl⟩
    have hqo : q.val < r ∨ r + k < q.val := by omega
    have hE := congrFun (congrFun hU' q) j
    have hgHq : ∀ b, (gᴴ * Hpk k r) q b = Hpk k r q b := by
      intro b
      rw [Matrix.mul_apply, Finset.sum_eq_single q]
      · rw [Matrix.conjTranspose_apply, hcol q hqo q, hb1, star_one, one_mul]
      · intro a _ ha
        rw [Matrix.conjTranspose_apply, hcol q hqo a, hb0 q a ha, star_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ q) h
    rw [Matrix.mul_apply] at hE
    simp only [hgHq] at hE
    rw [Finset.sum_eq_single i] at hE
    · rw [hHrow q i hqo, if_pos (by omega), one_mul] at hE
      rw [hE, hHrow q j hqo]
      by_cases hji : j = i
      · rw [hji, hb1, if_pos (by omega)]
      · rw [hb0 i j hji, if_neg (by intro h; apply hji; ext; omega)]
    · intro b _ hb
      rw [hHrow q b hqo, if_neg (by intro h; apply hb; ext; omega), zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hg_comm : tT k r * g = g * tT k r := by
    ext i j
    simp only [tT, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hi : i.val < r ∨ r + k < i.val
    · rw [hrow i hi j]
      by_cases hij : j = i
      · rw [hij]; ring
      · rw [hb0 i j hij, mul_zero, zero_mul]
    · by_cases hj : j.val < r ∨ r + k < j.val
      · rw [hcol j hj i]
        have hij : i ≠ j := fun h => hi (by rw [h]; exact hj)
        rw [hb0 j i hij, mul_zero, zero_mul]
      · push_neg at hi hj
        rw [dT_mid i hi.1 hi.2, dT_mid j hj.1 hj.2, mul_comm]
  have hB_comm : tT k r * blockW k r h = blockW k r h * tT k r := by
    have h1 : tT k r * blockW k r h * tTi k r = blockW k r h := conj_eq_self (fun i j hne => blockW_dT h i j hne)
    calc tT k r * blockW k r h = tT k r * blockW k r h * tTi k r * tT k r := by
          rw [Matrix.mul_assoc _ (tTi k r), tTi_mul_tT, Matrix.mul_one]
      _ = blockW k r h * tT k r := by rw [h1]
  have hginv_comm : tT k r * g⁻¹ = g⁻¹ * tT k r := by
    by_cases hdet : IsUnit g.det
    · calc tT k r * g⁻¹ = g⁻¹ * g * tT k r * g⁻¹ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
        _ = g⁻¹ * (tT k r * g) * g⁻¹ := by rw [hg_comm]; simp only [Matrix.mul_assoc]
        _ = g⁻¹ * tT k r := by simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    · rw [Matrix.nonsing_inv_apply_not_isUnit g hdet, Matrix.mul_zero, Matrix.zero_mul]
  have hL : tT k r * (g * blockW k r h * g⁻¹) = g * blockW k r h * g⁻¹ * tT k r := by
    calc tT k r * (g * blockW k r h * g⁻¹) = (tT k r * g) * blockW k r h * g⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = g * (tT k r * blockW k r h) * g⁻¹ := by rw [hg_comm]; simp only [Matrix.mul_assoc]
      _ = g * blockW k r h * (tT k r * g⁻¹) := by rw [hB_comm]; simp only [Matrix.mul_assoc]
      _ = g * blockW k r h * g⁻¹ * tT k r := by rw [hginv_comm]; simp only [Matrix.mul_assoc]
  rw [hL]
  simp only [Matrix.mul_assoc, tT_mul_tTi, Matrix.mul_one]
theorem turn_hσ (L : LocBessel k r) : IsDSHpk k r L.ε L.lam (fun x => L.σ (tT k r * x * tTi k r)) := by
  have h0 := L.hσ
  unfold IsDSHpk at h0 ⊢
  obtain ⟨P, hP, hD⟩ := h0
  unfold IsCayleyU at hP
  obtain ⟨hC, hU⟩ := hP
  unfold IsCayley at hC
  have hfun : (fun g => (fun x => L.σ (tT k r * x * tTi k r)) ((P * tT k r)⁻¹ * g * (P * tT k r))) =
      fun g => L.σ (P⁻¹ * g * P) := by
    funext g
    simp only [Matrix.mul_inv_rev, tT_inv]
    congr 1
    simp only [← Matrix.mul_assoc, tT_mul_tTi, Matrix.one_mul]
    simp only [Matrix.mul_assoc, tT_mul_tTi, Matrix.mul_one]
  refine ⟨P * tT k r, ?_, by rw [hfun]; exact hD⟩
  unfold IsCayleyU IsCayley
  refine ⟨⟨hC.1.mul ((Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse (tT_mul_tTi k r))), ?_⟩,
    Submonoid.mul_mem _ hU (tT_unitary k r)⟩
  rw [Matrix.conjTranspose_mul, conjT_tT]
  calc tTi k r * Pᴴ * Formalism.REAL.Jm L.ε * (P * tT k r) = tTi k r * (Pᴴ * Formalism.REAL.Jm L.ε * P) * tT k r := by
        simp only [Matrix.mul_assoc]
    _ = Hpk k r := by rw [hC.2]; exact conjI_eq_self (fun i j h => Hpk_ne_dT i j h)
theorem turn_hπ (L : LocBessel k r) : IsHCTypeW k r L.z L.u (fun x => L.π (tT k r * x * tTi k r)) := by
  have h0 := L.hπ
  unfold IsHCTypeW at h0 ⊢
  obtain ⟨g, hg, hH⟩ := h0
  exact ⟨g, hg, by simpa only [frame_conj_fix hg] using hH⟩
theorem turn_hπ' (L : LocBessel k r) : IsHCTypeW k r L.z' L.u' (fun x => L.π' (tT k r * x * tTi k r)) := by
  have h0 := L.hπ'
  unfold IsHCTypeW at h0 ⊢
  obtain ⟨g, hg, hH⟩ := h0
  exact ⟨g, hg, by simpa only [frame_conj_fix hg] using hH⟩
abbrev turnL (L : LocBessel k r) (ka : ℝ) : LocBessel k r where
  ε := L.ε
  lam := L.lam
  hlam := L.hlam
  z := L.z
  z' := L.z'
  hz := L.hz
  hz' := L.hz'
  u := L.u
  u' := L.u'
  Hs := L.Hs
  σ := fun x => L.σ (tT k r * x * tTi k r)
  hσ := turn_hσ L
  Wp := L.Wp
  π := fun x => L.π (tT k r * x * tTi k r)
  hπ := turn_hπ L
  Wq := L.Wq
  π' := fun x => L.π' (tT k r * x * tTi k r)
  hπ' := turn_hπ' L
  c := cOfDpsi (ka : ℂ)
  μW := L.μW
  μW' := L.μW'
  hμW := L.hμW
  hμW' := L.hμW'
  κN := L.κN
abbrev turnF (L : LocBessel k r) (ka : ℝ) (f : Mx k r → (L.Wq →L[ℂ] L.Wp)) :
    Mx k r → ((turnL L ka).Wq →L[ℂ] (turnL L ka).Wp) :=
  fun x => f (tT k r * x * tTi k r)
end Formalism.MainNotions.S.Pv.Frames
end


