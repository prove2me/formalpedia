-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLC.om_complete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:05:39.804539+00:00
-- url     : https://prove2.me/submissions/22f7c032-b4a1-4684-8621-169df46d4a6b

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_f1.hex_5f.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_BlockMinorAbsoluteOfExplicit
import Definitions.hex_f0.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HomogeneityNaturalDegree
import Definitions.hex_3f.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WCellMemOmPlus
import Definitions.hex_f0.hex_bf.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_BFCell
import Definitions.hex_54.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OmpCofLPd
import Definitions.hex_a5.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvMulVecOfFixedVector
import Theorems.hex_ce.hex_98.Thm_Formalism_FourierDecayAlt_P_TLC_om_herm_smul
import Theorems.hex_7b.hex_72.Thm_Formalism_FourierDecayAlt_P_TLC_om_herm_sum
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_b1.hex_67.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_hzz
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_c8.hex_ad.Thm_Formalism_QuantumDeterminants_hpkFacts
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val


section
namespace Formalism.FourierDecayAlt.P.TLC
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TL
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
private lemma herm_swap_eq_zero_of_eq_zero (v w : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) w v = conj (herm (Hpk k r) v w) := by
  have hH : (Hpk k r)ᴴ = Hpk k r := (hpkFacts k r).1
  unfold herm
  rw [← Complex.star_def, ← star_dotProduct_star, star_star, Matrix.star_mulVec, hH,
    ← Matrix.dotProduct_mulVec]
end
end Formalism.FourierDecayAlt.P.TLC
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.P.TLC
end Formalism.FourierDecayAlt.P
end

set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLC
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TL
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLC
theorem _root_.solution {z' : Fin (2 * r + k + 1) → ℂ} (hz' : inWb k r z') (hT' : 0 < Tz k r z')
    {B0 : Fin k → Fin (2 * r + k + 1) → ℂ} (hB : Q.IsFrameOf k r [z'] B0) {v : Fin (2 * r + k + 1) → ℂ}
    (hv : inWb k r v) (hvz : herm (Hpk k r) v z' = 0) : ∑ j, herm (Hpk k r) v (B0 j) • B0 j = v := by
  classical
  let e : Fin (k + 1) → Fin (2 * r + k + 1) → ℂ := fun i => if h : i.val < k then B0 ⟨i.val, h⟩ else z'
  have he_wb : ∀ i, inWb k r (e i) := by
    intro i
    simp only [e]
    split_ifs
    exacts [hB.1 _, hz']
  have hzz : herm (Hpk k r) z' z' ≠ 0 := by
    intro h0
    simp [Tz, h0] at hT'
  have horth : ∀ i j, i ≠ j → herm (Hpk k r) (e i) (e j) = 0 := by
    intro i j hij
    simp only [e]
    split_ifs with hi hj hj
    · rw [hB.2.1, if_neg]
      intro h
      exact hij (Fin.ext (by simpa using congrArg Fin.val h))
    · exact hB.2.2 _ z' (by simp)
    · rw [herm_swap_eq_zero_of_eq_zero, hB.2.2 _ z' (by simp), map_zero]
    · have := i.isLt
      have := j.isLt
      exact absurd (Fin.ext (by omega)) hij
  have hn : ∀ i, herm (Hpk k r) (e i) (e i) ≠ 0 := by
    intro i
    simp only [e]
    split_ifs
    · rw [hB.2.1, if_pos rfl]
      exact one_ne_zero
    · exact hzz
  have key : ∀ (b : Fin (k + 1) → ℂ) (j : Fin (k + 1)),
      herm (Hpk k r) (∑ i, b i • e i) (e j) = b j * herm (Hpk k r) (e j) (e j) := by
    intro b j
    rw [om_herm_sum, Finset.sum_eq_single j]
    · rw [om_herm_smul]
    · intro i _ hij
      rw [om_herm_smul, horth i j hij, mul_zero]
    · simp
  have mid : ∀ u : Fin (2 * r + k + 1) → ℂ, inWb k r u →
      (∀ t : Fin (k + 1), u ⟨r + t.val, by omega⟩ = 0) → u = 0 := by
    intro u hu ht
    funext i
    show u i = 0
    by_cases hi : r ≤ i.val ∧ i.val ≤ r + k
    · have h1 : u ⟨r + (i.val - r), by omega⟩ = 0 := ht ⟨i.val - r, by omega⟩
      have e1 : (⟨r + (i.val - r), by omega⟩ : Fin (2 * r + k + 1)) = i := Fin.ext (by simp; omega)
      rwa [e1] at h1
    · exact hu i (by omega)
  have sum_wb : ∀ b : Fin (k + 1) → ℂ, inWb k r (∑ i, b i • e i) := by
    intro b i hi
    simp [Finset.sum_apply, he_wb _ i hi]
  let A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := Matrix.of fun t i => e i ⟨r + t.val, by omega⟩
  have hA : ∀ b t, (A *ᵥ b) t = (∑ i, b i • e i) ⟨r + t.val, by omega⟩ := by
    intro b t
    simp [A, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hinj : Function.Injective A.mulVec := by
    intro b1 b2 h12
    have h0 : A *ᵥ (b1 - b2) = 0 := by rw [Matrix.mulVec_sub, h12, sub_self]
    have hu : ∑ i, (b1 - b2) i • e i = 0 :=
      mid _ (sum_wb _) (fun t => by rw [← hA, h0]; rfl)
    funext j
    have h1 := key (b1 - b2) j
    have h00 : herm (Hpk k r) 0 (e j) = 0 := by simp [herm]
    rw [hu, h00] at h1
    have h2 := (mul_eq_zero.mp h1.symm).resolve_right (hn j)
    simpa [sub_eq_zero] using h2
  have hsurj : Function.Surjective A.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  have hsub : ∀ x y u, herm (Hpk k r) (x - y) u = herm (Hpk k r) x u - herm (Hpk k r) y u := by
    intro x y u
    simp only [herm, Matrix.mulVec_sub, dotProduct_sub]
  set w := v - ∑ j, herm (Hpk k r) v (B0 j) • B0 j with hw
  have hwwb : inWb k r w := by
    intro i hi
    simp [hw, Finset.sum_apply, hv i hi, (hB.1 _) i hi]
  have hwe : ∀ j, herm (Hpk k r) w (e j) = 0 := by
    intro j
    rw [hw, hsub, om_herm_sum]
    simp only [om_herm_smul]
    simp only [e]
    split_ifs with hj
    · simp [hB.2.1]
    · simp [hB.2.2 _ z' (by simp), hvz]
  obtain ⟨b, hb⟩ := hsurj (fun t => w ⟨r + t.val, by omega⟩)
  have huw : ∑ i, b i • e i = w := by
    have h1 := mid (∑ i, b i • e i - w)
      (fun i hi => by rw [Pi.sub_apply, sum_wb b i hi, hwwb i hi, sub_zero])
      (fun t => by
        have h2 := hA b t
        rw [hb] at h2
        rw [Pi.sub_apply, ← h2, sub_self])
    exact sub_eq_zero.mp h1
  have hb0 : ∀ j, b j = 0 := by
    intro j
    have h1 := key b j
    rw [huw, hwe] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_right (hn j)
  have hw0 : w = 0 := by
    rw [← huw]
    simp [hb0]
  rw [hw, sub_eq_zero] at hw0
  exact hw0.symm
end Formalism.FourierDecayAlt.P.TLC
