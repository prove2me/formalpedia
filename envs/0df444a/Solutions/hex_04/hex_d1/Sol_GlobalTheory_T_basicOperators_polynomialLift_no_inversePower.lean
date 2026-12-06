-- Prove2me | solution 1 for GlobalTheory.T.basicOperators_polynomialLift_no_inversePower
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:20:09.216896+00:00
-- url     : https://prove2.me/submissions/f40e679b-7f8e-4f2c-afa9-4bcf620bd4cc

import Mathlib
import Definitions.hex_7d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BasicOperatorsPolynomialLiftNoInversePower
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_33.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BasicOperatorsPolynomialLiftNoInversePowerStatement
import Theorems.hex_67.hex_8c.Thm_Formalism_FourierDecayAlt_P_B5_ae_inSS
import Theorems.hex_32.hex_bc.Thm_Formalism_FourierDecayAlt_P_BigCellZetaMinors_one_uw
import Theorems.hex_de.hex_c9.Thm_Formalism_FourierDecayAlt_P_JCx2_bc_JF_smul
import Theorems.hex_d4.hex_17.Thm_Formalism_FourierDecayAlt_P_JCx2_rma_isDom_omPlus
import Theorems.hex_b3.hex_22.Thm_Formalism_FourierDecayAlt_P_PBG_La_AAv
import Theorems.hex_af.hex_99.Thm_Formalism_FourierDecayAlt_P_PBG_La_rule
import Theorems.hex_6f.hex_64.Thm_Formalism_FourierDecayAlt_P_PBG_integrable_csmul
import Theorems.hex_c9.hex_42.Thm_Formalism_FourierDecayAlt_P_PBG_rho_AA
import Theorems.hex_f1.hex_88.Thm_Formalism_FourierDecayAlt_P_PBN_MC_EA_gl
import Theorems.hex_db.hex_b5.Thm_Formalism_FourierDecayAlt_P_PBN_MC_La_apply
import Theorems.hex_2c.hex_81.Thm_Formalism_FourierDecayAlt_P_PBN_MC_leftEq_SA
import Theorems.hex_da.hex_2d.Thm_Formalism_FourierDecayAlt_P_PBN_MC_map_qminor
import Theorems.hex_ab.hex_ec.Thm_Formalism_FourierDecayAlt_P_PBN_MC_posL_cI
import Theorems.hex_41.hex_25.Thm_Formalism_FourierDecayAlt_P_PBN_MC_resG_last
import Theorems.hex_c5.hex_b7.Thm_Formalism_FourierDecayAlt_P_PBN_cell_dom
import Theorems.hex_f9.hex_ca.Thm_Formalism_FourierDecayAlt_P_PBN_cpt_smul
import Theorems.hex_e9.hex_a1.Thm_Formalism_FourierDecayAlt_P_PBN_jf_congr_pos
import Theorems.hex_ba.hex_45.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_const
import Theorems.hex_88.hex_2e.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_det
import Theorems.hex_3f.hex_e9.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_mono
import Theorems.hex_83.hex_33.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_mul
import Theorems.hex_90.hex_9c.Thm_Formalism_FourierDecayAlt_P_Qx3_glev_mono
import Theorems.hex_87.hex_2e.Thm_Formalism_FourierDecayAlt_P_Qx3_glev_mul
import Theorems.hex_df.hex_f3.Thm_Formalism_FourierDecayAlt_P_Qx3_glev_one
import Theorems.hex_7b.hex_39.Thm_Formalism_FourierDecayAlt_P_Qx3_uh_inv_eq
import Theorems.hex_db.hex_73.Thm_Formalism_FourierDecayAlt_P_Qx5_ev_E
import Theorems.hex_5f.hex_a5.Thm_Formalism_FourierDecayAlt_P_Qx6_cd_matmul
import Theorems.hex_d4.hex_e9.Thm_Formalism_FourierDecayAlt_P_Qx6_contDiffOn_weyl_cell
import Theorems.hex_19.hex_80.Thm_Formalism_FourierDecayAlt_P_Qx6_wCell_congr
import Theorems.hex_c1.hex_f7.Thm_Formalism_FourierDecayAlt_P_Qx6_wCell_succ
import Theorems.hex_05.hex_31.Thm_Formalism_FourierDecayAlt_P_Qx8_JF_congr
import Theorems.hex_2c.hex_b0.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_AAv_head
import Theorems.hex_47.hex_66.Thm_Formalism_FourierDecayAlt_P_TLB_nice_of_cpt
import Theorems.hex_60.hex_f9.Thm_Formalism_FourierDecayAlt_P_TLB_radIs_add
import Theorems.hex_8d.hex_1a.Thm_Formalism_FourierDecayAlt_P_TLB_radIs_smul
import Theorems.hex_a0.hex_0f.Thm_Formalism_FourierDecayAlt_P_TLB_radIs_zero
import Theorems.hex_8d.hex_14.Thm_Formalism_FourierDecayAlt_P_TLB_wCell_om
import Theorems.hex_ec.hex_53.Thm_Formalism_FourierDecayAlt_P_WeylCellAction_cont_lmul
import Theorems.hex_e7.hex_e0.Thm_Formalism_FourierDecayAlt_P_WeylCellAction_diff_comp
import Theorems.hex_28.hex_d8.Thm_Formalism_FourierDecayAlt_P_WeylCellAction_eH_left
import Theorems.hex_a8.hex_b5.Thm_Formalism_FourierDecayAlt_P_WeylCellAction_glev0
import Theorems.hex_eb.hex_c4.Thm_Formalism_FourierDecayAlt_P_WeylCellAction_head_comm
import Theorems.hex_7d.hex_bc.Thm_Formalism_FourierDecayAlt_P_WeylCellAction_smooth_left
import Theorems.hex_af.hex_b0.Thm_Formalism_FourierDecayAlt_P_WeylCellAction_tail
import Theorems.hex_a5.hex_00.Thm_Formalism_FourierDecayAlt_P_actual_algebra_facts
import Theorems.hex_b1.hex_cc.Thm_Formalism_FourierDecayAlt_P_bessel_function_finite_class
import Theorems.hex_29.hex_7d.Thm_Formalism_FourierDecayAlt_P_big_cell_values
import Theorems.hex_fa.hex_28.Thm_Formalism_FourierDecayAlt_P_rule_of_eq
import Theorems.hex_79.hex_f0.Thm_Formalism_FourierDecayAlt_P_torus_action_rule
import Theorems.hex_b3.hex_18.Thm_Formalism_FourierDecayAlt_P_weyl_level_element_properties
import Theorems.hex_06.hex_35.Thm_Formalism_FourierDecayAlt_P_zhat_pd
import Theorems.hex_c4.hex_13.Thm_Formalism_FourierDecayAlt_TL_bFromCap
import Theorems.hex_f6.hex_6e.Thm_Formalism_QuantumDeterminants_nSubgroup
import Theorems.hex_76.hex_5a.Thm_GlobalTheory_HatNF_MinorPoly_minor_polyOp
import Theorems.hex_4e.hex_24.Thm_GlobalTheory_HatNF_MirrorLift_act_fns
import Theorems.hex_b2.hex_07.Thm_GlobalTheory_HatNF_MirrorLift_coef_poly
import Theorems.hex_72.hex_72.Thm_GlobalTheory_HatNF_MirrorLift_cpt_cap
import Theorems.hex_3e.hex_80.Thm_GlobalTheory_HatNF_MirrorLift_cpt_mul
import Theorems.hex_28.hex_48.Thm_GlobalTheory_HatNF_MirrorLift_dZ_eq
import Theorems.hex_79.hex_0c.Thm_GlobalTheory_HatNF_MirrorLift_dZ_ne
import Theorems.hex_30.hex_32.Thm_GlobalTheory_HatNF_MirrorLift_group_identity
import Theorems.hex_97.hex_63.Thm_GlobalTheory_HatNF_MirrorLift_jf_mul_det
import Theorems.hex_cc.hex_f9.Thm_GlobalTheory_HatNF_MirrorLift_jf_sum
import Theorems.hex_c2.hex_64.Thm_GlobalTheory_HatNF_MirrorLift_mulAt_pow
import Theorems.hex_2c.hex_47.Thm_GlobalTheory_HatNF_MirrorLift_rad_cap
import Theorems.hex_9f.hex_65.Thm_GlobalTheory_HatNF_mem_nfSpan_zero_zero_one_of_mem
import Theorems.hex_b8.hex_92.Thm_GlobalTheory_HatNF_polyOp_ok
import Theorems.hex_89.hex_f5.Thm_GlobalTheory_MirrorToda_cell_inv_vec
import Theorems.hex_33.hex_d3.Thm_GlobalTheory_MirrorToda_chain_mirror
import Theorems.hex_19.hex_25.Thm_GlobalTheory_MirrorToda_coefV_poly
import Theorems.hex_32.hex_c0.Thm_GlobalTheory_MirrorToda_diff_cell
import Theorems.hex_45.hex_65.Thm_GlobalTheory_MirrorToda_drb_apply
import Theorems.hex_af.hex_69.Thm_GlobalTheory_MirrorToda_gauge_bar
import Theorems.hex_41.hex_d7.Thm_GlobalTheory_MirrorToda_left_star
import Theorems.hex_b9.hex_85.Thm_GlobalTheory_MirrorToda_mq_one
import Theorems.hex_d1.hex_63.Thm_GlobalTheory_MirrorToda_mq_zero
import Theorems.hex_0c.hex_91.Thm_GlobalTheory_MirrorToda_pbOp_csmul
import Theorems.hex_4a.hex_40.Thm_GlobalTheory_MirrorToda_pbOp_line
import Theorems.hex_cc.hex_ce.Thm_GlobalTheory_MirrorToda_qminor_jf
import Theorems.hex_41.hex_a2.Thm_GlobalTheory_MirrorToda_quantumMinor_mirror
import Theorems.hex_55.hex_84.Thm_GlobalTheory_MirrorToda_radial_chain
import Theorems.hex_21.hex_e3.Thm_GlobalTheory_MirrorToda_wCell_glev
import Theorems.hex_c1.hex_60.Thm_GlobalTheory_T_exists_polyDiffOp_radialPart_eq_shiftedOperator
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_T_polyLift_conjLastMinor_mul_radialPairTerm
import Theorems.hex_01.hex_a9.Thm_GlobalTheory_T_quantumMinor_sum_polynomialOperator
import Theorems.hex_17.hex_71.Thm_GlobalTheory_T_rightOperatorDual_mem_of_infinite
import Theorems.hex_6a.hex_b2.Thm_P2M_Formalism_FourierDecayAlt_P_WeylCellAction_zero_le__731fe27ce30e
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Matrix Finset MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
namespace Formalism.FourierDecayAlt.P.Qx5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section OpRing
open Qx2
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
end OpRing
end Formalism.FourierDecayAlt.P.Qx5
end
end
section
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace GlobalTheory.MirrorToda
section cell
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.PBN Formalism.FourierDecayAlt.P.PBN.MC Formalism.FourierDecayAlt.C3
open Formalism.FourierDecayAlt.P.PBG (Emir ep rv)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {D : Set (Mx k r)}
theorem aav_cell {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (hD : IsOpen D) {J : Mx k r → E}
    (hS : SmoothLev k r 0 D J) {g : Mx k r} (hg : g ∈ Glev k r (Fin.last r))
    {c : Fin r → ℂ} (hc : c ∈ OmX r) (hW : wCell k r (Fin.last r) c * g ∈ D) (ℓ : ℂ) :
    AAvop k r r le_rfl ℓ J (wCell k r (Fin.last r) c * g) = (∏ a, star (c a)) • (((-1 : ℂ) ^ r) •
      La hD (P.PBG.vK hD J hS) (wCell k r (Fin.last r) c * g) (mq hD ℓ r)) := by
  rw [← P.PBG.La_AAv hD J hS _ ⟨wCell_glev hc hg, hW⟩,
    Formalism.FourierDecayAlt.P.SignAntidiagonal.AAv_head k r _ _ r le_rfl (Matrix.diagonal c) ℓ, map_smul, Matrix.det_diagonal, star_prod,
    ← map_smul (La _ _ _)]
  · congr 1
    unfold mq
    rw [dif_pos le_rfl, quantumMinor_mirror _ (EA_gl hD), La_apply]
    have := map_qminor (SA E hD).val (EA hD) (sR k r r le_rfl) (sR k r r le_rfl) (ℓ + (r : ℂ) - 1)
    simp only [Subalgebra.coe_val] at this
    rw [this]
    rfl
  · intro a p _ hp
    show ((wCell k r (Fin.last r) c * g)⁻¹ *ᵥ bvec (eI k r a)) p = 0
    rw [cell_inv_vec hc hg]
    have : p ≠ esI k r a := fun h => hp ⟨a, h.symm⟩
    simp [bvec, this]
  · intro a b
    show ((wCell k r (Fin.last r) c * g)⁻¹ *ᵥ bvec (eI k r a)) (esI k r b) = _
    rw [cell_inv_vec hc hg]
    by_cases h : a = b
    · subst h; simp [bvec]
    · have : esI k r b ≠ esI k r a := by
        have := a.isLt; have := b.isLt
        have : a.val ≠ b.val := fun e => h (Fin.ext e)
        simp [esI, Fin.ext_iff]; omega
      simp [bvec, this, Matrix.diagonal_apply_ne _ h]
end cell
end GlobalTheory.MirrorToda
end
end
section
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace GlobalTheory.MirrorToda
section rules
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx3 Formalism.FourierDecayAlt.P.WeylCellAction
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {k r : ℕ}
theorem torus_star (D : Set (Mx k r)) (f : Mx k r → E) (hD : IsOpen D) (hS : SmoothLev k r 0 D f)
    (c : Fin r → ℂ) (hc : c ∈ OmX r) (g : Mx k r) (hg : g ∈ Glev k r (Fin.last r))
    (hWD : wCell k r (Fin.last r) c * g ∈ D) (l : Fin r) :
    EH k r (esI k r l) (esI k r l) f (wCell k r (Fin.last r) c * g) =
      -pbOp l (fun c' => f (wCell k r (Fin.last r) c' * g)) c := by
  have hcne : ∀ a, c a ≠ 0 := hc
  have hl := l.isLt
  obtain ⟨hW0, -⟩ := head_comm (k := k) c hcne l.val l.castSucc (by simp)
  obtain ⟨T, hT, hTG, -, -, hTc⟩ := tail (k := k) c hcne l (r - l.val - 1) (Fin.last r) (by simp; omega)
  have hg₁ : T * g ∈ Glev k r l.succ := glev_mul hTG (glev_mono (Fin.le_last _) hg)
  have hsplit : wCell k r (Fin.last r) c * g = wCell k r l.castSucc c * (w1 k r l (c l) * (T * g)) := by
    simp only [hT, Formalism.FourierDecayAlt.P.Qx6.wCell_succ, Matrix.mul_assoc]
  have hWx : ∀ x ∈ Glev k r l.castSucc, wCell k r l.castSucc c * x ∈ Glev k r 0 := fun x hx => glev0 hW0 hx
  have hS' := smooth_left (E := E) (f := f) (D := D) (wCell k r l.castSucc c) hWx hS
  have hD' : IsOpen {x : Mx k r | wCell k r l.castSucc c * x ∈ D} := hD.preimage (cont_lmul _)
  have hpt : w1 k r l (c l) * (T * g) ∈ {x | wCell k r l.castSucc c * x ∈ D} := by
    show _ ∈ D
    rw [← hsplit]; exact hWD
  have hrule := (Formalism.FourierDecayAlt.P.torus_action_rule E k r l {x | wCell k r l.castSucc c * x ∈ D}
    (fun x => f (wCell k r l.castSucc c * x)) hD' hS' c hc (T * g) hg₁ hpt).2
  rw [eH_left, ← hsplit] at hrule
  rw [hrule]
  congr 1
  have hd₂ := diff_cell hS hc hg hWD
  have hd₁ : DifferentiableAt ℝ (fun c' => f (wCell k r l.castSucc c * (w1 k r l (c' l) * (T * g)))) c := by
    refine diff_comp hS (φ := fun c' => wCell k r l.castSucc c * (w1 k r l (c' l) * (T * g)))
      (Formalism.FourierDecayAlt.P.Qx6.cd_matmul contDiffOn_const
        (Formalism.FourierDecayAlt.P.Qx6.cd_matmul (Formalism.FourierDecayAlt.P.Qx6.contDiffOn_weyl_cell l) contDiffOn_const)) (fun c' hc' => ?_) hc ?_
    · refine glev_mul hW0 (glev_mul (glev_mono (zero_le' _) (Formalism.FourierDecayAlt.P.weyl_level_element_properties k r l (c' l) (hc' l)).1)
        (glev_mono (zero_le' _) hg₁))
    · rw [← hsplit]; exact hWD
  refine pbOp_line l hd₁ hd₂ fun c' hc' => ?_
  have hlow : wCell k r l.castSucc c' = wCell k r l.castSucc c :=
    Formalism.FourierDecayAlt.P.Qx6.wCell_congr fun a ha => hc' a (fun h => by subst h; simp at ha)
  have hup := hTc c' fun a ha => hc' a (fun h => by subst h; omega)
  show f (wCell k r l.castSucc c * (w1 k r l (c' l) * (T * g))) = f (wCell k r (Fin.last r) c' * g)
  rw [hup, Formalism.FourierDecayAlt.P.Qx6.wCell_succ, hlow, Matrix.mul_assoc, Matrix.mul_assoc]
end rules
end GlobalTheory.MirrorToda
end
end
section
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace GlobalTheory.MirrorToda
section group
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.PBN Formalism.FourierDecayAlt.P.PBN.MC Formalism.FourierDecayAlt.C3
open Formalism.FourierDecayAlt.P.PBG (Emir ep rv)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {k r : ℕ} {D : Set (Mx k r)}
theorem la_torus (hD : IsOpen D) (v : VS k r 0 D E) {g : Mx k r} (hg : g ∈ Glev k r (Fin.last r))
    {c : Fin r → ℂ} (hc : c ∈ OmX r) (hW : wCell k r (Fin.last r) c * g ∈ D) (l : Fin r) (x : SA E hD) :
    La hD v (wCell k r (Fin.last r) c * g) (EA hD (esI k r l) (esI k r l) * x) =
      -pbOp l (fun c' => La hD v (wCell k r (Fin.last r) c' * g) x) c := by
  rw [La_apply]
  change ((Eh hD (cI (esI k r l)) (cI (esI k r l)) ((x : Module.End ℂ (VS k r 0 D E)) v) : VS k r 0 D E) :
    Mx k r → E) _ = _
  rw [ev_E hD _ _ _ ⟨wCell_glev hc hg, hW⟩, posL_cI]
  exact torus_star D _ hD ((x : Module.End ℂ (VS k r 0 D E)) v).2.1 c hc g hg hW l
end group
end GlobalTheory.MirrorToda
end
end
section
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace GlobalTheory.MirrorToda
section group
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.PBN Formalism.FourierDecayAlt.P.PBN.MC Formalism.FourierDecayAlt.C3
open Formalism.FourierDecayAlt.P.PBG (Emir ep rv)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {k r : ℕ} {D : Set (Mx k r)}
theorem la_step (hD : IsOpen D) {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hz' : inWb k r z')
    (hDN : ∀ g ∈ Glev k r 0 ∩ D, ∀ n ∈ Nlev k r 0, n * g ∈ D) {J : Mx k r → E} (hS : SmoothLev k r 0 D J)
    (hL : LeftEq k r z 0 D J) (hR : RightEq k r z' 0 D J) {g : Mx k r} (hg : g ∈ Glev k r (Fin.last r))
    {c : Fin r → ℂ} (hc : c ∈ OmX r) (hW : wCell k r (Fin.last r) c * g ∈ D) (ℓ : ℂ) (m : ℕ) (h : m + 1 < r) :
    La hD (P.PBG.vK hD J hS) (wCell k r (Fin.last r) c * g) (mq hD ℓ (m + 2)) =
      (-ℓ - ((m + 1 : ℕ) : ℂ)) • La hD (P.PBG.vK hD J hS) (wCell k r (Fin.last r) c * g) (mq hD ℓ (m + 1)) +
        pbOp ⟨m + 1, h⟩ (fun c' => La hD (P.PBG.vK hD J hS) (wCell k r (Fin.last r) c' * g) (mq hD ℓ (m + 1))) c -
        (star (c ⟨m + 1, h⟩) / star (c ⟨m, by omega⟩)) •
          La hD (P.PBG.vK hD J hS) (wCell k r (Fin.last r) c * g) (mq hD ℓ m) := by
  set v := P.PBG.vK hD J hS with hv
  set W := wCell k r (Fin.last r) c * g with hWdef
  have hWG : W ∈ Glev k r 0 ∩ D := ⟨wCell_glev hc hg, hW⟩
  have hRule : ∀ g ∈ Glev k r 0 ∩ D, ∀ p q, InNp k r p q → EH k r p q J g = dpsiP k r z' p q • J g :=
    fun g hg p q hpq => Formalism.FourierDecayAlt.P.rule_of_eq E k r z' J g hz'
      (fun n hn => hR g hg n ⟨hn, hn.1, fun a ha => absurd ha (Nat.not_lt_zero _)⟩) p q hpq
  have hRR : ∀ (x : SA E hD) (a b : Fin r), a.val < b.val →
      La hD v W (x * EA hD (esI k r b) (esI k r a)) = (if b.val = a.val + 1 then (1 : ℂ) else 0) • La hD v W x := by
    intro x a b hab
    have hb := b.isLt
    have h1 := P.PBG.La_rule hD z' J hS hRule W (x : Module.End ℂ (VS k r 0 D E)) (esI k r b) (esI k r a)
      (by unfold InNp; simp only [esI]; omega)
    have h2 : dpsiP k r z' (esI k r b) (esI k r a) = if b.val = a.val + 1 then (1 : ℂ) else 0 := by
      unfold dpsiP
      have ea : (esI k r a).val = 2 * r + k - a.val := rfl
      have eb : (esI k r b).val = 2 * r + k - b.val := rfl
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      by_cases h : b.val = a.val + 1
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h]
    rw [h2] at h1
    exact h1
  have hvL : LeftEq k r z 0 D (v : Mx k r → E) := by
    intro x hx n hn
    have hnx : n * x ∈ Glev k r 0 ∩ D := ⟨Formalism.FourierDecayAlt.P.Qx3.glev_mul hn.2 hx.1, hDN x hx n hn⟩
    show cut k r 0 D J _ = _ • cut k r 0 D J _
    rw [cut_of_mem J hnx, cut_of_mem J hx]
    exact hL x hx n hn
  have hLL : ∀ (x : SA E hD) (a b : Fin r), b.val < a.val →
      La hD v W (EA hD (esI k r b) (esI k r a) * x) =
        (if a.val = b.val + 1 then star (c a) / star (c b) else 0) • La hD v W x := by
    intro x a b hab
    rw [La_apply]
    change ((Eh hD (cI (esI k r b)) (cI (esI k r a)) ((x : Module.End ℂ (VS k r 0 D E)) v) : VS k r 0 D E) :
      Mx k r → E) _ = _
    rw [ev_E hD _ _ _ hWG, posL_cI, posL_cI]
    exact left_star z D _ hz hD hDN ((x : Module.End ℂ (VS k r 0 D E)) v).2.1 (leftEq_SA hD z hDN x v hvL)
      c hc g hg hW a b hab
  have main := chain_mirror (EA hD) (EA_gl (E := E) hD) (La hD v W) (fun a => star (c a)) hRR hLL (-ℓ) m h
  rw [la_torus hD v hg hc hW] at main
  unfold mq
  rw [dif_pos (show m + 2 ≤ r from h), dif_pos h.le, dif_pos (show m ≤ r by omega), main, sub_neg_eq_add]
end group
end GlobalTheory.MirrorToda
end
end
section
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace GlobalTheory.MirrorToda
section cell
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.PBN Formalism.FourierDecayAlt.P.PBN.MC Formalism.FourierDecayAlt.C3
open Formalism.FourierDecayAlt.P.PBG (Emir ep rv)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {D : Set (Mx k r)}
variable {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
  [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
theorem cell_radial (hD : IsOpen D) (hz : inWb k r z) (hz' : inWb k r z')
    (hDN : ∀ g ∈ Glev k r 0 ∩ D, ∀ n ∈ Nlev k r 0, n * g ∈ D) {J : Mx k r → (Wq →L[ℂ] Wp)}
    (hS : SmoothLev k r 0 D J) (hL : LeftEq k r z 0 D J) (hR : RightEq k r z' 0 D J)
    {g : Mx k r} (hg : g ∈ Glev k r (Fin.last r)) (hW : ∀ c ∈ OmX r, wCell k r (Fin.last r) c * g ∈ D)
    (X : ActualOps k r z z' π π') (L : R.LevelData (Pr (RadSp k r z z' π π')) r)
    (hX : IsActualLevel X L) (Y : ℂ) (Φ : RadSp k r z z' π π')
    (hΦ : ∀ c ∈ OmX r, (Φ : Fn k r (Wq →L[ℂ] Wp)) c g = resG k r (Fin.last r) J c g) :
    ∀ c ∈ OmX r, (((L.Ahatv Y).1 Φ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g =
      resG k r (Fin.last r) (AAvop k r r le_rfl (Y - ((2 * r + k : ℕ) : ℂ) / 2) J) c g := by
  set ℓ : ℂ := Y - ((2 * r + k : ℕ) : ℂ) / 2 with hℓ
  set F : ℕ → (Fin r → ℂ) → (Wq →L[ℂ] Wp) :=
    fun m c => La hD (P.PBG.vK hD J hS) (wCell k r (Fin.last r) c * g) (mq hD ℓ m) with hF
  have hFd : ∀ m, ∀ c ∈ OmX r, DifferentiableAt ℝ (F m) c := fun m c hc =>
    diff_cell ((mq (E := Wq →L[ℂ] Wp) hD ℓ m).1 (P.PBG.vK hD J hS)).2.1 hc hg (hW c hc)
  set G : ℕ → (Fin r → ℂ) → (Wq →L[ℂ] Wp) :=
    fun m c => ((∏ a : Fin r, ‖c a‖ ^ (Mdim k r a - 1) : ℝ) : ℂ) • (((-1 : ℂ) ^ m) • F m c) with hG
  have hpb : ∀ (m : ℕ) (l : Fin r), ∀ c ∈ OmX r, pbOp l (G m) c =
      ((∏ a : Fin r, ‖c a‖ ^ (Mdim k r a - 1) : ℝ) : ℂ) • (((-1 : ℂ) ^ m) • pbOp l (F m) c +
        (Y - ℓ - (l.val : ℂ)) • (((-1 : ℂ) ^ m) • F m c)) := by
    intro m l c hc
    rw [hG]
    beta_reduce
    rw [gauge_bar (fun a => Mdim k r a - 1) (fun c => ((-1 : ℂ) ^ m) • F m c) c hc ((hFd m c hc).const_smul ((-1 : ℂ) ^ m)),
      pbOp_csmul _ l (hFd m c hc)]
    congr 3
    have hl := l.isLt
    rw [hℓ]
    simp only [Mdim, Nat.add_sub_cancel]
    push_cast [Nat.cast_sub hl.le]
    ring
  have key := radial_chain X L hX Y Φ g G
    (fun c hc => by
      rw [hΦ c hc, resG_last]
      simp only [hG, hF, mq_zero, pow_zero, one_smul, La_apply]
      congr 1
      exact (cut_of_mem J ⟨wCell_glev hc hg, hW c hc⟩).symm)
    (fun h c hc => by
      rw [hpb 0 ⟨0, h⟩ c hc]
      have e : F 1 c = (-ℓ) • F 0 c + pbOp ⟨0, h⟩ (F 0) c := by
        have h1 := la_torus hD (P.PBG.vK hD J hS) hg hc (hW c hc) ⟨0, h⟩ 1
        rw [mul_one] at h1
        simp only [hF, mq_zero]
        rw [mq_one hD ℓ h, map_sub, h1, Algebra.algebraMap_eq_smul_one, map_smul, sub_neg_eq_add]
      simp only [hG, e]
      push_cast
      module)
    (fun m h c hc => by
      rw [hpb (m + 1) ⟨m + 1, h⟩ c hc]
      have e : F (m + 2) c = (-ℓ - ((m + 1 : ℕ) : ℂ)) • F (m + 1) c + pbOp ⟨m + 1, h⟩ (F (m + 1)) c -
          (star (c ⟨m + 1, h⟩) / star (c ⟨m, by omega⟩)) • F m c :=
        la_step hD hz hz' hDN hS hL hR hg hc (hW c hc) ℓ m h
      simp only [hG, e, pow_succ]
      module)
  intro c hc
  change ((L.Drb.1 ((L.Avr Y).1 Φ) : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g = _
  rw [drb_apply X L hX, key c hc, resG_last, aav_cell hD hS hg hc (hW c hc), smul_comm]
end cell
end GlobalTheory.MirrorToda
end
end
section
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace GlobalTheory.MirrorToda
section bessel
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF Formalism.FourierDecayAlt.P.CapelliWordSumExpansion Formalism.FourierDecayAlt.P.PBN.JA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
theorem jf_aav (Bs : RealPlaceData k r Wp Wq) {F : Mat k r → (Wq →L[ℂ] Wp)} (hF : KB.CptCoef Bs F) (ell : ℂ)
    {g : Mat k r} (hg : g ∈ JF.Om k r Bs.z Bs.z') :
    JF Bs (C3.AAvop k r r le_rfl ell F) g = C3.AAvop k r r le_rfl ell (JF Bs F) g := by
  classical
  have : CompleteSpace Wp := FiniteDimensional.complete ℂ Wp
  obtain ⟨ε, hε, hn⟩ := Formalism.FourierDecayAlt.P.TLB.nice_of_cpt hF
  show ∫ p, xiP Bs p • rho Bs p (C3.AAvop k r r le_rfl ell F) g ∂Bs.μSS = _
  have hae : ∀ᵐ p ∂Bs.μSS, xiP Bs p • rho Bs p (C3.AAvop k r r le_rfl ell F) g =
      ∑ B : Fin r → Fin (2 * r + k + 1), (if StrictMono (fun l => C3.keyS k r (B l)) then
        (Matrix.of fun a l : Fin r => (g⁻¹ *ᵥ bvec (eI k r (Fin.castLE le_rfl a))) (B l)).det •
          (xiP Bs p • qminorOp (EabH (Hpk k r)) B (C3.sR k r r le_rfl) (ell + (r : ℂ) - 1) (rho Bs p F) g)
        else 0) := by
    filter_upwards [Formalism.FourierDecayAlt.P.B5.ae_inSS Bs] with p hp
    rw [(Formalism.FourierDecayAlt.P.PBG.rho_AA Bs hn.1 r le_rfl 0 ell hp hg.1).2]
    simp only [C3.AAvop, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · rw [smul_comm]
    · simp
  rw [integral_congr_ae hae, integral_finsetSum]
  · simp only [C3.AAvop]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · rw [integral_smul, ← (qminor_jf Bs hF c _ _ hg).2]
    · simp
  · intro c _
    split_ifs
    · exact Formalism.FourierDecayAlt.P.PBG.integrable_csmul _ (qminor_jf Bs hF c _ _ hg).1
    · exact integrable_zero _ _ _
end bessel
end GlobalTheory.MirrorToda
end
end
section
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace GlobalTheory.MirrorToda
section main
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
theorem polyLift_ahatv : ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq) (X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π') (μ : Measure (Mt P.k P.r)) (L : LevelData (RA P Bs) P.r) (st : Start (RA P Bs)) (l0 : ℕ) (d : Q.NFData P (RA P Bs)), P5.IsData P Bs.z Bs.z' Bs.π Bs.π' X μ L st l0 → IsNF X d → ∀ y : ℝ, PolyLift P Bs (2 * P.r + P.k + 1) (8 * (P.r + 1) * (2 * P.r + P.k + 1)) (d.L.Ahatv y) := by
  intro Wp Wq _ _ _ _ _ _ P Bs X μ L st l0 d _ hNF y
  set ℓ : ℂ := (y : ℂ) - ((2 * P.r + P.k : ℕ) : ℂ) / 2 with hℓ
  obtain ⟨Θ, hΘ, hap⟩ := GlobalTheory.HatNF.MinorPoly.minor_polyOp Wp Wq P.k P.r P.r P.r (Fin P.r → Fin (2 * P.r + P.k + 1)) (fun Bi => Bi)
    (fun _ => C3.sR P.k P.r P.r le_rfl) (ℓ + (P.r : ℂ) - 1) (coefV P.k P.r) (coefV_poly P.k P.r)
  refine ⟨Θ, fun T hT => ?_, fun F hF Φ hΦ x hx => ?_⟩
  · obtain ⟨h1, Pp, h2, h3⟩ := hΘ T hT
    exact ⟨by omega, Pp, Formalism.FourierDecayAlt.P.PartialDerivativeAlgebra.pd_mono (by nlinarith) h2, h3⟩
  · have hG : ∀ g ∈ B.GV P.k P.r, B.opApply Θ F g = (1 : ℂ) • C3.AAvop P.k P.r P.r le_rfl ℓ F g := by
      intro g hg
      rw [hap F g hg Set.univ isOpen_univ trivial (by rw [Set.inter_univ]; exact hF.1), one_smul]
      unfold C3.AAvop coefV
      rw [Formalism.FourierDecayAlt.P.Qx3.uh_inv_eq hg]
      refine Finset.sum_congr rfl fun Bi _ => ?_
      split_ifs
      · rfl
      · rw [zero_smul]
    have hOm := Formalism.FourierDecayAlt.P.TLB.wCell_om Bs hx
    obtain ⟨ε, hε, hn⟩ := Formalism.FourierDecayAlt.P.TLB.nice_of_cpt hF
    obtain ⟨hS, hL, hR, -⟩ := Formalism.FourierDecayAlt.P.bessel_function_finite_class P.k P.r Wp Wq Bs F ε hε hn
    have hDom := Formalism.FourierDecayAlt.P.JCx2.rma_isDom_omPlus (k := P.k) (r := P.r) Bs.z_mem Bs.z'_mem
    have h1S : ∀ w : Fin (2 * P.r + P.k + 1) → ℂ, ∀ n ∈ Q.Nlev P.k P.r 0, n ∈ Q.Slev P.k P.r w 0 :=
      fun w n hn => ⟨1, Formalism.FourierDecayAlt.P.BigCellZetaMinors.one_uw w, n, hn, (Matrix.one_mul n).symm⟩
    have key := cell_radial hDom.1 Bs.z_mem Bs.z'_mem
      (fun g hg n hn => by
        have := hDom.2 g hg n (h1S _ n hn) 1
          (h1S _ 1 ⟨(Formalism.QuantumDeterminants.nSubgroup P.k P.r).1, Formalism.FourierDecayAlt.P.Qx3.glev_one _⟩)
        rwa [Matrix.mul_one] at this)
      hS hL hR hx.2.1 (fun c hc => (Formalism.FourierDecayAlt.P.TLB.wCell_om Bs (x := (c, x.2)) ⟨hc, hx.2⟩).2)
      X d.L hNF.1 (y : ℂ) Φ (fun c hc => hΦ (c, x.2) ⟨hc, hx.2⟩) x.1 hx.1
    rw [key]
    unfold Q.resG
    rw [Formalism.FourierDecayAlt.P.Qx8.JF_congr Bs hG hOm.1, one_smul, jf_aav Bs hF ℓ hOm]
end main
end GlobalTheory.MirrorToda
end
end
section
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.mirrorTodaRadialOperator_polynomialCoefficient_lift : ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq) (X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π') (μ : Measure (Mt P.k P.r)) (L : LevelData (RA P Bs) P.r) (st : Start (RA P Bs)) (l0 : ℕ) (d : Q.NFData P (RA P Bs)), P5.IsData P Bs.z Bs.z' Bs.π Bs.π' X μ L st l0 → IsNF X d → ∀ y : ℝ, PolyLift P Bs (2 * P.r + P.k + 1) (8 * (P.r + 1) * (2 * P.r + P.k + 1)) (d.L.Ahatv y) := by
  first | exact @GlobalTheory.MirrorToda.polyLift_ahatv | exact GlobalTheory.MirrorToda.polyLift_ahatv | (intros; apply GlobalTheory.MirrorToda.polyLift_ahatv <;> assumption)
end
section
namespace GlobalTheory.HatNF.MirrorLift
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open scoped ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end
end GlobalTheory.HatNF.MirrorLift
end
section
namespace GlobalTheory.HatNF.MirrorLift
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open scoped ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section group
variable {k r : ℕ} (z z' : Fin (2 * r + k + 1) → ℂ)
end group
end
end GlobalTheory.HatNF.MirrorLift
end
section
namespace GlobalTheory.HatNF.MirrorLift
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open scoped ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section radial
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
variable {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq} {X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π'}
  {μ : Measure (Mt P.k P.r)} {L : LevelData (RA P Bs) P.r} {st : Start (RA P Bs)} {l0 : ℕ}
theorem lift_regular {d : Q.NFData P (RA P Bs)} (hD : P5.IsData P Bs.z Bs.z' Bs.π Bs.π' X μ L st l0) (hd : IsNF X d)
    (y : ℝ) (h1 : (y : ℂ) ∈ st.inv) (h2 : (y : ℂ) - 1 ∈ st.inv) :
    PolyLift P Bs (2 * P.r + P.k + 1) (8 * (P.r + 1) * (2 * P.r + P.k + 1)) (rhv d y) := by
  have hy : star (y : ℂ) = y := Complex.conj_ofReal y
  obtain ⟨hA, hC, -⟩ := actual_algebra_facts Wp Wq P _ _ _ _ X μ L st l0 hD
  have hB := (TL.bFromCap _ P.r L st hA y hy h1 (Or.inl h2)).2
  have hL := hD.2.2.1
  have hdL := hd.1
  obtain ⟨Qm, w, hG⟩ := group_identity (E := Wq →L[ℂ] Wp) Bs.z Bs.z' Bs.z'_mem Bs.T'_pos (y : ℂ)
  obtain ⟨Θ, hΘ, hap⟩ := GlobalTheory.T.quantumMinor_sum_polynomialOperator Wp Wq P.k P.r (P.r + P.k) (P.r + 1 + (P.r + P.k)) _
    (fun i : (Fin (P.r + P.k) → Fin (P.r + 1 + (P.r + P.k))) × (Fin (P.r + P.k) → Fin (P.r + 1 + (P.r + P.k))) =>
      pos P.k P.r ∘ i.1) (fun i => pos P.k P.r ∘ i.2) w (fun i g => -coef Bs.z Qm i g)
    (fun i => by
      have := PartialDerivativeAlgebra.pd_mul (PartialDerivativeAlgebra.pd_const (-1) 0) (coef_poly Bs.z Qm i)
      simpa using this)
  refine ⟨Θ, fun T hT => ?_, fun F hF Φ hΦ x hx => ?_⟩
  · obtain ⟨hl, φ, hφ, hc⟩ := hΘ T hT
    exact ⟨by omega, φ, PartialDerivativeAlgebra.pd_mono (by nlinarith) hφ, hc⟩
  have hT : L.Tvprod y = d.L.Tvprod y := by
    unfold LevelData.Tvprod
    congr 3
    funext l
    unfold LevelData.Tvl
    rw [hL.2.1 l, hdL.2.1 l, hL.2.2.2.2.1 l, hdL.2.2.2.2.1 l, hL.2.2.2.2.2.1 l, hdL.2.2.2.2.2.1 l]
  set s : ℂ := M.sgn P l0 with hs
  have hss : s * s = 1 := by rw [hs, M.sgn, ← mul_pow]; simp
  set W : RA P Bs := d.QQ y 0 1 * d.L.Avr y + d.QQ y 1 1 * d.L.Bvr y with hW
  have hbM : TL.bM L st y = L.ζi * (s • W) := by
    unfold TL.bM
    rw [hD.2.2.2.1, hd.2.2.2, hW]
    simp only [Matrix.smul_apply, smul_add, smul_mul_assoc, LevelData.Avr, LevelData.Bvr, hT]
    rfl
  set h := Q.wCell P.k P.r (Fin.last P.r) x.1 * x.2 with hh
  have hdom : h ∈ C6.domL Bs ∅ := PBN.cell_dom Bs hx
  have hD0 := dZ_ne hdom
  have hcell := (big_cell_values P.k P.r Wp Wq Bs x hx).2.2.1
  rw [← dZ_eq] at hcell
  have hζ : Q.zetaL P.k P.r Bs.z Bs.z' (Fin.last P.r) x.2 ≠ 0 := fun h0 => hD0 (by rw [hh, hcell, h0, mul_zero])
  have hφ : ∀ t : ℕ, ContDiff ℝ ∞ fun g => dZ Bs.z Bs.z' g ^ t := fun t =>
    (contDiff_of_poly (dZ_poly Bs.z Bs.z')).pow t
  have e1 : ((rhv d y).1 Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2 =
      (s * dZ Bs.z Bs.z' h) • ((TL.bM L st y).1 Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2 := by
    have a1 := (act_fns hdL hx).1 (W.1 Φ)
    have a2 := (act_fns hL hx).2.1 ((s • W).1 Φ)
    have a3 : ((s • W).1 Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2 = s • (W.1 Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2 :=
      rfl
    rw [hbM]
    refine a1.trans (Eq.symm ((congrArg _ a2).trans ?_))
    rw [a3, smul_smul, smul_smul, hh, hcell]
    congr 1
    calc _ = s * s * (∏ a, x.1 a) * (Q.zetaL P.k P.r Bs.z Bs.z' (Fin.last P.r) x.2 *
        (Q.zetaL P.k P.r Bs.z Bs.z' (Fin.last P.r) x.2)⁻¹) := by ring
      _ = _ := by rw [hss, mul_inv_cancel₀ hζ, one_mul, mul_one]
  have e2 : ∀ t : ℕ, ((L.Di ^ t * TL.cst L st y * L.D ^ t).1 Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2 =
      (dZ Bs.z Bs.z' h)⁻¹ ^ t • s •
        Q.resG P.k P.r (Fin.last P.r) (B.JF Bs (Q.CV P.k P.r y fun g => dZ Bs.z Bs.z' g ^ t • F g)) x.1 x.2 := by
    intro t
    have r1 : Top.IsRadOf P Bs ((L.D ^ t).1 Φ) (fun g => dZ Bs.z Bs.z' g ^ t • F g) := by
      intro x' hx'
      rw [mulAt_pow (act_fns hL hx').2.2.1 t Φ, hΦ x' hx']
      simp only [Q.resG]
      rw [jf_mul_det, smul_comm]
    have r2 := rad_cap hD y (cpt_mul hF (hφ t)) r1 x hx
    rw [hC y hy] at r2
    refine (mulAt_pow (act_fns hL hx).2.2.2 t ((TL.cst L st y).1 ((L.D ^ t).1 Φ))).trans ?_
    rw [r2]
    simp only [Q.resG]
    rw [JCx2.bc_JF_smul, smul_comm s]
  have e3 : ((TL.bM L st y).1 Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2 =
      -∑ t : Fin (P.r + 2), ((F7.lagCo (fun j : Fin (P.r + 2) => ((j : ℕ) : ℝ)) t : ℝ) : ℂ) •
        ((L.Di ^ (t : ℕ) * TL.cst L st y * L.D ^ (t : ℕ)).1 Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2 := by
    let ev : RA P Bs →ₗ[ℂ] (Wq →L[ℂ] Wp) :=
      { toFun := fun a => (a.1 Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have := congrArg ev hB
    rw [map_neg, map_sum] at this
    simp only [map_smul] at this
    exact this
  have e4 : dZ Bs.z Bs.z' h ^ P.r • B.JF Bs (B.opApply Θ F) h =
      -∑ t : Fin (P.r + 2), ((F7.lagCo (fun j : Fin (P.r + 2) => ((j : ℕ) : ℝ)) t : ℝ) : ℂ) •
        (dZ Bs.z Bs.z' h ^ (P.r + 1 - (t : ℕ)) •
          B.JF Bs (Q.CV P.k P.r y fun g => dZ Bs.z Bs.z' g ^ (t : ℕ) • F g) h) := by
    have hj := (jf_sum Bs Finset.univ (fun (t : Fin (P.r + 2)) g =>
      ((F7.lagCo (fun j : Fin (P.r + 2) => ((j : ℕ) : ℝ)) t : ℝ) : ℂ) • (dZ Bs.z Bs.z' g ^ (P.r + 1 - (t : ℕ)) •
        Q.CV P.k P.r y (fun g => dZ Bs.z Bs.z' g ^ (t : ℕ) • F g) g))
      (fun t => PBN.cpt_smul Bs _ (cpt_mul (cpt_cap (cpt_mul hF (hφ t)) y) (hφ _))) (TLB.wCell_om Bs hx)).2
    simp only [JCx2.bc_JF_smul, jf_mul_det] at hj
    rw [← hj, ← jf_mul_det, ← neg_one_smul ℂ, ← JCx2.bc_JF_smul]
    refine PBN.jf_congr_pos Bs (fun g hg => ?_) hdom
    rw [hG F hF.1 g hg.1 (dZ_ne hg), hap F g hg.1 Set.univ isOpen_univ trivial (by rw [Set.inter_univ]; exact hF.1)]
    simp only [neg_smul, Finset.sum_neg_distrib, smul_neg, one_smul]
  rw [e1, e3]
  simp only [e2, Q.resG]
  rw [← hh, ← inv_smul_smul₀ (pow_ne_zero P.r hD0) (B.JF Bs (B.opApply Θ F) h), e4]
  simp only [smul_neg, Finset.smul_sum, smul_smul, neg_inj]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  have ht : (t : ℕ) ≤ P.r + 1 := Nat.lt_succ_iff.1 t.isLt
  rw [pow_sub₀ _ hD0 ht, inv_pow, pow_succ]
  field_simp
  rw [pow_two, hss, one_mul]
end radial
end
end GlobalTheory.HatNF.MirrorLift
end
section
namespace GlobalTheory.HatNF.MirrorLift
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open scoped ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
theorem polyLift_rhv : ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq) (X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π') (μ : Measure (Mt P.k P.r)) (L : LevelData (RA P Bs) P.r) (st : Start (RA P Bs)) (l0 : ℕ) (d : Q.NFData P (RA P Bs)), P5.IsData P Bs.z Bs.z' Bs.π Bs.π' X μ L st l0 → IsNF X d → ∀ y : ℝ, PolyLift P Bs (2 * P.r + P.k + 1) (8 * (P.r + 1) * (2 * P.r + P.k + 1)) (rhv d y) := by
  intro Wp Wq _ _ _ _ _ _ P Bs X μ L st l0 d hD hd y
  let K : Submodule ℂ (RA P Bs) :=
    { carrier := {a | PolyLift P Bs (2 * P.r + P.k + 1) (8 * (P.r + 1) * (2 * P.r + P.k + 1)) a}
      zero_mem' := ⟨[], fun T hT => by simp at hT, TLB.radIs_zero P Bs⟩
      add_mem' := by
        rintro a b ⟨Θ₁, h₁, r₁⟩ ⟨Θ₂, h₂, r₂⟩
        refine ⟨Θ₁ ++ Θ₂, fun T hT => ?_, TLB.radIs_add P Bs ((polyOp_ok _ _ _ _ _ _ _ h₁).1 _)
          ((polyOp_ok _ _ _ _ _ _ _ h₂).1 _) r₁ r₂⟩
        rcases List.mem_append.1 hT with h | h
        · exact h₁ T h
        · exact h₂ T h
      smul_mem' := by
        rintro c a ⟨Θ, h, r⟩
        refine ⟨Θ.map (TLB.smulT c), fun T hT => ?_, TLB.radIs_smul P Bs c r⟩
        obtain ⟨T₀, h₀, rfl⟩ := List.mem_map.1 hT
        obtain ⟨hl, φ, hφ, hc, hc'⟩ := h T₀ h₀
        refine ⟨hl, fun g => c * φ g, by simpa using PartialDerivativeAlgebra.pd_mul (PartialDerivativeAlgebra.pd_const c 0) hφ, fun g => ?_, fun g => ?_⟩
        · show c • T₀.coef g = _
          rw [hc, smul_smul]
        · show (starRingEnd ℂ) c • T₀.coefAdj g = _
          rw [hc', smul_smul, star_mul']
          rfl }
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ∀ (ρ : M.Ty P) (i : Finset.Icc 1 (P.k - 1)), -(M.rho P ρ i : ℝ) ≤ b := by
    obtain ⟨b, hb⟩ := (Set.finite_range fun x : M.Ty P × Finset.Icc 1 (P.k - 1) => -(M.rho P x.1 x.2 : ℝ)).bddAbove
    exact ⟨b, fun ρ i => hb ⟨(ρ, i), rfl⟩⟩
  have hinv : ∀ t : ℝ, b < t → (t : ℂ) ∈ st.inv := by
    intro t ht
    rw [hD.2.2.2.2.2.1]
    intro ρ
    unfold M.xC
    refine Finset.prod_ne_zero_iff.2 fun i hi h0 => ?_
    have h1 := hb ρ ⟨i, hi⟩
    have h2 : t + M.rho P ρ i = 0 := by exact_mod_cast h0
    simp only at h1
    linarith
  refine GlobalTheory.T.rightOperatorDual_mem_of_infinite P _ d K ((fun t : ℝ => (t : ℂ)) '' Set.Ioi (b + 1))
    ((Set.Ioi_infinite _).image Complex.ofReal_injective.injOn) ?_ y
  rintro _ ⟨t, ht, rfl⟩
  have ht' : b + 1 < t := ht
  refine lift_regular hD hd t (hinv t (by linarith)) ?_
  have := hinv (t - 1) (by linarith)
  rwa [Complex.ofReal_sub, Complex.ofReal_one] at this
end
end GlobalTheory.HatNF.MirrorLift
end
section
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.polynomial_lift_dual_operator_combination : ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq) (X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π') (μ : Measure (Mt P.k P.r)) (L : LevelData (RA P Bs) P.r) (st : Start (RA P Bs)) (l0 : ℕ) (d : Q.NFData P (RA P Bs)), P5.IsData P Bs.z Bs.z' Bs.π Bs.π' X μ L st l0 → IsNF X d → ∀ y : ℝ, PolyLift P Bs (2 * P.r + P.k + 1) (8 * (P.r + 1) * (2 * P.r + P.k + 1)) (rhv d y) := by
  first | exact @GlobalTheory.HatNF.MirrorLift.polyLift_rhv | exact GlobalTheory.HatNF.MirrorLift.polyLift_rhv | (intros; apply GlobalTheory.HatNF.MirrorLift.polyLift_rhv <;> assumption)
end
section
namespace GlobalTheory.HatNF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
theorem basicLiftAll_zero : BasicLiftAll (fun _ => 0) := by
  intro Wp Wq _ _ _ _ _ _ P Bs X μ L st l0 d hD hN x hx
  obtain ⟨y, -, h | h | h | h⟩ := hx
  · exact mem_nfSpan_zero_zero_one_of_mem d _ (h ▸ GlobalTheory.T.exists_polyDiffOp_radialPart_eq_shiftedOperator Wp Wq P Bs X μ L st l0 d hD hN y)
  · exact mem_nfSpan_zero_zero_one_of_mem d _ (h ▸ GlobalTheory.T.mirrorTodaRadialOperator_polynomialCoefficient_lift Wp Wq P Bs X μ L st l0 d hD hN y)
  · exact mem_nfSpan_zero_zero_one_of_mem d _ (h ▸ GlobalTheory.T.polyLift_conjLastMinor_mul_radialPairTerm Wp Wq P Bs X μ L st l0 d hD hN y)
  · exact mem_nfSpan_zero_zero_one_of_mem d _ (h ▸ GlobalTheory.T.polynomial_lift_dual_operator_combination Wp Wq P Bs X μ L st l0 d hD hN y)
end GlobalTheory.HatNF
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
set_option maxHeartbeats 1000000
theorem solution : BasicLiftAll (fun _ => 0) := by
  first | exact @GlobalTheory.HatNF.basicLiftAll_zero | exact GlobalTheory.HatNF.basicLiftAll_zero | (intros; apply GlobalTheory.HatNF.basicLiftAll_zero <;> assumption)
