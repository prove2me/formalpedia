-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Loc.rootConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:30:17.827481+00:00
-- url     : https://prove2.me/submissions/29a53a43-0de7-4aa6-af52-6b4c5d28c344

import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
import Definitions.hex_f6.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_RootConj
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_a1.hex_66.Thm_GlobalTheory_JHMult_Step_not_le
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets UpperTheory.ConvolutionTheory.Loc
section SlopeTestRemainingChoices
variable {E : Type} [Field E] {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {n : ℕ}
private lemma Bd.add {v : Valuation E Γ} {X Y : Matrix (Fin n) (Fin n) E} {c : Γ} (hX : Bd v X c) (hY : Bd v Y c) :
    Bd v (X + Y) c := fun i j => by
  rw [Matrix.add_apply]; exact v.map_add_le (hX i j) (hY i j)
private lemma Bd.mul {v : Valuation E Γ} {X Y : Matrix (Fin n) (Fin n) E} {c d : Γ} (hX : Bd v X c) (hY : Bd v Y d) :
    Bd v (X * Y) (c * d) := fun i j => by
  rw [Matrix.mul_apply]
  refine v.map_sum_le fun k _ => ?_
  rw [v.map_mul]
  exact mul_le_mul' (hX i k) (hY k j)
private lemma Bd.mono {v : Valuation E Γ} {X : Matrix (Fin n) (Fin n) E} {c d : Γ} (hX : Bd v X c) (h : c ≤ d) :
    Bd v X d := fun i j => (hX i j).trans h
private lemma Bd.one (v : Valuation E Γ) : Bd v (1 : Matrix (Fin n) (Fin n) E) 1 := fun i j => by
  rw [Matrix.one_apply]; split_ifs <;> simp
private lemma val_nat_le (v : Valuation E Γ) (m : ℕ) : v (m : E) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ]; exact v.map_add_le ih (by simp)
private lemma Bd.nsmul {v : Valuation E Γ} {X : Matrix (Fin n) (Fin n) E} {c : Γ} (hX : Bd v X c) (m : ℕ) :
    Bd v ((m : E) • X) c := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul, v.map_mul]
  simpa using mul_le_mul' (val_nat_le v m) (hX i j)
private lemma Bd.pow_sub {v : Valuation E Γ} {B : Matrix (Fin n) (Fin n) E} {r : Γ} (hr : r ≤ 1)
    (hB : Bd v (B - 1) r) (m : ℕ) : Bd v (B ^ m - 1) r := by
  induction m with
  | zero => intro i j; simp
  | succ m ih =>
    have h1 : Bd v (B ^ m - 1 + 1) 1 := (ih.mono hr).add (Bd.one v)
    have h2 := (hB.mul h1).mono (mul_one r).le
    have e : B ^ (m + 1) - 1 = (B - 1) * (B ^ m - 1 + 1) + (B ^ m - 1) := by
      rw [pow_succ']; noncomm_ring
    rw [e]; exact h2.add ih
private lemma Bd.tele {v : Valuation E Γ} {A B g : Matrix (Fin n) (Fin n) E} {r c : Γ} (hr : r ≤ 1)
    (hA : Bd v (A - 1) r) (hB : Bd v (B - 1) r) (hh : Bd v (A * g - g * B) c) (m : ℕ) :
    Bd v (A ^ m * g - g * B ^ m - (m : E) • (A * g - g * B)) (r * c) := by
  induction m with
  | zero => intro i j; simp
  | succ m ih =>
    have hrc : r * c ≤ c := by simpa using mul_le_mul' hr (le_refl c)
    have h1 := hA.mul ((ih.mono hrc).add (hh.nsmul m))
    have h2 := (hh.mul (hB.pow_sub hr m)).mono (mul_comm c r).le
    have e : A ^ (m + 1) * g - g * B ^ (m + 1) - ((m + 1 : ℕ) : E) • (A * g - g * B) =
        (A - 1) * (A ^ m * g - g * B ^ m - (m : E) • (A * g - g * B) + (m : E) • (A * g - g * B)) +
          (A * g - g * B) * (B ^ m - 1) + (A ^ m * g - g * B ^ m - (m : E) • (A * g - g * B)) := by
      rw [Nat.cast_succ, add_smul, one_smul, pow_succ', pow_succ']
      generalize (m : E) • (A * g - g * B) = Z
      noncomm_ring
    rw [e]; exact (h1.add h2).add ih
private lemma intertwine (v : Valuation E Γ) {A B g : Matrix (Fin n) (Fin n) E} {r : Γ} {q : ℕ} (hq : r < v (q : E))
    (hA : Bd v (A - 1) r) (hB : Bd v (B - 1) r) (h : A ^ q * g = g * B ^ q) : A * g = g * B := by
  rw [← sub_eq_zero]
  ext i0 j0
  obtain ⟨⟨i, j⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n × Fin n))
    (fun p => v ((A * g - g * B) p.1 p.2)) ⟨(i0, j0), Finset.mem_univ _⟩
  have hh : Bd v (A * g - g * B) (v ((A * g - g * B) i j)) := fun a b => hmax (a, b) (Finset.mem_univ _)
  have ht := Bd.tele (hq.le.trans (val_nat_le v q)) hA hB hh q i j
  rw [h, sub_self, zero_sub, Matrix.neg_apply, v.map_neg, Matrix.smul_apply, smul_eq_mul, v.map_mul] at ht
  have h0 : v ((A * g - g * B) i j) = 0 := by
    by_contra hne
    exact absurd ht (not_le.2 (mul_lt_mul_of_pos_right hq (zero_lt_iff.2 hne)))
  have := hh i0 j0
  rw [h0, le_zero_iff, v.zero_iff] at this
  simpa using this
end SlopeTestRemainingChoices
end

set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets UpperTheory.ConvolutionTheory.Loc
namespace UpperTheory.ConvolutionTheory.Loc
theorem _root_.solution :
    ∀ (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] (n : ℕ) (q : ℕ) (r : ValueGroupWithZero E), r < valuation E (q : E) →
      ∀ u ∈ ball n r, ∀ u' ∈ ball n r, ∀ g : GL (Fin n) E, g⁻¹ * u ^ q * g = u' ^ q → g⁻¹ * u * g = u' := by
  intro E _ _ _ _ n q r hq u hu u' hu' g h
  have h1 : u ^ q * g = g * u' ^ q := by rw [← h]; group
  have h2 : (u : Matrix (Fin n) (Fin n) E) * g = g * u' :=
    intertwine (valuation E) hq (fun i j => hu i j) (fun i j => hu' i j)
      (by simpa using congrArg Units.val h1)
  have h3 : u * g = g * u' := Units.ext (by simpa using h2)
  rw [mul_assoc, h3]; group
end UpperTheory.ConvolutionTheory.Loc
