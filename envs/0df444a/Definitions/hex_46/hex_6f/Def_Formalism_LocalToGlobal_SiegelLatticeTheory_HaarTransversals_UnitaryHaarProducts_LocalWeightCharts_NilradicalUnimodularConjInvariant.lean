-- Prove2me | Definitions.hex_46.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilradicalUnimodularConjInvariant
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilradicalUnimodularConjInvariant
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T18:08:26.980472+00:00
-- url     : https://prove2.me/theorems/466fcd03-c405-5633-8219-a753b5d9d998
-- title:
--   Nilradical Unimodular Conj Invariant
-- statement:
--   Definitions and structural lemmas for Nilradical Unimodular Conj Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NilradicalUnimodularConjInvariant.lean

import Definitions.hex_1b.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_StarOfInv
import Definitions.hex_9b.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ProductDecompositionHolds
import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_00.hex_77.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_hpk_row
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
import Theorems.hex_0b.hex_2d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_nset_iff
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
import Theorems.hex_14.hex_0f.Thm_WlocSk_Grp_inv_mem
import Theorems.hex_b9.hex_3b.Thm_WlocSk_HM_uw_clsub
import Theorems.hex_18.hex_fc.Thm_WlocSk_UnitaryGroupBasics_hpk_row
import Theorems.hex_a8.hex_8c.Thm_WlocSk_UnitaryGroupBasics_isUnit_of_uh
import Theorems.hex_ca.hex_30.Thm_WlocSk_UnitaryGroupBasics_nset_iff
import Theorems.hex_f5.hex_6d.Thm_subgroup_hypothesis_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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


set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology Filter
open scoped ENNReal NNReal Pointwise
namespace WlocSk.HM
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
abbrev GN (k r : ℕ) := Grp (Nset k r : Set (Mx k r)) n_clsub
def conjE (a : Mx k r) (ha : IsUnit a.det) (h1 : ∀ g ∈ Nset k r, a⁻¹ * g * a ∈ Nset k r)
    (h2 : ∀ g ∈ Nset k r, a * g * a⁻¹ ∈ Nset k r) : GN k r ≃* GN k r where
  toFun g := Grp.mk (a⁻¹ * g.val * a) (h1 _ g.mem)
  invFun g := Grp.mk (a * g.val * a⁻¹) (h2 _ g.mem)
  left_inv g := Grp.ext' (by
    show a * (a⁻¹ * g.val * a) * a⁻¹ = g.val
    calc a * (a⁻¹ * g.val * a) * a⁻¹ = (a * a⁻¹) * g.val * (a * a⁻¹) := by simp only [Matrix.mul_assoc]
      _ = g.val := by rw [Matrix.mul_nonsing_inv a ha, Matrix.one_mul, Matrix.mul_one])
  right_inv g := Grp.ext' (by
    show a⁻¹ * (a * g.val * a⁻¹) * a = g.val
    calc a⁻¹ * (a * g.val * a⁻¹) * a = (a⁻¹ * a) * g.val * (a⁻¹ * a) := by simp only [Matrix.mul_assoc]
      _ = g.val := by rw [Matrix.nonsing_inv_mul a ha, Matrix.one_mul, Matrix.mul_one])
  map_mul' g g' := Grp.ext' (by
    show a⁻¹ * (g.val * g'.val) * a = (a⁻¹ * g.val * a) * (a⁻¹ * g'.val * a)
    calc a⁻¹ * (g.val * g'.val) * a = a⁻¹ * g.val * (a * a⁻¹) * g'.val * a := by
          rw [Matrix.mul_nonsing_inv a ha, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (a⁻¹ * g.val * a) * (a⁻¹ * g'.val * a) := by simp only [Matrix.mul_assoc])
def wt (k r : ℕ) (i : Fin (2 * r + k + 1)) : ℤ :=
  if i.val < r then (r : ℤ) - i.val else if i.val ≤ r + k then 0 else (r : ℤ) + k - i.val
def NWtUpper : Prop :=
  ∀ (k r : ℕ) (m : Mx k r), m ∈ Nset k r → ∀ i j : Fin (2 * r + k + 1),
    wt k r i ≤ wt k r j → m i j = if i = j then 1 else 0
lemma wt_tau (i : Fin (2 * r + k + 1)) : wt k r (tau k r i) = - wt k r i := by
  unfold wt tau
  simp only
  split_ifs <;> omega
lemma diag_uh (a : Fin (2 * r + k + 1) → ℂ) (ha : ∀ i, star (a i) * a (tau k r i) = 1) :
    (diagonal a)ᴴ * Hpk k r * diagonal a = Hpk k r := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, hpk_row]
  by_cases hj : j = tau k r i
  · subst hj
    simp only [Pi.star_apply, ite_true]
    linear_combination (sgn k r i) * ha i
  · simp [hj]
lemma diag_conj_n (a b : Fin (2 * r + k + 1) → ℂ) (hab : ∀ i, a i * b i = 1)
    (ha : ∀ i, star (a i) * a (tau k r i) = 1) (hb : ∀ i, star (b i) * b (tau k r i) = 1)
    {g : Mx k r} (hg : g ∈ Nset k r) : diagonal a * g * diagonal b ∈ Nset k r := by
  rw [nset_iff] at hg ⊢
  obtain ⟨hU, hc⟩ := hg
  have hU' : gᴴ * Hpk k r * g = Hpk k r := hU
  refine ⟨?_, fun i j hj hi => ?_⟩
  · show (diagonal a * g * diagonal b)ᴴ * Hpk k r * (diagonal a * g * diagonal b) = Hpk k r
    calc (diagonal a * g * diagonal b)ᴴ * Hpk k r * (diagonal a * g * diagonal b)
        = (diagonal b)ᴴ * (gᴴ * ((diagonal a)ᴴ * Hpk k r * diagonal a) * g) * diagonal b := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Hpk k r := by rw [diag_uh a ha, hU', diag_uh b hb]
  · rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hc i j hj hi]
    by_cases h : i = j
    · subst h; simp [hab]
    · simp [h]
def dv (k r : ℕ) (t : ℝ) (i : Fin (2 * r + k + 1)) : ℂ := ((t ^ wt k r i : ℝ) : ℂ)
def dvi (k r : ℕ) (t : ℝ) (i : Fin (2 * r + k + 1)) : ℂ := ((t ^ (- wt k r i) : ℝ) : ℂ)
lemma dvi_dv {t : ℝ} (ht : t ≠ 0) (i : Fin (2 * r + k + 1)) : dvi k r t i * dv k r t i = 1 := by
  unfold dv dvi
  rw [← Complex.ofReal_mul, ← zpow_add₀ ht, neg_add_cancel, zpow_zero, Complex.ofReal_one]
lemma dv_dvi {t : ℝ} (ht : t ≠ 0) (i : Fin (2 * r + k + 1)) : dv k r t i * dvi k r t i = 1 := by
  rw [mul_comm]; exact dvi_dv ht i
lemma star_ofReal' (x : ℝ) : star (x : ℂ) = x := Complex.conj_ofReal x
lemma dv_form {t : ℝ} (ht : t ≠ 0) (i : Fin (2 * r + k + 1)) :
    star (dv k r t i) * dv k r t (tau k r i) = 1 := by
  unfold dv
  rw [star_ofReal', wt_tau, ← Complex.ofReal_mul, ← zpow_add₀ ht, add_neg_cancel, zpow_zero, Complex.ofReal_one]
lemma dvi_form {t : ℝ} (ht : t ≠ 0) (i : Fin (2 * r + k + 1)) :
    star (dvi k r t i) * dvi k r t (tau k r i) = 1 := by
  unfold dvi
  rw [star_ofReal', wt_tau, neg_neg, ← Complex.ofReal_mul, ← zpow_add₀ ht, neg_add_cancel, zpow_zero,
    Complex.ofReal_one]
lemma dg_left_inv {t : ℝ} (ht : t ≠ 0) : diagonal (dvi k r t) * diagonal (dv k r t) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  exact dvi_dv ht i
lemma dg_inv {t : ℝ} (ht : t ≠ 0) : (diagonal (dv k r t))⁻¹ = diagonal (dvi k r t) :=
  Matrix.inv_eq_left_inv (dg_left_inv ht)
lemma dg_unit {t : ℝ} (ht : t ≠ 0) : IsUnit (diagonal (dv k r t)).det :=
  Matrix.isUnit_det_of_left_inverse (dg_left_inv ht)
def tn (n : ℕ) : ℝ := (n : ℝ) + 1
lemma tn_ne (n : ℕ) : tn n ≠ 0 := by unfold tn; positivity
def dE (k r : ℕ) (n : ℕ) : GN k r ≃* GN k r :=
  conjE (diagonal (dv k r (tn n))) (dg_unit (tn_ne n))
    (fun g hg => by
      rw [dg_inv (tn_ne n)]
      exact diag_conj_n _ _ (dvi_dv (tn_ne n)) (dvi_form (tn_ne n)) (dv_form (tn_ne n)) hg)
    (fun g hg => by
      rw [dg_inv (tn_ne n)]
      exact diag_conj_n _ _ (dv_dvi (tn_ne n)) (dv_form (tn_ne n)) (dvi_form (tn_ne n)) hg)
def conjW (z : Fin (2 * r + k + 1) → ℂ) (hz : inWb k r z) (hT : 0 < Tz k r z) (h : Mx k r)
    (hh : h ∈ UWset k r z) : GN k r ≃* GN k r :=
  conjE h (isUnit_of_uh hh.1) (fun g hg => ((subgroup_hypothesis_holds k r z 0 hz hT).2.2.2.2 h hh g hg).1)
    (fun g hg => by
      have := ((subgroup_hypothesis_holds k r z 0 hz hT).2.2.2.2 h⁻¹ ((uw_clsub z).inv_mem h hh) g hg).1
      rwa [Matrix.nonsing_inv_nonsing_inv h (isUnit_of_uh hh.1)] at this)
end WlocSk.HM
namespace WlocSk
end WlocSk


