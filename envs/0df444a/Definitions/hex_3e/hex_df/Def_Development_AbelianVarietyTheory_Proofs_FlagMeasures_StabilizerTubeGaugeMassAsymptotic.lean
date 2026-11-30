-- Prove2me | Definitions.hex_3e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerTubeGaugeMassAsymptotic
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerTubeGaugeMassAsymptotic
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T23:52:20.388838+00:00
-- url     : https://prove2.me/theorems/3edfa71c-f763-51be-8d48-b25c82672891
-- title:
--   Stabilizer Tube Gauge Mass Asymptotic
-- statement:
--   Definitions and structural lemmas for Stabilizer Tube Gauge Mass Asymptotic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerTubeGaugeMassAsymptotic.lean

import Mathlib
import Definitions.hex_c6.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushCut
import Definitions.hex_21.hex_1e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushE
import Definitions.hex_a8.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushI
import Definitions.hex_a7.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_PhiDiff
import Definitions.hex_db.hex_56.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_PolarDec
import Definitions.hex_6b.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_TBallMeas
import Definitions.hex_4f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DensityInChart
import Definitions.hex_c2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieAlgebraBesselModelMiddleUnitaryEntries
import Theorems.hex_b3.hex_5d.Thm_Formalism_FourierDecayAlt_P_B2x3_wI_inj
import Theorems.hex_12.hex_2c.Thm_Formalism_FourierDecayAlt_P_B2x3_wI_midx
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_0b.hex_c4.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_mid_wI
import Theorems.hex_80.hex_43.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_sum_mid
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_3f.hex_ee.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_wI_inj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_58.hex_bd.Thm_Formalism_QuantumDeterminants_BruhatBigCell_sum_mid
import Theorems.hex_3c.hex_c3.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_hpk_mul_apply
import Theorems.hex_d7.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_tau_tau
import Theorems.hex_5f.hex_4c.Thm_GlobalTheory_CellLieAlg_exp_fix_iff
import Theorems.hex_ca.hex_64.Thm_GlobalTheory_CellLieAlg_mem_lieE_iff
import Theorems.hex_93.hex_2f.Thm_GlobalTheory_CellLieAlg_mem_lieOf_UWb
import Theorems.hex_36.hex_62.Thm_GlobalTheory_ClosedMatGroup_unrealify_mem_lieOf
import Theorems.hex_97.hex_64.Thm_GlobalTheory_MatHaarDensity_unrealify_sub
import Theorems.hex_35.hex_a4.Thm_PI_RhsWLim_W_DL_apply
import Theorems.hex_4a.hex_ea.Thm_PI_RhsWLim_W_HU_amb_closed
import Theorems.hex_17.hex_f8.Thm_PI_RhsWLim_W_MB_hpk_herm
import Theorems.hex_20.hex_1e.Thm_PI_RhsWLim_W_MB_mid_wI
import Theorems.hex_7d.hex_2f.Thm_PI_RhsWLim_W_MB_wI_inj
import Theorems.hex_95.hex_72.Thm_PI_RhsWLim_W_MB_wI_midx
import Theorems.hex_2e.hex_d6.Thm_PI_RhsWLim_W_opGen_c
import Theorems.hex_95.hex_dd.Thm_PI_RhsWLim_W_opGen_y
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
attribute [local simp] PI.RhsWLim.W.DL_apply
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
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open PI.RhsWLim PI.RhsWLim.W
namespace GlobalTheory.StabTube
variable {k r : ℕ}
abbrev pw (k r : ℕ) : Fin (2 * r + k + 1) := wI k r (Fin.last k)
abbrev Kw (k r : ℕ) : Set (Mat k r) := UWset k r (wLast k r)
theorem mem_Kw {g : Mat k r} : g ∈ Kw k r ↔ g ∈ UWb k r ∧ g *ᵥ wLast k r = wLast k r :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
theorem isMatGroup_UWb : PI.IsMatGroup (UWb k r) :=
  ⟨HU.amb_closed, HU.uwb_one, fun _ ha _ hb => HU.uwb_mul ha hb,
    fun a ha => ⟨HU.uwb_inv ha, Matrix.mul_nonsing_inv a (HU.uwb_unit ha)⟩⟩
theorem isMatGroup_Kw : PI.IsMatGroup (Kw k r) := by
  refine ⟨?_, mem_Kw.2 ⟨HU.uwb_one, Matrix.one_mulVec _⟩, fun a ha b hb => ?_, fun a ha => ?_⟩
  · have : Kw k r = UWb k r ∩ {g | g *ᵥ wLast k r = wLast k r} := Set.ext fun _ => mem_Kw
    rw [this]
    exact isMatGroup_UWb.1.inter (isClosed_eq (continuous_id.matrix_mulVec continuous_const) continuous_const)
  · rw [mem_Kw] at *
    exact ⟨HU.uwb_mul ha.1 hb.1, by rw [← Matrix.mulVec_mulVec, hb.2, ha.2]⟩
  · rw [mem_Kw] at *
    have hu := HU.uwb_unit ha.1
    refine ⟨⟨HU.uwb_inv ha.1, ?_⟩, Matrix.mul_nonsing_inv a hu⟩
    conv_lhs => rw [← ha.2]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
theorem mem_lieE_iff {m : ℕ} {S : Set (Matrix (Fin m) (Fin m) ℂ)} (hS : PI.IsMatGroup S)
    (x : EuclideanSpace ℝ (Fin m × Fin m × Bool)) : x ∈ lieE S ↔ unrealify x ∈ lieOf S := by
  refine ⟨fun h => GlobalTheory.ClosedMatGroup.unrealify_mem_lieOf hS h, fun h => ?_⟩
  refine Submodule.subset_span ⟨unrealify x, h, ?_⟩
  ext ⟨i, j, b⟩
  cases b <;> rfl
theorem mem_lieOf_Kw (X : Mat k r) : X ∈ lieOf (Kw k r) ↔ X ∈ lieOf (UWb k r) ∧ ∀ i, X i (pw k r) = 0 := by
  rw [← GlobalTheory.CellLieAlg.exp_fix_iff X (pw k r)]
  exact ⟨fun h => ⟨fun t => (mem_Kw.1 (h t)).1, fun t => (mem_Kw.1 (h t)).2⟩,
    fun h t => mem_Kw.2 ⟨h.1 t, h.2 t⟩⟩
theorem mem_lieOf_UWb (X : Mat k r) : X ∈ lieOf (UWb k r) ↔
    (∀ i j, star (HU.sgn k r j * X (HU.tau k r j) i) + HU.sgn k r i * X (HU.tau k r i) j = 0) ∧
      ∀ i j, ¬ (MB.mid k r i ∧ MB.mid k r j) → X i j = 0 := by
  refine (GlobalTheory.CellLieAlg.mem_lieOf_UWb k r X).trans (and_congr_left fun _ => ?_)
  change Xᴴ * Hpk k r + Hpk k r * X = 0 ↔ _
  have e : Xᴴ * Hpk k r = (Hpk k r * X)ᴴ := by rw [conjTranspose_mul, MB.hpk_herm]
  rw [e, ← Matrix.ext_iff]
  simp only [Matrix.add_apply, conjTranspose_apply, HU.hpk_mul_apply, Matrix.zero_apply]
theorem tau_mid {i : Fin (2 * r + k + 1)} (hi : MB.mid k r i) : HU.tau k r i = i := by
  apply Fin.ext
  simp only [HU.tau]
  rw [if_neg (by have := hi.1; have := hi.2; omega)]
theorem tau_not_mid {i : Fin (2 * r + k + 1)} (hi : ¬ MB.mid k r i) : ¬ MB.mid k r (HU.tau k r i) := fun h => by
  have := tau_mid h
  rw [HU.tau_tau] at this
  exact hi (this ▸ h)
theorem sgn_pw : HU.sgn k r (pw k r) = -1 := by simp [HU.sgn, wI]
theorem mid_cases {i : Fin (2 * r + k + 1)} (hi : MB.mid k r i) :
    (∃ a : Fin k, i = wI k r a.castSucc) ∨ i = pw k r := by
  rw [← MB.wI_midx hi]
  rcases Fin.eq_castSucc_or_eq_last (MB.midx hi) with ⟨a, h⟩ | h
  · exact Or.inl ⟨a, by rw [h]⟩
  · exact Or.inr (by rw [h])
theorem wc_ne (a : Fin k) : wI k r a.castSucc ≠ pw k r := fun h => Fin.castSucc_ne_last a (MB.wI_inj h)
theorem sgn_wc (a : Fin k) : HU.sgn k r (wI k r a.castSucc) = 1 := by
  have := a.isLt
  exact if_neg (by simp only [wI, Fin.val_castSucc]; omega)
theorem gen_off (q : TrE k) {i j : Fin (2 * r + k + 1)} (hi : i ≠ pw k r) (hj : j ≠ pw k r) :
    opGen k r q i j = 0 := by
  have hi' : i.val ≠ r + k := fun h => hi (Fin.ext h)
  have hj' : j.val ≠ r + k := fun h => hj (Fin.ext h)
  simp [opGen, hi', hj']
theorem gen_out (q : TrE k) (i j : Fin (2 * r + k + 1)) (h : ¬ (MB.mid k r i ∧ MB.mid k r j)) :
    opGen k r q i j = 0 := by
  unfold opGen
  simp only [MB.mid] at h
  split_ifs <;> first | rfl | (exfalso; omega)
theorem gen_wc (q : TrE k) (a : Fin k) : opGen k r q (pw k r) (wI k r a.castSucc) = star (opBeta k q a) := by
  simp [opGen, wI, a.isLt]
theorem gen_mem (q : TrE k) : opGen k r q ∈ lieOf (UWb k r) := by
  refine (mem_lieOf_UWb _).2 ⟨fun i j => ?_, gen_out q⟩
  by_cases hi : MB.mid k r i
  · by_cases hj : MB.mid k r j
    · rw [tau_mid hi, tau_mid hj]
      rcases mid_cases hi with ⟨a, rfl⟩ | rfl <;> rcases mid_cases hj with ⟨b, rfl⟩ | rfl
      · simp [gen_off q (wc_ne _) (wc_ne _)]
      · simp [sgn_pw, sgn_wc, gen_wc, opGen_y]
      · simp [sgn_pw, sgn_wc, gen_wc, opGen_y]
      · simp [sgn_pw, opGen_c]
    · rw [gen_out q _ i fun h => tau_not_mid hj h.1, gen_out q _ j fun h => hj h.2]; simp
  · rw [gen_out q _ i fun h => hi h.2, gen_out q _ j fun h => tau_not_mid hi h.1]; simp
theorem row_zero {X : Mat k r} (hX : X ∈ lieOf (Kw k r)) (j : Fin (2 * r + k + 1)) : X (pw k r) j = 0 := by
  obtain ⟨h1, h2⟩ := (mem_lieOf_Kw X).1 hX
  have := ((mem_lieOf_UWb X).1 h1).1 (pw k r) j
  rw [h2, tau_mid (MB.mid_wI _), sgn_pw] at this
  simpa using this
theorem sum_mid (f : Fin (2 * r + k + 1) → ℝ) (hf : ∀ i, ¬ MB.mid k r i → f i = 0) :
    ∑ i, f i = ∑ a : Fin k, f (wI k r a.castSucc) + f (pw k r) := by
  rw [← Fin.sum_univ_castSucc (fun m => f (wI k r m))]
  exact (Fintype.sum_of_injective (wI k r) (fun _ _ => MB.wI_inj) _ _
    (fun i hi => hf i fun h => hi ⟨_, MB.wI_midx h⟩) fun _ => rfl).symm
def genE (k r : ℕ) : TrE k →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool) where
  toFun q := WithLp.toLp 2 (realifyFun (opGen k r q))
  map_add' q q' := by
    have : opGen k r (q + q') = opGen k r q + opGen k r q' := (opGenLin k r).map_add q q'
    ext ⟨i, j, b⟩
    cases b <;> simp [realifyFun, this]
  map_smul' c q := by
    have : opGen k r (c • q) = c • opGen k r q := (opGenLin k r).map_smul c q
    ext ⟨i, j, b⟩
    cases b <;> simp [realifyFun, this]
theorem unrealify_genE (q : TrE k) : unrealify (genE k r q) = opGen k r q := rfl
theorem normSq_beta (q : TrE k) (a : Fin k) :
    Complex.normSq (opBeta k q a) = (q (some (a, true)) ^ 2 + q (some (a, false)) ^ 2) / 2 := by
  rw [opBeta, map_div₀, Complex.normSq_add_mul_I, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num), add_comm]
theorem norm_genE (q : TrE k) : ‖genE k r q‖ ^ 2 = ‖q‖ ^ 2 := by
  have e : ‖genE k r q‖ ^ 2 = ∑ i, ∑ j, Complex.normSq (opGen k r q i j) := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [genE, realifyFun, Complex.normSq_apply]
    ring
  have h1 : ∀ a : Fin k, ∑ j, Complex.normSq (opGen k r q (wI k r a.castSucc) j) = Complex.normSq (opBeta k q a) := by
    intro a
    rw [Finset.sum_eq_single (pw k r) (fun j _ hj => by rw [gen_off q (wc_ne a) hj, map_zero]) (by simp), opGen_y]
  rw [e, sum_mid _ fun i hi => Finset.sum_eq_zero fun j _ => by rw [gen_out q i j fun h => hi h.1, map_zero],
    sum_mid (fun j => Complex.normSq (opGen k r q (pw k r) j)) fun j hj => by
      rw [gen_out q _ j fun h => hj h.2, map_zero],
    EuclideanSpace.norm_sq_eq, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [h1, gen_wc, opGen_c, Complex.star_def, Complex.normSq_conj, normSq_beta, Fintype.sum_bool,
    Real.norm_eq_abs, sq_abs, map_mul, Complex.normSq_I, Complex.normSq_ofReal, ← Finset.sum_div]
  ring
theorem inner_genE (q : TrE k) (A : lieE (Kw k r)) : inner ℝ (genE k r q) (A : EuclideanSpace ℝ _) = 0 := by
  have hA := (mem_lieE_iff isMatGroup_Kw _).1 A.2
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun ⟨i, j, b⟩ _ => ?_
  by_cases h : i = pw k r ∨ j = pw k r
  · have h0 : unrealify (A : EuclideanSpace ℝ _) i j = 0 := by
      rcases h with rfl | rfl
      · exact row_zero hA j
      · exact ((mem_lieOf_Kw _).1 hA).2 i
    have : (A : EuclideanSpace ℝ _) (i, j, b) = 0 := by
      cases b
      · exact congrArg Complex.re h0
      · exact congrArg Complex.im h0
    rw [this, inner_zero_right]
  · rw [not_or] at h
    have : genE k r q (i, j, b) = 0 := by
      cases b <;> simp [genE, realifyFun, gen_off q h.1 h.2]
    rw [this, inner_zero_left]
theorem genE_mem (q : TrE k) : genE k r q ∈ lieE (UWb k r) := (mem_lieE_iff isMatGroup_UWb _).2 (gen_mem q)
theorem lieK_le : lieE (Kw k r) ≤ lieE (UWb k r) := fun _ hx =>
  (mem_lieE_iff isMatGroup_UWb _).2 ((mem_lieOf_Kw _).1 ((mem_lieE_iff isMatGroup_Kw _).1 hx)).1
def tang (k r : ℕ) : TrE k × lieE (Kw k r) →ₗ[ℝ] lieE (UWb k r) :=
  ((genE k r).codRestrict _ genE_mem).coprod (Submodule.inclusion lieK_le)
theorem coe_tang (v : TrE k × lieE (Kw k r)) :
    (tang k r v : EuclideanSpace ℝ _) = genE k r v.1 + (v.2 : EuclideanSpace ℝ _) := rfl
theorem norm_tang (v : TrE k × lieE (Kw k r)) : ‖tang k r v‖ ^ 2 = ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 := by
  rw [← Submodule.norm_coe, coe_tang, norm_add_sq_real, inner_genE, norm_genE, Submodule.norm_coe]
  ring
theorem unrealify_sub {m : ℕ} (x y : EuclideanSpace ℝ (Fin m × Fin m × Bool)) :
    unrealify (x - y) = unrealify x - unrealify y := by
  ext i j; apply Complex.ext <;> simp [unrealify]
theorem tang_surjective : Function.Surjective (tang k r) := by
  intro Y
  obtain ⟨h1, h2⟩ := (mem_lieOf_UWb _).1 ((mem_lieE_iff isMatGroup_UWb _).1 Y.2)
  set M := unrealify (Y : EuclideanSpace ℝ (Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool)) with hM
  let q : TrE k := WithLp.toLp 2 fun o => match o with
    | none => (M (pw k r) (pw k r)).im
    | some (a, b) => Real.sqrt 2 * (if b then (M (wI k r a.castSucc) (pw k r)).im else (M (wI k r a.castSucc) (pw k r)).re)
  have hq : ∀ i, M i (pw k r) = opGen k r q i (pw k r) := by
    intro i
    by_cases hi : MB.mid k r i
    · rcases mid_cases hi with ⟨a, rfl⟩ | rfl
      · have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by simp
        rw [opGen_y, opBeta, eq_div_iff hs]
        apply Complex.ext <;> simp [q, mul_comm]
      · have := congrArg Complex.re (h1 (pw k r) (pw k r))
        rw [tau_mid (MB.mid_wI _), sgn_pw] at this
        rw [opGen_c]
        apply Complex.ext
        · simp at this ⊢; linarith
        · simp [q]
    · rw [h2 i _ fun h => hi h.1, gen_out q i _ fun h => hi h.1]
  have hA : (Y : EuclideanSpace ℝ _) - genE k r q ∈ lieE (Kw k r) := by
    refine (mem_lieE_iff isMatGroup_Kw _).2 ((mem_lieOf_Kw _).2
      ⟨(mem_lieE_iff isMatGroup_UWb _).1 (Submodule.sub_mem _ Y.2 (genE_mem q)), fun i => ?_⟩)
    rw [unrealify_sub, unrealify_genE, Matrix.sub_apply, ← hM, hq, sub_self]
  exact ⟨(q, ⟨_, hA⟩), Subtype.ext (by rw [coe_tang]; exact add_sub_cancel _ _)⟩
theorem measurePreserving_of_norm {A B D : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D] (f : A × B →ₗ[ℝ] D)
    (hf : ∀ v, ‖f v‖ ^ 2 = ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) (hs : Function.Surjective f) :
    Function.Injective f ∧ MeasurePreserving f (volume.prod volume) volume := by
  let J : WithLp 2 (A × B) →ₗᵢ[ℝ] D :=
    { toFun := fun p => f (p.fst, p.snd)
      map_add' := fun p q => by rw [← map_add]; rfl
      map_smul' := fun c p => by rw [← map_smul]; rfl
      norm_map' := fun p => by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
        exact hf _ }
  have hJ : Function.Surjective J := fun Y => by
    obtain ⟨v, hv⟩ := hs Y
    exact ⟨WithLp.toLp 2 v, hv⟩
  exact ⟨fun v w h => WithLp.toLp_injective 2 (J.injective (a₁ := WithLp.toLp 2 v) (a₂ := WithLp.toLp 2 w) h),
    (LinearIsometryEquiv.ofSurjective _ hJ).measurePreserving.comp (WithLp.volume_preserving_toLp _ _)⟩
theorem tang_injective : Function.Injective (tang k r) :=
  (measurePreserving_of_norm _ norm_tang tang_surjective).1
def tangEquiv (k r : ℕ) : (TrE k × lieE (Kw k r)) ≃L[ℝ] lieE (UWb k r) :=
  (LinearEquiv.ofBijective _ ⟨tang_injective, tang_surjective⟩).toContinuousLinearEquiv
def chart (k r : ℕ) (v : TrE k × lieE (Kw k r)) : Mat k r :=
  NormedSpace.exp (opGen k r v.1) * NormedSpace.exp (unrealify (v.2 : EuclideanSpace ℝ _))
end GlobalTheory.StabTube


