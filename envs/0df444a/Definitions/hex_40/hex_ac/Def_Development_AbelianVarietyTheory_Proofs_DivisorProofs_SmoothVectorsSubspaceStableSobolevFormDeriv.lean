-- Prove2me | Definitions.hex_40.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsSubspaceStableSobolevFormDeriv
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsSubspaceStableSobolevFormDeriv
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T13:35:42.239345+00:00
-- url     : https://prove2.me/theorems/40ac358a-831b-5056-8381-d9c56d9765ca
-- title:
--   Smooth Vectors Subspace Stable Sobolev Form Deriv
-- statement:
--   Definitions and structural lemmas for Smooth Vectors Subspace Stable Sobolev Form Deriv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothVectorsSubspaceStableSobolevFormDeriv.lean

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.UnitarySmVec
open Filter Topology
section Lin
variable {n : ℕ} {Hm : Mt n}
theorem exp_mem (hu : IsUnit Hm.det) {X : Mt n} (hX : X ∈ lieH Hm) (t : ℝ) :
    NormedSpace.exp (t • X) ∈ Formalism.QuantumDeterminants.UH Hm := by
  have hu' : IsUnit Hm := (isUnit_iff_isUnit_det Hm).2 hu
  have e : (t • X)ᴴ = Hm * (-(t • X)) * Hm⁻¹ := by
    have h1 : Xᴴ * Hm = -(Hm * X) := eq_neg_of_add_eq_zero_left hX
    have h2 : Xᴴ = -(Hm * X) * Hm⁻¹ := by rw [← h1, mul_assoc, mul_nonsing_inv _ hu, mul_one]
    rw [conjTranspose_smul, h2]
    simp
  show (NormedSpace.exp (t • X))ᴴ * Hm * NormedSpace.exp (t • X) = Hm
  rw [← Matrix.exp_conjTranspose, e, Matrix.exp_conj _ _ hu', mul_assoc _ Hm⁻¹, nonsing_inv_mul _ hu, mul_one, mul_assoc,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • X)).neg_left, neg_add_cancel, NormedSpace.exp_zero, mul_one]
theorem one_mem : (1 : Mt n) ∈ Formalism.QuantumDeterminants.UH Hm := by
  show (1 : Mt n)ᴴ * Hm * 1 = Hm
  simp
theorem mul_mem {a b : Mt n} (ha : a ∈ Formalism.QuantumDeterminants.UH Hm) (hb : b ∈ Formalism.QuantumDeterminants.UH Hm) : a * b ∈ Formalism.QuantumDeterminants.UH Hm := by
  have ha' : aᴴ * Hm * a = Hm := ha
  have hb' : bᴴ * Hm * b = Hm := hb
  show (a * b)ᴴ * Hm * (a * b) = Hm
  calc (a * b)ᴴ * Hm * (a * b) = bᴴ * (aᴴ * Hm * a) * b := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = Hm := by rw [ha', hb']
def pr {k : ℕ} (Xs : Fin k → Mt n) (t : Fin k → ℝ) : Mt n := (List.ofFn fun i => NormedSpace.exp (t i • Xs i)).prod
theorem pr_zero (Xs : Fin 0 → Mt n) (t : Fin 0 → ℝ) : pr Xs t = 1 := by simp [pr]
theorem pr_succ {k : ℕ} (Xs : Fin (k + 1) → Mt n) (t : Fin (k + 1) → ℝ) :
    pr Xs t = pr (Fin.init Xs) (Fin.init t) * NormedSpace.exp (t (Fin.last k) • Xs (Fin.last k)) := by
  simp only [pr]
  rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]
  rfl
theorem pr_mem (hu : IsUnit Hm.det) : ∀ {k : ℕ} (Xs : Fin k → Mt n), (∀ i, Xs i ∈ lieH Hm) → ∀ t,
    pr Xs t ∈ Formalism.QuantumDeterminants.UH Hm
  | 0, Xs, _, t => by rw [pr_zero]; exact one_mem
  | k + 1, Xs, h, t => by
    rw [pr_succ]
    exact mul_mem (pr_mem hu _ (fun i => h _) _) (exp_mem hu (h _) _)
end Lin
section Fam
variable {n : ℕ} {Hm : Mt n} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {σ : Mt n → (H →L[ℂ] H)}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
def SmFam (Hm : Mt n) (σ : Mt n → (H →L[ℂ] H)) (c : E → H) : Prop :=
  ∀ (k : ℕ) (Xs : Fin k → Mt n), (∀ i, Xs i ∈ lieH Hm) →
    ContDiff ℝ ∞ fun p : (Fin k → ℝ) × E => σ (pr Xs p.1) (c p.2)
theorem SmFam.comp {c : E → H} (hc : SmFam Hm σ c) {φ : F → E} (hφ : ContDiff ℝ ∞ φ) : SmFam Hm σ (fun x => c (φ x)) :=
  fun k Xs h => (hc k Xs h).comp (contDiff_fst.prodMk (hφ.comp contDiff_snd))
theorem SmFam.contDiff (hσ : IsURepOn (Formalism.QuantumDeterminants.UH Hm) σ) {c : E → H} (hc : SmFam Hm σ c) : ContDiff ℝ ∞ c := by
  have h := (hc 0 (fun i => i.elim0) (fun i => i.elim0)).comp
    ((contDiff_const (c := (0 : Fin 0 → ℝ))).prodMk contDiff_id)
  simpa only [Function.comp_def, pr_zero, hσ.1.1, ContinuousLinearMap.one_apply, id] using h
theorem SmFam.hasDerivAt (hσ : IsURepOn (Formalism.QuantumDeterminants.UH Hm) σ) {c : ℝ → H} (hc : SmFam Hm σ c) :
    HasDerivAt c (deriv c 0) 0 :=
  (((hc.contDiff hσ).differentiable (by simp)) 0).hasDerivAt
theorem SmFam.deriv (hσ : IsURepOn (Formalism.QuantumDeterminants.UH Hm) σ) {c : E × ℝ → H} (hc : SmFam Hm σ c) :
    SmFam Hm σ (fun e => deriv (fun s => c (e, s)) 0) := by
  intro k Xs h
  have h1 : ContDiff ℝ ∞ (Function.uncurry fun (p : (Fin k → ℝ) × E) (s : ℝ) => σ (pr Xs p.1) (c (p.2, s))) :=
    (hc k Xs h).comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd))
  have h2 := h1.fderiv_apply (n := ∞) (contDiff_const (c := (0 : ℝ))) (contDiff_const (c := (1 : ℝ))) (by simp)
  convert h2 using 2 with p
  have h3 : HasDerivAt (fun s => c (p.2, s)) (_root_.deriv (fun s => c (p.2, s)) 0) 0 :=
    (hc.comp (contDiff_const.prodMk contDiff_id)).hasDerivAt hσ
  have h4 := ((σ (pr Xs p.1)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
  exact h4.deriv.symm
theorem SmFam.exp (hu : IsUnit Hm.det) (hσ : IsURepOn (Formalism.QuantumDeterminants.UH Hm) σ) {c : E → H} (hc : SmFam Hm σ c) {X : Mt n}
    (hX : X ∈ lieH Hm) : SmFam Hm σ (fun p : E × ℝ => σ (NormedSpace.exp (p.2 • X)) (c p.1)) := by
  intro k Xs h
  have hL : ∀ i, (Fin.snoc Xs X : Fin (k + 1) → Mt n) i ∈ lieH Hm := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hX
    · simpa using h j
  have hφ : ContDiff ℝ ∞ fun p : (Fin k → ℝ) × E × ℝ => ((Fin.snoc p.1 p.2.2 : Fin (k + 1) → ℝ), p.2.1) := by
    refine ContDiff.prodMk (contDiff_pi.2 fun i => ?_) contDiff_snd.fst
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using contDiff_snd.snd
    · simp only [Fin.snoc_castSucc]
      fun_prop
  convert (hc (k + 1) _ hL).comp hφ using 2 with p
  simp only [Function.comp, pr_succ, Fin.init_snoc, Fin.snoc_last]
  rw [hσ.1.2 _ (pr_mem hu _ h _) _ (exp_mem hu hX _)]
  rfl
theorem SmFam.dRep (hu : IsUnit Hm.det) (hσ : IsURepOn (Formalism.QuantumDeterminants.UH Hm) σ) {c : E → H} (hc : SmFam Hm σ c) {X : Mt n}
    (hX : X ∈ lieH Hm) : SmFam Hm σ (fun e => dRep σ X (c e)) :=
  (hc.exp hu hσ hX).deriv hσ
end Fam
end GlobalTheory.UnitarySmVec


