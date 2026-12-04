-- Prove2me | Definitions.hex_51.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemStdLatticeIffIntegralCoords
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_MemStdLatticeIffIntegralCoords
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T14:01:45.872495+00:00
-- url     : https://prove2.me/theorems/511672fd-fb5a-5e40-b522-eddcbc0a4cd8
-- title:
--   Mem Std Lattice Iff Integral Coords
-- statement:
--   Definitions and structural lemmas for Mem Std Lattice Iff Integral Coords, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MemStdLatticeIffIntegralCoords.lean

import Mathlib
import Definitions.hex_7f.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InstCMHostS
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_76.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReframeVStdOfPosDef
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_9c.hex_02.Thm_GlobalTheory_UnitarySplit_finHom_mem
import Theorems.hex_85.hex_2d.Thm_GlobalTheory_UnitarySplit_ga_ext
import Theorems.hex_9a.hex_49.Thm_GlobalTheory_UnitarySplit_ga_glue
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open Formalism.IndefR Formalism.IndefR.principalLevelFrame GlobalTheory.StdFrame
open scoped TensorProduct Matrix
namespace GlobalTheory.StdFrameModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.StdFrame.instCMHostS
variable {D : D7}
theorem hostF_eq (D : D7) : D.host.F = maximalRealSubfield D.host.E := rfl
abbrev sw (D : D7) : Af D.host.F ⊗[D.host.F] D.host.E ≃+* ReciprocityTheory.Aut.AL D.host.E := tensCastR (hostF_eq D)
theorem sw_sig (y : ReciprocityTheory.Aut.AL D.host.E) :
    (sw D).symm (ReciprocityTheory.Aut.conjAL D.host.E y) = sigR (Af D.host.F) D.sp.cm.sig ((sw D).symm y) := by
  induction y using TensorProduct.induction_on with
  | zero => rw [RingHom.map_zero, RingEquiv.map_zero, RingHom.map_zero]
  | tmul x a => rfl
  | add x y hx hy => rw [RingHom.map_add, RingEquiv.map_add, RingEquiv.map_add, RingHom.map_add, hx, hy]
theorem mem_GA_iff {V : HSp D} (hg : V.gram = 1) (κ : GL (Fin V.rank) (ReciprocityTheory.Aut.AL D.host.E)) :
    κ ∈ ReciprocityTheory.Aut.GA D.host.E V.rank ↔
      Formalism.UG.bc (sw D).symm.toRingHom κ ∈ HR (Af D.host.F) D.sp.cm.sig V.gram := by
  have h1 : JR (F := D.host.F) (Af D.host.F) V.gram = 1 := by
    rw [hg, JR]; exact Matrix.map_one _ (map_zero _) (map_one _)
  change κ.1 * ReciprocityTheory.Aut.conjT _ κ.1 = 1 ↔
    Formalism.UG.cT (sigR (Af D.host.F) D.sp.cm.sig) (κ.1.map (sw D).symm.toRingHom) * JR (F := D.host.F) (Af D.host.F) V.gram *
      κ.1.map (sw D).symm.toRingHom = JR (F := D.host.F) (Af D.host.F) V.gram
  have h2 : Formalism.UG.cT (sigR (Af D.host.F) D.sp.cm.sig) (κ.1.map (sw D).symm.toRingHom) =
      (ReciprocityTheory.Aut.conjT (ReciprocityTheory.Aut.conjAL D.host.E) κ.1).map (sw D).symm.toRingHom := by
    ext i j
    exact (sw_sig _).symm
  rw [h1, Matrix.mul_one, h2, ← Matrix.map_mul, mul_eq_one_comm,
    ← Matrix.map_one (sw D).symm.toRingHom (map_zero _) (map_one _)]
  exact ⟨fun h => by rw [h], fun h => Matrix.map_injective (sw D).symm.injective h⟩
theorem exists_lift {V : HSp D} (hg : V.gram = 1) (κ : Formalism.AUTREP.GAf D.host.E V.rank) :
    ∃ g : GA D V, infHom V g = 1 ∧ finHom V g = Formalism.UG.bc (sw D).symm.toRingHom κ.1 :=
  GlobalTheory.UnitarySplit.ga_glue V 1 _ (one_mem _) ((mem_GA_iff hg κ.1).1 κ.2)
def unitPsi {V : HSp D} (hg : V.gram = 1) : RowPsi V V.rank where
  ψ := MonoidHom.mk' (fun κ => (exists_lift hg κ).choose) fun a b => by
    refine GlobalTheory.UnitarySplit.ga_ext V ?_ ?_
    · rw [map_mul, (exists_lift hg _).choose_spec.1, (exists_lift hg _).choose_spec.1, (exists_lift hg _).choose_spec.1, mul_one]
    · rw [map_mul, (exists_lift hg _).choose_spec.2, (exists_lift hg _).choose_spec.2, (exists_lift hg _).choose_spec.2,
        ← map_mul]
      rfl
  inj := fun a b h => by
    have h1 := congrArg (finHom V) h
    simp only [MonoidHom.mk'_apply] at h1
    rw [(exists_lift hg _).choose_spec.2, (exists_lift hg _).choose_spec.2] at h1
    exact Subtype.ext (Units.ext (Matrix.map_injective (sw D).symm.injective (congrArg Units.val h1)))
  into := fun κ => (exists_lift hg κ).choose_spec.1
  onto := fun g hgf => by
    have e : Formalism.UG.bc (sw D).symm.toRingHom (Formalism.UG.bc (sw D).toRingHom (finHom V g)) = finHom V g := by
      ext i j
      exact (sw D).symm_apply_apply _
    refine ⟨⟨Formalism.UG.bc (sw D).toRingHom (finHom V g), (mem_GA_iff hg _).2 (by
      rw [e]; exact GlobalTheory.UnitarySplit.finHom_mem V g)⟩, GlobalTheory.UnitarySplit.ga_ext V ?_ ?_⟩
    · exact (exists_lift hg _).choose_spec.1.trans (Eq.symm hgf)
    · exact (exists_lift hg _).choose_spec.2.trans e
section Conj
variable (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ)
open ReciprocityTheory.Aut
def conjG : Formalism.AUTREP.GAf L n →* Formalism.AUTREP.GAf L n :=
  ((Formalism.UG.bc (conjAL L)).comp (GA L n).subtype).codRestrict _ fun κ => by
    have h : κ.1.1 * conjT (conjAL L) κ.1.1 = 1 := κ.2
    change κ.1.1.map (conjAL L) * (conjT (conjAL L) κ.1.1).map (conjAL L) = 1
    rw [← Matrix.map_mul, h, Matrix.map_one _ (RingHom.map_zero _) (RingHom.map_one _)]
theorem conjG_conjG (κ : Formalism.AUTREP.GAf L n) : conjG L n (conjG L n κ) = κ := by
  refine Subtype.ext (Units.ext ?_)
  ext i j
  exact conjAL_conjAL L _
variable {L}
def scalG {u : L} (hu : u * IsCMField.complexConj L u = 1) : Formalism.AUTREP.GAf L n :=
  have e : (u ⊗ₜ 1 : AL L) * (IsCMField.complexConj L u ⊗ₜ 1) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, hu, mul_one]; rfl
  ⟨⟨Matrix.diagonal fun _ => (u ⊗ₜ 1 : AL L), Matrix.diagonal fun _ => (IsCMField.complexConj L u ⊗ₜ 1 : AL L),
    by rw [Matrix.diagonal_mul_diagonal]; simp only [e]; rfl,
    by rw [Matrix.diagonal_mul_diagonal]; simp only [mul_comm _ (u ⊗ₜ 1 : AL L), e]; rfl⟩, by
    change (Matrix.diagonal fun _ => (u ⊗ₜ 1 : AL L)) * conjT (conjAL L) (Matrix.diagonal fun _ => (u ⊗ₜ 1 : AL L)) = 1
    rw [conjT, Matrix.diagonal_map (RingHom.map_zero _), Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun _ => e)⟩
end Conj
def twist {V : HSp D} {n : ℕ} (P : RowPsi V n) : RowPsi V n where
  ψ := P.ψ.comp (conjG D.host.E n)
  inj := P.inj.comp (Function.LeftInverse.injective (conjG_conjG D.host.E n))
  into := fun _ => P.into _
  onto := fun g hg => by
    obtain ⟨h, rfl⟩ := P.onto g hg
    exact ⟨conjG D.host.E n h, congrArg P.ψ (conjG_conjG _ _ _)⟩
end GlobalTheory.StdFrameModel
end


