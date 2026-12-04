-- Prove2me | Definitions.hex_23.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyBesselPeriodPositionOneData
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyBesselPeriodPositionOneData
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T07:35:23.956593+00:00
-- url     : https://prove2.me/theorems/23e87d81-8911-5ec8-8d97-b4d4e5f06b6d
-- title:
--   Nonempty Bessel Period Position One Data
-- statement:
--   Definitions and structural lemmas for Nonempty Bessel Period Position One Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptyBesselPeriodPositionOneData.lean

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_1d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocallyCompactSecondCountableT2
import Definitions.hex_56.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsNormEqOfNcardPlacesOver
import Definitions.hex_5f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ObjOnNarrowOfObjectsExist
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_74.Thm_GlobalTheory_BesselCompare_eMat_mulVec
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_cc.hex_0c.Thm_GlobalTheory_BesselCompare_mt_one
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.PosOneData
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData
section Pure
variable {R : Type} [CommRing R] {n : ℕ} {ε : R}
theorem move_mul {g h : Matrix (Fin n) (Fin n) R} {v w w' : Fin n → R} (h1 : ε • (h *ᵥ v - v) = ε • w)
    (h2 : ε • (g *ᵥ v - v) = ε • w') (h3 : ε • (g *ᵥ w - w) = 0) : ε • ((g * h) *ᵥ v - v) = ε • (w + w') := by
  have h4 := congrArg (g *ᵥ ·) h1
  simp only [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, smul_sub, smul_add] at h2 h3 h4 ⊢
  linear_combination (exp := 1) h4 + h2 + h3
theorem move_inv {g g' : Matrix (Fin n) (Fin n) R} (hg : g' * g = 1) {v w : Fin n → R}
    (h1 : ε • (g *ᵥ v - v) = ε • w) (h3 : ε • (g *ᵥ w - w) = 0) : ε • (g' *ᵥ v - v) = ε • (-w) := by
  have h4 := congrArg (g' *ᵥ ·) h1
  have h5 := congrArg (g' *ᵥ ·) h3
  simp only [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, smul_sub, smul_neg, hg, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h4 h5 ⊢
  linear_combination (exp := 1) h5 - h4
theorem fix_mul {g h : Matrix (Fin n) (Fin n) R} {v : Fin n → R} (h2 : ε • (g *ᵥ v - v) = 0)
    (h1 : ε • (h *ᵥ v - v) = 0) : ε • ((g * h) *ᵥ v - v) = 0 := by
  simpa using move_mul (ε := ε) (g := g) (h := h) (v := v) (w := 0) (w' := 0) (by simpa using h1) (by simpa using h2)
    (by simp)
theorem fix_inv {g g' : Matrix (Fin n) (Fin n) R} (hg : g' * g = 1) {v : Fin n → R}
    (h1 : ε • (g *ᵥ v - v) = 0) : ε • (g' *ᵥ v - v) = 0 := by
  simpa using move_inv hg (w := 0) (by simpa using h1) (by simp)
theorem fix_sum {m : ℕ} {g : Matrix (Fin n) (Fin n) R} {v : Fin m → Fin n → R} (h : ∀ l, ε • (g *ᵥ v l - v l) = 0)
    (y : Fin m → R) : ε • (g *ᵥ (∑ l, y l • v l) - ∑ l, y l • v l) = 0 := by
  rw [← Matrix.mulVecLin_apply, map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [map_smul, ← smul_sub, smul_comm, Matrix.mulVecLin_apply, h, smul_zero]
theorem supp_mul {f : R} {g h : Matrix (Fin n) (Fin n) R} (hg : f • (g - 1) = g - 1) (hh : f • (h - 1) = h - 1) :
    f • (g * h - 1) = g * h - 1 := by
  have : g * h - 1 = (g - 1) * h + (h - 1) := by noncomm_ring
  rw [this, smul_add, ← smul_mul_assoc, hg, hh]
theorem supp_inv {f : R} {g g' : Matrix (Fin n) (Fin n) R} (h : g' * g = 1) (hg : f • (g - 1) = g - 1) :
    f • (g' - 1) = g' - 1 := by
  have : g' - 1 = -(g' * (g - 1)) := by rw [mul_sub, h]; noncomm_ring
  rw [this, smul_neg, ← mul_smul_comm, hg]
variable [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] {X : Type} [TopologicalSpace X]
  {φ : X → Matrix (Fin n) (Fin n) R}
end Pure
variable {D : D7}
section Exchange
variable {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V} (d : BesselDatum A B ι)
theorem suppAt_iff (ε : AE D) (g : GA D B) : SuppAt ε B g ↔ (ε + cA D ε) • (mt B g - 1) = mt B g - 1 :=
  ⟨fun h => Matrix.ext h, fun h i j => congrFun (congrFun h i) j⟩
theorem fix_range {ε : AE D} {g : GA D B} (h : ∀ x : A.V, ε • (actV B g (ι x) - vecA B (ι x)) = 0)
    (y : Fin A.rank → AE D) :
    ε • (mt B g *ᵥ ((frameMat B A ι).map (incA D)).mulVec y - ((frameMat B A ι).map (incA D)).mulVec y) = 0 := by
  rw [GlobalTheory.BesselCompare.frameMat_eq, GlobalTheory.BesselCompare.eMat_mulVec]
  exact fix_sum (fun l => h _) y
theorem fix_mt_inv {g : GA D B} {ε : AE D} {v : B.V} (a : ε • (actV B g v - vecA B v) = 0) :
    ε • (actV B g⁻¹ v - vecA B v) = 0 :=
  fix_inv (Units.inv_mul (matHom B g)) a
theorem move_mt_inv {g : GA D B} {ε : AE D} {v : B.V} {w : Fin B.rank → AE D} (a : ε • (actV B g v - vecA B v) = ε • w)
    (b : ε • (mt B g *ᵥ w - w) = 0) : ε • (actV B g⁻¹ v - vecA B v) = ε • (-w) :=
  move_inv (Units.inv_mul (matHom B g)) a b
theorem supp_mt_inv {g : GA D B} {f : AE D} (a : f • (mt B g - 1) = mt B g - 1) : f • (mt B g⁻¹ - 1) = mt B g⁻¹ - 1 :=
  supp_inv (Units.inv_mul (matHom B g)) a
theorem one_mem_exSet (ε : AE D) (i : Fin (d.ρ + 1)) : 1 ∈ d.ExSet ε i := by
  have h : ∀ v, ε • (actV B 1 v - vecA B v) = 0 := fun v => by
    unfold actV
    rw [GlobalTheory.BesselCompare.mt_one, Matrix.one_mulVec, sub_self, smul_zero]
  refine ⟨(suppAt_iff _ _).2 ?_, fun _ => h _, fun _ => h _, fun _ _ => h _, 0, ?_⟩
  · rw [GlobalTheory.BesselCompare.mt_one, sub_self, smul_zero]
  · rw [h, Matrix.mulVec_zero, smul_zero]
theorem mul_mem_exSet (ε : AE D) (i : Fin (d.ρ + 1)) : ∀ {g h}, g ∈ d.ExSet ε i → h ∈ d.ExSet ε i → g * h ∈ d.ExSet ε i := by
  rintro g h ⟨g1, g2, g3, g4, y, g5⟩ ⟨h1, h2, h3, h4, y', h5⟩
  have k : ∀ v, ε • (actV B g v - vecA B v) = 0 → ε • (actV B h v - vecA B v) = 0 →
      ε • (actV B (g * h) v - vecA B v) = 0 := fun v a b => by
    unfold actV
    rw [GlobalTheory.BesselCompare.mt_mul]
    exact fix_mul a b
  refine ⟨(suppAt_iff _ _).2 ?_, fun x => k _ (g2 x) (h2 x), fun x => k _ (g3 x) (h3 x),
    fun x hx => k _ (g4 x hx) (h4 x hx), y' + y, ?_⟩
  · rw [GlobalTheory.BesselCompare.mt_mul]
    exact supp_mul ((suppAt_iff _ _).1 g1) ((suppAt_iff _ _).1 h1)
  · unfold actV
    rw [GlobalTheory.BesselCompare.mt_mul, Matrix.mulVec_add]
    exact move_mul h5 g5 (fix_range g2 y')
theorem inv_mem_exSet (ε : AE D) (i : Fin (d.ρ + 1)) : ∀ {g}, g ∈ d.ExSet ε i → g⁻¹ ∈ d.ExSet ε i := by
  rintro g ⟨g1, g2, g3, g4, y, g5⟩
  refine ⟨(suppAt_iff _ _).2 (supp_mt_inv ((suppAt_iff _ _).1 g1)), fun x => fix_mt_inv (g2 x),
    fun x => fix_mt_inv (g3 x), fun x hx => fix_mt_inv (g4 x hx), -y, ?_⟩
  rw [Matrix.mulVec_neg]
  exact move_mt_inv g5 (fix_range g2 y)
def exSub (ε : AE D) (i : Fin (d.ρ + 1)) : Subgroup (GA D B) where
  carrier := d.ExSet ε i
  one_mem' := one_mem_exSet d ε i
  mul_mem' := mul_mem_exSet d ε i
  inv_mem' := inv_mem_exSet d ε i
end Exchange
section Primes
open Formalism.L2.Col UniqueFactorizationMonoid
end Primes
section Places
open Formalism.L2.Col Formalism.L2.NTheta GlobalTheory.IdemModTwo
end Places
end GlobalTheory.PosOneData
end


