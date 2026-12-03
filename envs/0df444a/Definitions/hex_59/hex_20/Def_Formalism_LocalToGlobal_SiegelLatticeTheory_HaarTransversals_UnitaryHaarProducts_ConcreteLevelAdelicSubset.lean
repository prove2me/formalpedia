-- Prove2me | Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T07:50:01.994493+00:00
-- url     : https://prove2.me/theorems/59208175-9c03-55d4-9591-77b553a6a8e1
-- title:
--   Concrete Level Adelic Subset
-- statement:
--   Definitions and structural lemmas for Concrete Level Adelic Subset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/ConcreteLevelAdelicSubset.lean

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Definitions.hex_64.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOp
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_ec.hex_8a.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_mul
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
namespace Formalism.L2.SG.Pf
section Gen
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
end Gen
section Flag
variable {R : Type*} [CommRing R] {n r : ℕ} (e : Fin r → Fin n → R)
def spL (a : ℕ) : Submodule R (Fin n → R) := Submodule.span R (e '' {b | b.1 < a})
theorem spL_mono {a b : ℕ} (h : a ≤ b) : spL e a ≤ spL e b :=
  Submodule.span_mono (Set.image_mono fun c (hc : c.1 < a) => lt_of_lt_of_le hc h)
theorem e_mem_spL {a : ℕ} {b : Fin r} (h : b.1 < a) : e b ∈ spL e a :=
  Submodule.subset_span ⟨b, h, rfl⟩
variable {e}
theorem fl_map_le {g : Matrix (Fin n) (Fin n) R} (hg : ∀ a : Fin r, (g - 1) *ᵥ e a ∈ spL e a.1) (a : ℕ) :
    spL e a ≤ (spL e a).comap (Matrix.mulVecLin g) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨b, hb, rfl⟩
  show g *ᵥ e b ∈ spL e a
  have h1 : g *ᵥ e b = e b + (g - 1) *ᵥ e b := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  rw [h1]
  exact add_mem (e_mem_spL e hb) (spL_mono e (le_of_lt hb) (hg b))
theorem fl_le_map {g : Matrix (Fin n) (Fin n) R} (hg : ∀ a : Fin r, (g - 1) *ᵥ e a ∈ spL e a.1) (a : ℕ) :
    spL e a ≤ (spL e a).map (Matrix.mulVecLin g) := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    refine Submodule.span_le.2 ?_
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨w, hw, hgw⟩ := Submodule.mem_map.1 (ih b.1 hb (hg b))
    refine Submodule.mem_map.2 ⟨e b - w, sub_mem (e_mem_spL e hb) (spL_mono e (le_of_lt hb) hw), ?_⟩
    simp only [Matrix.mulVecLin_apply] at hgw ⊢
    rw [Matrix.mulVec_sub, hgw, Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
theorem fl_mul {g h : Matrix (Fin n) (Fin n) R} {W : Submodule R (Fin n → R)}
    (hgW : W ≤ W.comap (Matrix.mulVecLin g)) {v : Fin n → R} (hg : (g - 1) *ᵥ v ∈ W) (hh : (h - 1) *ᵥ v ∈ W) :
    (g * h - 1) *ᵥ v ∈ W := by
  have : (g * h - 1) *ᵥ v = g *ᵥ ((h - 1) *ᵥ v) + (g - 1) *ᵥ v := by
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]; abel
  rw [this]
  exact add_mem (hgW hh) hg
theorem fl_inv {g h : Matrix (Fin n) (Fin n) R} (hhg : h * g = 1) {W : Submodule R (Fin n → R)}
    (hW : W ≤ W.map (Matrix.mulVecLin g)) {v : Fin n → R} (hg : (g - 1) *ᵥ v ∈ W) :
    (h - 1) *ᵥ v ∈ W := by
  obtain ⟨w, hw, hgw⟩ := Submodule.mem_map.1 (hW hg)
  simp only [Matrix.mulVecLin_apply] at hgw
  have : (h - 1) *ᵥ v = -w := by
    have e1 : h *ᵥ ((g - 1) *ᵥ v) = w := by rw [← hgw, Matrix.mulVec_mulVec, hhg, Matrix.one_mulVec]
    have e2 : h *ᵥ ((g - 1) *ᵥ v) = v - h *ᵥ v := by
      rw [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hhg, Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← e1, e2]; abel
  rw [this]
  exact neg_mem hw
def InFl (z : Fin n → R) (g : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ a : Fin r, (g - 1) *ᵥ e a ∈ spL e a.1) ∧ (g - 1) *ᵥ z ∈ spL e r
theorem inFl_one (z : Fin n → R) : InFl (e := e) z 1 :=
  ⟨fun a => by simp, by simp⟩
theorem inFl_mul {z : Fin n → R} {g h : Matrix (Fin n) (Fin n) R} (hg : InFl (e := e) z g) (hh : InFl (e := e) z h) :
    InFl (e := e) z (g * h) :=
  ⟨fun a => fl_mul (fl_map_le hg.1 a.1) (hg.1 a) (hh.1 a), fl_mul (fl_map_le hg.1 r) hg.2 hh.2⟩
theorem inFl_inv {z : Fin n → R} {g h : Matrix (Fin n) (Fin n) R} (hhg : h * g = 1) (hg : InFl (e := e) z g) :
    InFl (e := e) z h :=
  ⟨fun a => fl_inv hhg (fl_le_map hg.1 a.1) (hg.1 a), fl_inv hhg (fl_le_map hg.1 r) hg.2⟩
end Flag
section Bessel
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH
variable (I : AutInst) {r : ℕ}
theorem range_eq_image_lt {α : Type*} (f : Fin r → α) : Set.range f = f '' {b : Fin r | b.1 < r} := by
  ext x
  constructor
  · rintro ⟨b, rfl⟩; exact ⟨b, b.2, rfl⟩
  · rintro ⟨b, -, rfl⟩; exact ⟨b, rfl⟩
theorem sfin_iff (e : Fin r → Fin I.n → I.E) (z : Fin I.n → I.E) (x : I.Gf) :
    x ∈ Sfin I e z ↔ InFl (e := fun b => incl I (e b)) (incl I z) (I.fmat x) := by
  unfold Sfin InFl spL
  rw [← range_eq_image_lt]
  rfl
def SinfSub (e : Fin r → Fin I.n → I.E) (z : Fin I.n → I.E) : Subgroup I.Ginf where
  carrier := Sinf I e z
  one_mem' := fun v => by
    show InS _ _ (uMat ((1 : I.Ginf) v))
    have : uMat ((1 : I.Ginf) v) = 1 := by simp [uMat]
    rw [this]; exact inFl_one _
  mul_mem' := by
    intro s t hs ht v
    show InS _ _ (uMat ((s * t) v))
    have : uMat ((s * t) v) = uMat (s v) * uMat (t v) := by simp [uMat]
    rw [this]; exact inFl_mul (hs v) (ht v)
  inv_mem' := by
    intro s hs v
    show InS _ _ (uMat (s⁻¹ v))
    have : uMat (s⁻¹ v) * uMat (s v) = 1 := by simp [uMat]
    exact inFl_inv this (hs v)
def SfinSub (e : Fin r → Fin I.n → I.E) (z : Fin I.n → I.E) : Subgroup I.Gf where
  carrier := Sfin I e z
  one_mem' := by
    show (1 : I.Gf) ∈ Sfin I e z
    rw [sfin_iff]
    have : I.fmat 1 = 1 := by simp [AutInst.fmat]
    rw [this]; exact inFl_one _
  mul_mem' := by
    intro a b ha hb
    rw [sfin_iff] at ha hb ⊢
    have : I.fmat (a * b) = I.fmat a * I.fmat b := by simp [AutInst.fmat]
    rw [this]; exact inFl_mul ha hb
  inv_mem' := by
    intro a ha
    rw [sfin_iff] at ha ⊢
    have : I.fmat a⁻¹ * I.fmat a = 1 := by simp [AutInst.fmat]
    exact inFl_inv this ha
end Bessel
section Transv
variable {G : Type*} [Group G]
end Transv
section SGroupSec
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.PoincareSetting
variable {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u : D.what₂.Word)
def SAsub : Subgroup X.B.I.GA :=
  (SinfSub X.B.I X.eR (X.zR u)).prod (SfinSub X.B.I X.eR (X.zR u))
end SGroupSec
section NT
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct
variable (I : AutInst)
def trC (x : I.E) : I.E ⊗[I.F] Af I.F →ₗ[I.F] Af I.F :=
  TensorProduct.lift ((LinearMap.lsmul I.F (Af I.F)).comp ((Algebra.trace I.F I.E).comp (LinearMap.mulLeft I.F x)))
def phiInt : 𝓞 I.E ⊗[ℤ] Formalism.UG.intAd I.F →ₐ[ℤ] I.E ⊗[I.F] Af I.F :=
  Algebra.TensorProduct.productMap
    { (Algebra.TensorProduct.includeLeftRingHom.comp (algebraMap (𝓞 I.E) I.E)) with
      commutes' := fun z => by simp }
    { (Algebra.TensorProduct.includeRight.toRingHom.comp (Formalism.UG.intAd I.F).subtype) with
      commutes' := fun z => by simp }
end NT
section NT2
open NumberField IsDedekindDomain
open scoped TensorProduct
variable (I : AutInst)
end NT2
section NT3
open NumberField IsDedekindDomain
open scoped TensorProduct
variable (I : AutInst)
end NT3
section Disc
open NumberField
open scoped TensorProduct
variable (I : AutInst)
end Disc
section T2
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct
variable (I : AutInst)
end T2
section Fold
open MeasureTheory
variable (I : AutInst)
def KCompact : Prop := IsCompact I.Kset
def KCountIdx : Prop := ∃ C : Set I.Gf, C.Countable ∧ ∀ x : I.Gf, ∃ c ∈ C, c⁻¹ * x ∈ I.Kset
end Fold
section NLamGrp
open Formalism.MainNotions.S.Lat NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} (Λ : Submodule (𝓞 E) S.V)
  {r : ℕ} {T : E} (F : LFlag S r T)
theorem le_mul_app (a b : S.V ≃ₗ[E] S.V) (x : S.V) : (a * b) x = a (b x) := rfl
theorem le_inv_app (a : S.V ≃ₗ[E] S.V) (x : S.V) : a⁻¹ x = a.symm x := rfl
theorem gmap_mul (a b : S.V ≃ₗ[E] S.V) (L : Submodule (𝓞 E) S.V) :
    Formalism.HermitianLatticesTheory.gmap (a * b) L = Formalism.HermitianLatticesTheory.gmap a (Formalism.HermitianLatticesTheory.gmap b L) := by
  ext x
  simp only [Formalism.HermitianLatticesTheory.gmap, Submodule.mem_map, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨b y, ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
theorem gmap_one (L : Submodule (𝓞 E) S.V) : Formalism.HermitianLatticesTheory.gmap (1 : S.V ≃ₗ[E] S.V) L = L := by
  ext x
  simp only [Formalism.HermitianLatticesTheory.gmap, Submodule.mem_map, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx; exact ⟨x, hx, rfl⟩
theorem gmap_inv {a : S.V ≃ₗ[E] S.V} {L L' : Submodule (𝓞 E) S.V} (h : Formalism.HermitianLatticesTheory.gmap a L' = L) :
    Formalism.HermitianLatticesTheory.gmap a⁻¹ L = L' := by
  rw [← h, ← gmap_mul, inv_mul_cancel, gmap_one]
theorem xflag_zero : Xflag F 0 = ⊥ := by
  show Submodule.span E (F.fl.e '' {i | i.1 < 0}) = ⊥
  simp
theorem xflag_mono (j : ℕ) : Xflag F j ≤ Xflag F (j + 1) :=
  Submodule.span_mono (Set.image_mono fun i (hi : i.1 < j) => Nat.lt_succ_of_lt hi)
theorem xsp_eq : Xsp F = Xflag F r := by
  show Submodule.span E (Set.range F.fl.e) = Submodule.span E (F.fl.e '' {i | i.1 < r})
  congr 1
  ext x; constructor
  · rintro ⟨i, rfl⟩; exact ⟨i, i.2, rfl⟩
  · rintro ⟨i, -, rfl⟩; exact ⟨i, rfl⟩
variable {Λ F}
theorem nlam_pres {n : S.V ≃ₗ[E] S.V} (hn : n ∈ NLam Λ F) (j : ℕ) : ∀ x ∈ Xflag F j, n x ∈ Xflag F j := by
  cases j with
  | zero =>
    intro x hx
    rw [xflag_zero, Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]
  | succ j =>
    intro x hx
    have h := hn.2.1 j x hx
    have : n x = x + (n x - x) := by abel
    rw [this]
    exact add_mem hx (xflag_mono F j h)
theorem nlam_presX {n : S.V ≃ₗ[E] S.V} (hn : n ∈ NLam Λ F) : ∀ x ∈ Xsp F, n x ∈ Xsp F := by
  rw [xsp_eq]; exact nlam_pres hn r
theorem equiv_symm_pres (n : S.V ≃ₗ[E] S.V) (U : Submodule E S.V) (h : ∀ x ∈ U, n x ∈ U) :
    ∀ y ∈ U, n.symm y ∈ U := by
  have hle : U.map (n : S.V →ₗ[E] S.V) ≤ U := by
    rintro _ ⟨x, hx, rfl⟩; exact h x hx
  have heq : U.map (n : S.V →ₗ[E] S.V) = U :=
    Submodule.eq_of_le_of_finrank_eq hle (LinearEquiv.finrank_map_eq n U)
  intro y hy
  rw [← heq] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  simpa using hx
variable (Λ F)
theorem nlam_one : (1 : S.V ≃ₗ[E] S.V) ∈ NLam Λ F :=
  ⟨⟨(Formalism.HermitianLatticesTheory.isom S.hT).one_mem, gmap_one Λ⟩, fun j x _ => by
    rw [show (1 : S.V ≃ₗ[E] S.V) x = x from rfl, sub_self]; exact zero_mem _, fun x _ => by
    rw [show (1 : S.V ≃ₗ[E] S.V) x = x from rfl, sub_self]; exact zero_mem _⟩
variable {Λ F}
theorem nlam_mul {a b : S.V ≃ₗ[E] S.V} (ha : a ∈ NLam Λ F) (hb : b ∈ NLam Λ F) : a * b ∈ NLam Λ F := by
  refine ⟨⟨(Formalism.HermitianLatticesTheory.isom S.hT).mul_mem ha.1.1 hb.1.1, by rw [gmap_mul, hb.1.2, ha.1.2]⟩, fun j x hx => ?_, fun x hx => ?_⟩
  · have e : (a * b) x - x = a (b x - x) + (a x - x) := by rw [le_mul_app, map_sub]; abel
    rw [e]
    exact add_mem (nlam_pres ha j _ (hb.2.1 j x hx)) (ha.2.1 j x hx)
  · have e : (a * b) x - x = a (b x - x) + (a x - x) := by rw [le_mul_app, map_sub]; abel
    rw [e]
    exact add_mem (nlam_presX ha _ (hb.2.2 x hx)) (ha.2.2 x hx)
theorem nlam_inv {a : S.V ≃ₗ[E] S.V} (ha : a ∈ NLam Λ F) : a⁻¹ ∈ NLam Λ F := by
  refine ⟨⟨(Formalism.HermitianLatticesTheory.isom S.hT).inv_mem ha.1.1, gmap_inv ha.1.2⟩, fun j x hx => ?_, fun x hx => ?_⟩
  · have e : a⁻¹ x - x = -(a.symm (a x - x)) := by rw [le_inv_app, map_sub]; simp
    rw [e]
    exact neg_mem (equiv_symm_pres a _ (nlam_pres ha j) _ (ha.2.1 j x hx))
  · have e : a⁻¹ x - x = -(a.symm (a x - x)) := by rw [le_inv_app, map_sub]; simp
    rw [e]
    exact neg_mem (equiv_symm_pres a _ (nlam_presX ha) _ (ha.2.2 x hx))
def NLamSub (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T) : Subgroup (S.V ≃ₗ[E] S.V) where
  carrier := NLam Λ F
  one_mem' := nlam_one Λ F
  mul_mem' := nlam_mul
  inv_mem' := nlam_inv
end NLamGrp
section GinfDisc
open NumberField
variable (I : AutInst)
end GinfDisc
section Terms
open Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.TermDef NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ}
end Gen
variable {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word)
  (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
  (F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E))
end Terms
section Closed
variable (I : AutInst)
end Closed
section NO
open NumberField Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.PoincareSetting
variable (I : AutInst)
variable {I} {r : ℕ}
def NinfSub (e : Fin r → Fin I.n → I.E) (z : Fin I.n → I.E) : Subgroup I.Ginf where
  carrier := Ninf I e z
  one_mem' := fun v => by
    show InN _ _ _ (uMat ((1 : I.Ginf) v))
    have : uMat ((1 : I.Ginf) v) = 1 := by simp [uMat]
    rw [this]; exact ⟨inFl_one _, fun y _ => by simp⟩
  mul_mem' := by
    intro s t hs ht v
    show InN _ _ _ (uMat ((s * t) v))
    have : uMat ((s * t) v) = uMat (s v) * uMat (t v) := by simp [uMat]
    rw [this]
    exact ⟨inFl_mul (hs v).1 (ht v).1, fun y hy => fl_mul (fl_map_le (hs v).1.1 r) ((hs v).2 y hy) ((ht v).2 y hy)⟩
  inv_mem' := by
    intro s hs v
    show InN _ _ _ (uMat (s⁻¹ v))
    have : uMat (s⁻¹ v) * uMat (s v) = 1 := by simp [uMat]
    exact ⟨inFl_inv this (hs v).1, fun y hy => fl_inv this (fl_le_map (hs v).1.1 r) ((hs v).2 y hy)⟩
theorem nfin_iff (e : Fin r → Fin I.n → I.E) (z : Fin I.n → I.E) (x : I.Gf) :
    x ∈ Nfin I e z ↔ InFl (e := fun b => incl I (e b)) (incl I z) (I.fmat x) ∧
      ∀ y : VA I, (∀ a, hA I (incl I (e a)) y = 0) → (I.fmat x - 1) *ᵥ y ∈ spL (fun b => incl I (e b)) r := by
  unfold Nfin InFl spL
  rw [← range_eq_image_lt]
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
def NfinSub (e : Fin r → Fin I.n → I.E) (z : Fin I.n → I.E) : Subgroup I.Gf where
  carrier := Nfin I e z
  one_mem' := by
    show (1 : I.Gf) ∈ Nfin I e z
    rw [nfin_iff]
    have : I.fmat 1 = 1 := by simp [AutInst.fmat]
    rw [this]; exact ⟨inFl_one _, fun y _ => by simp⟩
  mul_mem' := by
    intro a b ha hb
    rw [nfin_iff] at ha hb ⊢
    have : I.fmat (a * b) = I.fmat a * I.fmat b := by simp [AutInst.fmat]
    rw [this]
    exact ⟨inFl_mul ha.1 hb.1, fun y hy => fl_mul (fl_map_le ha.1.1 r) (ha.2 y hy) (hb.2 y hy)⟩
  inv_mem' := by
    intro a ha
    rw [nfin_iff] at ha ⊢
    have : I.fmat a⁻¹ * I.fmat a = 1 := by simp [AutInst.fmat]
    exact ⟨inFl_inv this ha.1, fun y hy => fl_inv this (fl_le_map ha.1.1 r) (ha.2 y hy)⟩
variable {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u : D.what₂.Word)
def concreteLevelAdelicSubset (hK : X.LevelSubgroupCharacter) : Subgroup X.B.I.Gf := Formalism.L2.SG.Count.levelSubgroupOfCharacter X hK
def NOA (hK : X.LevelSubgroupCharacter) : Subgroup X.B.I.GA :=
  Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I ⊓ (NinfSub X.eR (X.zR u)).prod
    (NfinSub X.eR (X.zR u) ⊓ (concreteLevelAdelicSubset X hK).map (MulAut.conj (X.xu u)).toMonoidHom)
def NOsub (hK : X.LevelSubgroupCharacter) : Subgroup X.B.I.Ginf := (NOA X u hK).map (MonoidHom.fst _ _)
end NO
section RO
open NumberField Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
theorem ratLink_one : RatLink X 1 1 := by
  refine ⟨1, (Formalism.UG.UJ (starRingEnd X.B.I.E) X.B.I.J).one_mem, fun v => ?_, ?_, fun y => ?_⟩
  · have : uMat ((1 : X.B.I.GA).1 v) = 1 := by simp [uMat]
    rw [this, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (X.B.I.P_unit v))]
  · rw [Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
    simp [AutInst.fmat]
  · simp
theorem ratLink_mul {x₁ x₂ : X.B.I.GA} {n₁ n₂ : (Formalism.MainNotions.S.VS D).V ≃ₗ[D.host.E] (Formalism.MainNotions.S.VS D).V}
    (h₁ : RatLink X x₁ n₁) (h₂ : RatLink X x₂ n₂) : RatLink X (x₁ * x₂) (n₁ * n₂) := by
  obtain ⟨M₁, hM₁, a₁, b₁, c₁⟩ := h₁
  obtain ⟨M₂, hM₂, a₂, b₂, c₂⟩ := h₂
  refine ⟨M₁ * M₂, (Formalism.UG.UJ (starRingEnd X.B.I.E) X.B.I.J).mul_mem hM₁ hM₂, fun v => ?_, ?_, fun y => ?_⟩
  · have e : uMat ((x₁ * x₂).1 v) = uMat (x₁.1 v) * uMat (x₂.1 v) := by simp [uMat]
    have hP : X.B.I.P v * (X.B.I.P v)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (X.B.I.P_unit v))
    rw [e, a₁, a₂, Units.val_mul, Matrix.map_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (X.B.I.P v) (X.B.I.P v)⁻¹, hP, Matrix.one_mul]
  · have e : X.B.I.fmat (x₁ * x₂).2 = X.B.I.fmat x₁.2 * X.B.I.fmat x₂.2 := by simp [AutInst.fmat]
    rw [e, b₁, b₂, Units.val_mul, Matrix.map_mul]
  · show X.crd (n₁ (n₂ y)) = _
    rw [c₁, c₂, Matrix.mulVec_mulVec, Units.val_mul]
theorem ratLink_inv {x : X.B.I.GA} {n : (Formalism.MainNotions.S.VS D).V ≃ₗ[D.host.E] (Formalism.MainNotions.S.VS D).V}
    (h : RatLink X x n) : RatLink X x⁻¹ n⁻¹ := by
  obtain ⟨M, hM, a, b, c⟩ := h
  have hMM : ((M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E)) * ((M⁻¹ : GL (Fin X.B.I.n) X.B.I.E) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) = 1 :=
    Units.mul_inv M
  have hMM' : ((M⁻¹ : GL (Fin X.B.I.n) X.B.I.E) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) * (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) = 1 :=
    Units.inv_mul M
  refine ⟨M⁻¹, (Formalism.UG.UJ (starRingEnd X.B.I.E) X.B.I.J).inv_mem hM, fun v => ?_, ?_, fun y => ?_⟩
  · have e1 : uMat (x⁻¹.1 v) * uMat (x.1 v) = 1 := by simp [uMat]
    have hP : X.B.I.P v * (X.B.I.P v)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (X.B.I.P_unit v))
    have hP' : (X.B.I.P v)⁻¹ * X.B.I.P v = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (X.B.I.P_unit v))
    have e2 : uMat (x.1 v) * ((X.B.I.P v)⁻¹ * ((M⁻¹ : GL (Fin X.B.I.n) X.B.I.E) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (X.B.I.φ v) *
        X.B.I.P v) = 1 := by
      rw [a v]
      calc (X.B.I.P v)⁻¹ * (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (X.B.I.φ v) * X.B.I.P v * ((X.B.I.P v)⁻¹ *
            ((M⁻¹ : GL (Fin X.B.I.n) X.B.I.E) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (X.B.I.φ v) * X.B.I.P v)
          = (X.B.I.P v)⁻¹ * ((M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (X.B.I.φ v) * (X.B.I.P v * (X.B.I.P v)⁻¹) *
            ((M⁻¹ : GL (Fin X.B.I.n) X.B.I.E) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (X.B.I.φ v)) * X.B.I.P v := by
            simp only [Matrix.mul_assoc]
        _ = (X.B.I.P v)⁻¹ * ((M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) * ((M⁻¹ : GL (Fin X.B.I.n) X.B.I.E) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E)).map
            (X.B.I.φ v) * X.B.I.P v := by rw [hP, Matrix.mul_one, Matrix.map_mul]
        _ = 1 := by rw [hMM, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, hP']
    calc uMat (x⁻¹.1 v) = uMat (x⁻¹.1 v) * (uMat (x.1 v) * ((X.B.I.P v)⁻¹ *
          ((M⁻¹ : GL (Fin X.B.I.n) X.B.I.E) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (X.B.I.φ v) * X.B.I.P v)) := by rw [e2, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, e1, Matrix.one_mul]
  · have e1 : X.B.I.fmat x⁻¹.2 * X.B.I.fmat x.2 = 1 := by simp [AutInst.fmat]
    have e2 : X.B.I.fmat x.2 * ((M⁻¹ : GL (Fin X.B.I.n) X.B.I.E) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map
        (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F)) = 1 := by
      rw [b, ← Matrix.map_mul, hMM, Matrix.map_one _ (map_zero _) (map_one _)]
    calc X.B.I.fmat x⁻¹.2 = X.B.I.fmat x⁻¹.2 * (X.B.I.fmat x.2 * ((M⁻¹ : GL (Fin X.B.I.n) X.B.I.E) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map
          (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F))) := by rw [e2, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, e1, Matrix.one_mul]
  · have e : X.crd y = (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) *ᵥ X.crd (n⁻¹ y) := by
      rw [← c]; congr 1; exact (n.apply_symm_apply y).symm
    rw [e, Matrix.mulVec_mulVec, hMM', Matrix.one_mulVec]
variable {u u' : D.what₂.Word} (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
  (F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E))
def ROsub (Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V) (γ : (VS D).V ≃ₗ[D.host.E] (VS D).V) : Subgroup X.B.I.Ginf where
  carrier := ROset X F0 F0' Λ Λ' γ
  one_mem' := ⟨1, 1, ratLink_one X, rfl, nlam_one _ _, by
    rw [mul_one, inv_mul_cancel]; exact nlam_one _ _⟩
  mul_mem' := by
    rintro _ _ ⟨x₁, n₁, h₁, rfl, hn₁, hn₁'⟩ ⟨x₂, n₂, h₂, rfl, hn₂, hn₂'⟩
    refine ⟨x₁ * x₂, n₁ * n₂, ratLink_mul X h₁ h₂, rfl, nlam_mul hn₁ hn₂, ?_⟩
    have e : γ⁻¹ * (n₁ * n₂) * γ = (γ⁻¹ * n₁ * γ) * (γ⁻¹ * n₂ * γ) := by group
    rw [e]; exact nlam_mul hn₁' hn₂'
  inv_mem' := by
    rintro _ ⟨x, n, h, rfl, hn, hn'⟩
    refine ⟨x⁻¹, n⁻¹, ratLink_inv X h, rfl, nlam_inv hn, ?_⟩
    have e : γ⁻¹ * n⁻¹ * γ = (γ⁻¹ * n * γ)⁻¹ := by group
    rw [e]; exact nlam_inv hn'
end RO
end Formalism.L2.SG.Pf


