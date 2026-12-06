-- Prove2me | solution 1 for GlobalTheory.Mem.SJ.Read.ofTie_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:51:00.818872+00:00
-- url     : https://prove2.me/submissions/f3249c92-fc30-4d64-9e3c-2f49d34baab0

import Mathlib
import Definitions.hex_92.hex_c5.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsOrth
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_14.hex_4d.Def_Formalism_LocalToGlobal_IndefiniteReal_IsometricPeriodsOfHypotheses
import Definitions.hex_dc.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartOfDefinite
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_c4.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeOpEqSpanOfFormsTie
import Definitions.hex_6d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeGoodProjectorEqRangeGoodCoordinates
import Definitions.hex_b6.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodPartHasComplexCoordinates
import Theorems.hex_3b.hex_e8.Thm_GlobalTheory_Mem_SJ_iota_castForms
import Theorems.hex_7c.hex_9b.Thm_GlobalTheory_Mem_SJ_span_castForms
import Theorems.hex_9e.hex_6d.Thm_GlobalTheory_Mem_SJ_iota_sharp_side
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2d.hex_ae.Thm_Formalism_L2_DIV_BlockDat_gaOp_mul
import Theorems.hex_cc.hex_77.Thm_Formalism_L2_DIV_CSD_gaMat_eq_toMatrix
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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


section
noncomputable section
namespace GlobalTheory.Mem.SJ
open Formalism.BasicNotions Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.IndefR.Links NumberField
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {Bs : DefBase D.what₂.LL} {A : DefAmb Bs}
variable {X : CxData A} {fc : DefSub A → DefFace Bs} {s : Bool}
namespace Read
variable (R : Read D X fc s)
end Read
namespace Seam
variable {R : Read D X fc s} {cr : Crd A fc} (M : Seam R cr)
end Seam
section Extend
namespace Read
variable (R : Read D X fc s)
end Read
end Extend
section Untwisted
variable {R : Read D X fc false} {cr : Crd A fc} (M : Seam R cr)
namespace Seam
end Seam
end Untwisted
section OfTie
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
variable (F : Face D A) (X : CxData A.fam.amb) {S₀ : IndefData (A.side F.P0 F.ψ0 X.zs)} {X₀ : BaseLevelRowSide D}
  (I : DivisionCompatibilityData D A F.P0 F.ψ0 F.P1 F.ψ1 X.zs S₀ (X.data F.cr true) X₀ (F.Dc X.zs))
variable {Sp : SPer (F.Dc X.zs)} {C : ColData (F.Dc X.zs) Sp (X.data F.cr true)}
  {NuC : ∀ u, Submodule (𝓞 D.what₂.LL) (Fin ((F.Dc X.zs).a u) → D.what₂.LL)}
private theorem subE_mulVec_eq_sum_subBasis {K' : Type} [Field K'] [StarRing K'] {n : ℕ} (Z : Submodule K' (Fin n → K'))
    (c : Fin (subDim Z) → K') : (subE Z).mulVec c = ((∑ j, c j • subBasis Z j : Z) : Fin n → K') := by
  funext i
  simp only [subE, Matrix.mulVec, dotProduct, Matrix.of_apply, Submodule.coe_sum, Submodule.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _
private theorem subE_mulVec_mem {K' : Type} [Field K'] [StarRing K'] {n : ℕ} (Z : Submodule K' (Fin n → K'))
    (c : Fin (subDim Z) → K') : (subE Z).mulVec c ∈ Z := by
  rw [subE_mulVec_eq_sum_subBasis]
  exact Submodule.coe_mem _
private theorem exists_subE_mulVec_eq_of_mem {K' : Type} [Field K'] [StarRing K'] {n : ℕ} (Z : Submodule K' (Fin n → K'))
    {z : Fin n → K'} (hz : z ∈ Z) : ∃ c, (subE Z).mulVec c = z :=
  ⟨(subBasis Z).repr ⟨z, hz⟩, by rw [subE_mulVec_eq_sum_subBasis, (subBasis Z).sum_repr]⟩
private theorem gaMat_mul' {K' : Type} [Field K'] [NumberField K'] [StarRing K'] {G' : Type} [Group G']
    [Fintype G'] {P' : Type} (B : BlockDat K' G' P') (a b : MonoidAlgebra K' G') :
    B.S.gaMat B.r (a * b) = B.S.gaMat B.r a * B.S.gaMat B.r b := by
  rw [Formalism.L2.DIV.CSD.gaMat_eq_toMatrix, Formalism.L2.DIV.CSD.gaMat_eq_toMatrix, Formalism.L2.DIV.CSD.gaMat_eq_toMatrix,
    ← LinearMap.toMatrix_comp]
  congr 1
  exact LinearMap.ext fun φ => B.gaOp_mul a b φ
private theorem range_lvlOp_eq_range_lvlPr_mul_vE {K' : Type} [Field K'] [NumberField K'] [StarRing K'] {G' : Type} [Group G']
    [Fintype G'] {P' : Type} (B : BlockDat K' G' P') (ℓ : Lvl K' G') :
    (∀ x, ∃ y, (B.S.lvlOp B.r ℓ.P ℓ.ψ (idemOf ℓ.X)).mulVec x = (B.S.lvlPr B.r ℓ.P ℓ.ψ * B.vE ℓ).mulVec y) ∧
      ∀ y, ∃ x, (B.S.lvlPr B.r ℓ.P ℓ.ψ * B.vE ℓ).mulVec y = (B.S.lvlOp B.r ℓ.P ℓ.ψ (idemOf ℓ.X)).mulVec x := by
  have hG : B.S.gaMat B.r (goodAt ℓ.X ℓ.P ℓ.ψ) =
      B.S.gaMat B.r (idemOf ℓ.X) * B.S.gaMat B.r (lvlIdem ℓ.P ℓ.ψ) := gaMat_mul' B _ _
  have hO : B.S.lvlOp B.r ℓ.P ℓ.ψ (idemOf ℓ.X) =
      B.S.lvlPr B.r ℓ.P ℓ.ψ * B.S.gaMat B.r (idemOf ℓ.X) * B.S.lvlE B.r ℓ.P ℓ.ψ := rfl
  constructor
  · intro x
    obtain ⟨z, hz⟩ := LinearMap.mem_range.1
      (subE_mulVec_mem (LinearMap.range (B.S.gaMat B.r (lvlIdem ℓ.P ℓ.ψ)).mulVecLin) x)
    obtain ⟨y, hy⟩ := exists_subE_mulVec_eq_of_mem (LinearMap.range (B.S.gaMat B.r (goodAt ℓ.X ℓ.P ℓ.ψ)).mulVecLin)
      (LinearMap.mem_range_self _ z)
    refine ⟨y, ?_⟩
    rw [hO]
    simp only [← Matrix.mulVec_mulVec]
    congr 1
    have e1 : (B.S.gaMat B.r (idemOf ℓ.X)).mulVec ((B.S.lvlE B.r ℓ.P ℓ.ψ).mulVec x) =
        (B.S.gaMat B.r (idemOf ℓ.X)).mulVec ((B.S.gaMat B.r (lvlIdem ℓ.P ℓ.ψ)).mulVec z) :=
      congrArg (B.S.gaMat B.r (idemOf ℓ.X)).mulVec hz.symm
    have e2 : (B.S.gaMat B.r (goodAt ℓ.X ℓ.P ℓ.ψ)).mulVec z = (B.vE ℓ).mulVec y := hy.symm
    rw [e1, Matrix.mulVec_mulVec, ← hG, e2]
  · intro y
    obtain ⟨z, hz⟩ := LinearMap.mem_range.1
      (subE_mulVec_mem (LinearMap.range (B.S.gaMat B.r (goodAt ℓ.X ℓ.P ℓ.ψ)).mulVecLin) y)
    obtain ⟨x, hx⟩ := exists_subE_mulVec_eq_of_mem (LinearMap.range (B.S.gaMat B.r (lvlIdem ℓ.P ℓ.ψ)).mulVecLin)
      (LinearMap.mem_range_self _ z)
    refine ⟨x, ?_⟩
    rw [hO]
    simp only [← Matrix.mulVec_mulVec]
    refine congrArg (B.S.lvlPr B.r ℓ.P ℓ.ψ).mulVec ?_
    have e1 : (B.vE ℓ).mulVec y = (B.S.gaMat B.r (goodAt ℓ.X ℓ.P ℓ.ψ)).mulVec z := hz.symm
    have e2 : (B.S.lvlE B.r ℓ.P ℓ.ψ).mulVec x = (B.S.gaMat B.r (lvlIdem ℓ.P ℓ.ψ)).mulVec z := hx
    rw [e1, e2, Matrix.mulVec_mulVec, ← hG]
end OfTie
section Place
section Block
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0) (ℓ : Lvl K G)
end Block
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} (F : Face D A)
variable (X : CxData A.fam.amb) {n : ℕ}
end Place
example : cjv true ![Complex.I] = ![-Complex.I] := by
  funext i; fin_cases i; simp [cjv, cj]
example {n : ℕ} (x : Fin n → ℂ) : cjv false x = x := rfl
example (R : Read D X fc s) (cr : Crd A fc) (h : R.ReadingFormsSpanGoodSubspace) : (R.seam cr).GoodPartHasComplexCoordinates := by
  rw [Seam.GoodPartHasComplexCoordinates, ← h, Submodule.span_le]
  rintro _ ⟨y, rfl⟩
  exact ⟨_, (R.seam cr).cF_eq y⟩
end GlobalTheory.Mem.SJ
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SJ
open Formalism.BasicNotions Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.IndefR.Links NumberField
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {Bs : DefBase D.what₂.LL} {A : DefAmb Bs}
variable {X : CxData A} {fc : DefSub A → DefFace Bs} {s : Bool}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
variable (F : Face D A) (X : CxData A.fam.amb) {S₀ : IndefData (A.side F.P0 F.ψ0 X.zs)} {X₀ : BaseLevelRowSide D}
  (I : DivisionCompatibilityData D A F.P0 F.ψ0 F.P1 F.ψ1 X.zs S₀ (X.data F.cr true) X₀ (F.Dc X.zs))
variable {Sp : SPer (F.Dc X.zs)} {C : ColData (F.Dc X.zs) Sp (X.data F.cr true)}
  {NuC : ∀ u, Submodule (𝓞 D.what₂.LL) (Fin ((F.Dc X.zs).a u) → D.what₂.LL)}
namespace GlobalTheory.Mem.SJ
namespace Read
theorem _root_.solution (h : DivisionCompatible D A F.P0 F.ψ0 F.P1 F.ψ1 X.zs S₀ (X.data F.cr true) X₀ C NuC I) :
    (Read.ofTie F X I h.tup).ReadingFormsSpanGoodSubspace ∧ (Read.ofTie F X I h.tup).IotaRd F.cr ∧ (Read.ofTie F X I h.tup).NuTie ∧
      (Read.ofTie F X I h.tup).RRTie F.cr ∧ Function.Bijective (Read.ofTie F X I h.tup).wU := by
  refine ⟨?_, fun y => ?_, fun u => ⟨NuC (I.wU u), h.cols.Nu u⟩, ⟨_, h.sharp.RR⟩, h.cols.wU_bij⟩
  · have FT : FormsTie D.what₂.embLL (I.jA A.μ0) (rH D A F.P1 F.ψ1 A.μ0) (rE D A F.P1 F.ψ1 A.μ0)
        (D.what₂.eOp (I.tup A.μ0)) := h.sharp.forms A.μ0
    obtain ⟨K1, K2⟩ := range_lvlOp_eq_range_lvlPr_mul_vE (A.fam.R A.μ0) (A.fam.lvl F.P1 F.ψ1)
    have hf : Submodule.span ℂ (Set.range fun y => I.jA A.μ0 ((rV0 D A F.P1 F.ψ1 A.μ0).mulVec y)) =
        D.what₂.V0 (I.tup A.μ0) := by
      show _ = LinearMap.range (D.what₂.eOp (I.tup A.μ0))
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨y, rfl⟩
        obtain ⟨x, hx⟩ := K2 y
        exact LinearMap.mem_range.2 ⟨I.jA A.μ0 x, (FT.op_eq x).trans (congrArg (I.jA A.μ0) hx.symm)⟩
      · have e : LinearMap.range (D.what₂.eOp (I.tup A.μ0)) = Submodule.span ℂ
            ((D.what₂.eOp (I.tup A.μ0)) '' Set.range fun i => I.jA A.μ0 (Pi.single i 1)) := by
          rw [LinearMap.range_eq_map, ← FT.span, Submodule.map_span]
        rw [e, Submodule.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        obtain ⟨y, hy⟩ := K1 (Pi.single i 1)
        exact Submodule.subset_span ⟨y, ((FT.op_eq _).trans (congrArg (I.jA A.μ0) hy)).symm⟩
    exact span_castForms h.tup.mu0 _ hf
  · have e1 : D.what₂.iota D.what₂.mu0 ((Read.ofTie F X I h.tup).jV y) =
        D.what₂.iota (I.tup A.μ0) (I.jA A.μ0 ((rV0 D A F.P1 F.ψ1 A.μ0).mulVec y)) :=
      iota_castForms h.tup.mu0 _
    have e2 := LinearMap.congr_fun (iota_sharp_side D (I.tup A.μ0)) (I.jA A.μ0 ((rV0 D A F.P1 F.ψ1 A.μ0).mulVec y))
    exact e1.trans (e2.symm.trans (h.sharp.iota A.μ0 y))
end Read
end GlobalTheory.Mem.SJ
