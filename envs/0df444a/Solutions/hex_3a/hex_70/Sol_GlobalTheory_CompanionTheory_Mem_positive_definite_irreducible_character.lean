-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Mem.positive_definite_irreducible_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:17:35.04161+00:00
-- url     : https://prove2.me/submissions/a440401e-cc08-40a3-a255-a259e5e17c47

import Mathlib
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_DivisionCompatibleToSub2Indef2
import Definitions.hex_28.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_TiedLemmas
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_73.hex_dd.Def_Formalism_LocalToGlobal_HilbertRowConditions_CenterIdempotentAction
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_ab.hex_28.Def_Formalism_QuotientMetricDivisors_ClassSumDualLe
import Definitions.hex_f4.hex_e4.Def_Formalism_LocalRingCardinality_DataRows
import Definitions.hex_e4.hex_9d.Def_Formalism_HermitianLattices_StatementMaj
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_88.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IndefiniteSideRowLatticeAdopted
import Theorems.hex_9f.hex_c7.Thm_GlobalTheory_CompanionTheory_Mem_projection_matrix_idempotent_commute
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows
open scoped Matrix
namespace GlobalTheory.CompanionTheory.MemQ
end GlobalTheory.CompanionTheory.MemQ
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows
open scoped Matrix
end
section
open NumberField
open scoped Matrix MatrixOrder ComplexOrder
noncomputable section
namespace GlobalTheory.CompanionTheory.Mem
variable {K : Type} [Field K]
attribute [instance] Chain.inst1 Chain.inst2 Chain.inst3
namespace Chain
variable {m : ℕ} {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] (C : Chain m A B)
end Chain
end GlobalTheory.CompanionTheory.Mem
end
end
section
open NumberField GlobalTheory.CompanionTheory.Mem Formalism.DivisionValues
open scoped Matrix ComplexOrder
namespace GlobalTheory.CompanionTheory.Mem
end GlobalTheory.CompanionTheory.Mem
end
section
open NumberField GlobalTheory.CompanionTheory.Mem Formalism.DivisionValues Formalism.L2.DIV
open scoped Matrix ComplexOrder
namespace GlobalTheory.CompanionTheory.Mem
private theorem conjTranspose_form_pullback_eq_of_mul_eq {K : Type} [Field K] [StarRing K] {n d d0 : ℕ} (H : Matrix (Fin n) (Fin n) K)
    (E : Matrix (Fin n) (Fin d) K) (Pr : Matrix (Fin d) (Fin n) K) (E0 : Matrix (Fin n) (Fin d0) K) (c : K)
    (h : E * (Pr * E0) = E0) :
    (Pr * E0)ᴴ * (c • (Eᴴ * H * E)) * (Pr * E0) = c • (E0ᴴ * H * E0) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc (Pr * E0)ᴴ * (Eᴴ * H * E) * (Pr * E0) = (E * (Pr * E0))ᴴ * H * (E * (Pr * E0)) := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = E0ᴴ * H * E0 := by rw [h]
private theorem cutLat_cutLat_eq_of_mul_eq {K : Type} [Field K] [NumberField K] {n d d0 : ℕ} (E : Matrix (Fin n) (Fin d) K)
    (M : Matrix (Fin d) (Fin d0) K) (E0 : Matrix (Fin n) (Fin d0) K) (N : Submodule (𝓞 K) (Fin n → K))
    (h : E * M = E0) : cutLat M (cutLat E N) = cutLat E0 N := by
  ext x
  simp only [cutLat, Submodule.mem_comap, LinearMap.coe_restrictScalars, Matrix.mulVecLin_apply,
    Matrix.mulVec_mulVec, h]
end GlobalTheory.CompanionTheory.Mem
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows
open scoped Matrix
namespace GlobalTheory.CompanionTheory.MemQ
end GlobalTheory.CompanionTheory.MemQ
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows
open scoped Matrix
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows
open scoped Matrix
namespace GlobalTheory.CompanionTheory.MemQ
end GlobalTheory.CompanionTheory.MemQ
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows
open scoped Matrix
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows
open scoped Matrix
namespace GlobalTheory.CompanionTheory.MemQ
end GlobalTheory.CompanionTheory.MemQ
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows
open scoped Matrix
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows
open scoped Matrix
namespace GlobalTheory.CompanionTheory.MemQ
end GlobalTheory.CompanionTheory.MemQ
end
section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.L2.DIV Formalism.L2.Indef
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.Twist
end GlobalTheory.CompanionTheory.Twist
end
section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.L2.DIV Formalism.L2.Indef
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end
end

set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Mem Formalism.DivisionValues Formalism.L2.DIV
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Mem
namespace GlobalTheory.CompanionTheory.Mem
theorem _root_.solution : ImESpec → SubESpec → GaMatHom → GaMatAdj → LvlIdemSpec → IdemOfSpec → GoodAtSpec → CutOrthProj → LvlPartSpec → GoodPartSpec → LvlOpSpec → OrthProjExists → ∀ (K : Type) [Field K] [NumberField K] [StarRing K] (v0 : InfinitePlace K), IsConjAt v0 → ∀ (S : CSD K), (S.H.map v0.embedding).PosDef → ∀ (G : Type) [Group G] [Fintype G] (r : Representation K G S.Forms), S.ActGood r → ∀ (X : Finset (G → K)), (∀ χ ∈ X, IsAbsIrrChar χ) → ∀ (P : Subgroup G) (ψ : P →* Kˣ), S.lvlE r P ψ * (S.lvlPr r P ψ * S.V0E r X P ψ) = S.V0E r X P ψ ∧ (S.goodPartProjection r X P ψ * S.lvlE r P ψ) * (S.lvlPr r P ψ * S.V0E r X P ψ) = 1 ∧ LinearMap.range (S.lvlPr r P ψ * S.V0E r X P ψ).mulVecLin = LinearMap.range (S.lvlOp r P ψ (idemOf X)).mulVecLin ∧ S.lvlOp r P ψ (idemOf X) * (S.lvlPr r P ψ * S.V0E r X P ψ) = S.lvlPr r P ψ * S.V0E r X P ψ ∧ (S.lvlPr r P ψ * S.V0E r X P ψ)ᴴ * S.lvlH r P ψ * (S.lvlPr r P ψ * S.V0E r X P ψ) = S.goodPartHermitianForm r X P ψ ∧ cutLat (S.lvlPr r P ψ * S.V0E r X P ψ) (S.lvlNab r P ψ) = S.Mt r X P ψ := by
  intro hImE hSubE hGaHom hGaAdj hLvlIdem hIdemOf hGood hCut hLvlPart hV0 hLvlOp hOrth
  intro K _ _ _ v0 hv0 S hpos G _ _ r hact X hX P ψ
  obtain ⟨hlvl, -⟩ := hLvlIdem K v0 hv0 G P ψ
  have hgood := hGood K v0 hv0 G X hX P ψ
  obtain ⟨hidem, hcent⟩ := hIdemOf K v0 hv0 G X hX
  obtain ⟨⟨h1, -⟩, hEP⟩ := hCut K v0 hv0 S hpos G r hact (lvlIdem P ψ) hlvl.idem hlvl.selfAdj
  obtain ⟨⟨h0, -⟩, hE0P0⟩ := hCut K v0 hv0 S hpos G r hact (goodAt X P ψ) hgood.idem hgood.selfAdj
  obtain ⟨-, hmul⟩ := hGaHom K S G r

  have hAA : S.gaMat r (idemOf X) * S.gaMat r (idemOf X) = S.gaMat r (idemOf X) := by
    rw [← hmul, hidem.idem]
  have hc : S.cutE r (lvlIdem P ψ) * S.cutPr r (lvlIdem P ψ) * S.gaMat r (idemOf X) =
      S.gaMat r (idemOf X) * (S.cutE r (lvlIdem P ψ) * S.cutPr r (lvlIdem P ψ)) := by
    rw [hEP, ← hmul, hcent, hmul]
  have hp : S.cutE r (goodAt X P ψ) * S.cutPr r (goodAt X P ψ) =
      S.gaMat r (idemOf X) * (S.cutE r (lvlIdem P ψ) * S.cutPr r (lvlIdem P ψ)) := by
    rw [hE0P0, hEP]
    exact hmul _ _
  obtain ⟨m1, m2, m3, m4⟩ := projection_matrix_idempotent_commute (S.gaMat r (idemOf X)) (S.cutE r (lvlIdem P ψ)) (S.cutPr r (lvlIdem P ψ))
    (S.cutE r (goodAt X P ψ)) (S.cutPr r (goodAt X P ψ)) h1 h0 hAA hc hp
  exact ⟨m1, m2, m3, m4, conjTranspose_form_pullback_eq_of_mul_eq S.H (S.cutE r (lvlIdem P ψ)) (S.cutPr r (lvlIdem P ψ))
    (S.cutE r (goodAt X P ψ)) ((Nat.card P : K)⁻¹) m1,
    cutLat_cutLat_eq_of_mul_eq (S.cutE r (lvlIdem P ψ)) (S.cutPr r (lvlIdem P ψ) * S.cutE r (goodAt X P ψ))
    (S.cutE r (goodAt X P ψ)) S.nabLat m1⟩
end GlobalTheory.CompanionTheory.Mem
