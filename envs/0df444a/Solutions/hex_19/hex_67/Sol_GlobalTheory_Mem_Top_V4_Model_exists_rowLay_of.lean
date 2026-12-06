-- Prove2me | solution 1 for GlobalTheory.Mem.Top.V4.Model.exists_rowLay_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:46:57.71781+00:00
-- url     : https://prove2.me/submissions/26915156-c280-4c28-8b4c-ac888108eab2

import Mathlib
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_63.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsMuIsRamified
import Definitions.hex_f3.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotMtStableOfFree
import Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordMapBasisFun
import Definitions.hex_3f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsProvisionalDivX
import Definitions.hex_6e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsParametersOver
import Definitions.hex_2c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulMemOfSpan
import Definitions.hex_7c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FourMulRootLt
import Definitions.hex_e4.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsStagesClauses
import Theorems.hex_15.hex_c1.Thm_GlobalTheory_Mem_Top_V4_Model_lidx_zero
import Theorems.hex_19.hex_bc.Thm_Formalism_BasicNotions_D7_perCol_zero
import Theorems.hex_08.hex_5b.Thm_Formalism_BasicNotions_DV_exists_blocks
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_c8.hex_f4.Thm_GlobalTheory_EX_DC_HostExQW_imp
import Theorems.hex_96.hex_b4.Thm_GlobalTheory_EX_DC_HostWW_imp
import Theorems.hex_88.hex_aa.Thm_GlobalTheory_EX_DC_ObjC_imp
import Theorems.hex_29.hex_ab.Thm_GlobalTheory_EX_DQ_Model_sat_stable
import Theorems.hex_69.hex_e8.Thm_GlobalTheory_EX_HostExP_imp
import Theorems.hex_89.hex_29.Thm_GlobalTheory_EX_HostExW_imp
import Theorems.hex_f4.hex_52.Thm_GlobalTheory_EX_KitExW_imp
import Theorems.hex_fa.hex_81.Thm_GlobalTheory_EX_KitEx_imp
import Theorems.hex_4e.hex_02.Thm_GlobalTheory_EX_OB_RecEx_imp
import Theorems.hex_f4.hex_51.Thm_GlobalTheory_EX_SzRow_imp
import Theorems.hex_fa.hex_5d.Thm_GlobalTheory_Mem_GaloisStage_exists_nStage_of_rows
import Theorems.hex_1b.hex_7b.Thm_GlobalTheory_Mem_Top_EvG_imp
import Theorems.hex_6e.hex_4e.Thm_GlobalTheory_Mem_Top_LgOn_imp
import Theorems.hex_72.hex_ce.Thm_GlobalTheory_Mem_Top_RecAtG_imp
import Theorems.hex_66.hex_bd.Thm_GlobalTheory_ProvRowSide_exists_p0Side
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ea.hex_3c.Thm_GlobalTheory_exists_provisionalDivX
import Theorems.hex_9b.hex_4a.Thm_P2M_GlobalTheory_Mem_Top_large__imp_d2106af18c96
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.V4 GlobalTheory.Mem.Top.V4.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField IsDedekindDomain
variable (hH : DC.HostExQ) (hLP : LevelPrime) (hSP : SmallPrimeOne) (h2b : StandardLattice.SiegelMassRatioCM)
set_option maxHeartbeats 1000000
namespace GlobalTheory.Mem.Top.V4.Model
theorem _root_.solution (X : Stages) (η : ℝ) :
    ∃ (W : RowsRest X.B X.C) (V : DivStage X.B X.C W) (S : SStage X.B X.C W) (N : NStage X.B X.C W),
      W.muAt = X.W.muAt ∧ W.muTw = X.W.muTw ∧ W.Drows = X.W.Drows ∧ V.div.etaF = η ∧ DQ.MtStableAt (assemble X.B X.C W V S N X.G) ∧
      ∃ p0 Z, RowLay (assemble X.B X.C W V S N X.G) p0 Z := by
  obtain ⟨kb, ks, hk⟩ := DV.exists_blocks X.toD7
  let W := plainRows X.W kb ks
  obtain ⟨N, -⟩ := GaloisStage.exists_nStage_of_rows X.B X.C W X.N.toLocStage (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl)
  let V₀ : DivStage X.B X.C W := { X.V with }
  let S : SStage X.B X.C W := { X.S with }
  let D := assemble X.B X.C W (setRR V₀ η) S N X.G
  obtain ⟨p0, hp, -⟩ := GlobalTheory.ProvRowSide.exists_p0Side D
  haveI i1 : ∀ j, Subsingleton (D.what₂.Mj j) := fun _ => inferInstanceAs (Subsingleton (RowsModel.Euc 0))
  haveI i2 : ∀ μ j, Subsingleton (D.what₂.MtL μ j) := fun _ _ => inferInstanceAs (Subsingleton (Fin 0 → X.B.LL))
  obtain ⟨Z, hZ⟩ := GlobalTheory.exists_provisionalDivX D fun j _ _ =>
    ⟨0, Module.Basis.empty _, fun _ _ i => i.elim0⟩
  refine ⟨W, setRR V₀ η, S, N, rfl, rfl, rfl, rfl,
    fun (μ : X.C.Tup) a y hy => DQ.Model.sat_stable X.B.embLL (X.W.Mtilde μ) a y hy, p0, Z, fun _ => Iff.rfl, hp, fun j _ _ τ => hk j τ,
    fun _ _ _ _ _ h => absurd rfl h, fun u φ x => ?_, fun π => π.2.imp (fun h => ⟨⟨0, h⟩, rfl⟩) (fun h => ⟨⟨0, h⟩, rfl⟩), fun _ _ _ _ _ => ⟨rfl, rfl⟩,
    ⟨fun μ j w _ _ => ?_, fun μ j w _ _ => (lidx_zero _ _ _).symm⟩, hZ⟩
  · have h0 : D.what₂.sec D.what₂.mu0 x = 0 := by
      have : D.what₂.sec D.what₂.mu0 x ∈ D.what₂.Qsp D.what₂.mu0 := Subtype.property _
      obtain ⟨y, hy⟩ := this.1
      exact hy.symm
    exact (h0 ▸ D.perCol_zero u φ).symm
  · haveI : Subsingleton (Z.MjH j).V := (Idx.jM_inj Z j).subsingleton
    exact (lidx_zero _ _ _).symm
end GlobalTheory.Mem.Top.V4.Model
