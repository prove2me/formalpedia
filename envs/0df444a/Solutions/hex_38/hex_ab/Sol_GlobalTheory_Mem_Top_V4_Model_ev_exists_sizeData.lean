-- Prove2me | solution 1 for GlobalTheory.Mem.Top.V4.Model.ev_exists_sizeData
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:37:35.325778+00:00
-- url     : https://prove2.me/submissions/cfe2e0c5-1938-4beb-b251-b3826fca48c1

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
import Theorems.hex_af.hex_5c.Thm_GlobalTheory_EX_OB_exists_sizeData_over
import Theorems.hex_17.hex_28.Thm_GlobalTheory_Mem_Top_V4_Model_ev_and
import Theorems.hex_34.hex_29.Thm_GlobalTheory_Mem_Top_V4_Model_ev_imp
import Theorems.hex_74.hex_46.Thm_GlobalTheory_Mem_Top_V4_Model_ev_recOK
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
theorem solution : Ev fun K => ∀ (X : Stages) (f : Fr X.B.toPre) (T : TwDat X.B) (_ : _root_.GlobalTheory.Mem.Top.V4.Core K X f T),
    ∃ L : SizeData₂ X.toD7, L.sc = K.s ∧ WtEq L K.a K.b ∧ Val K.C K.cD K.ch L := by
  have h : Ev fun K => ∀ D : D7, Over D K.P K.Lv → RecOK K.s K.C K.cD D →
      ∃ L : SizeData₂ D, L.sc = K.s ∧ WtEq L K.a K.b ∧ Val K.C K.cD K.ch L := by
    refine ⟨1, one_pos, fun eps _ a1 _ a3 _ => ⟨⟨0, fun _ => 0, fun _ => 0, fun _ => 0⟩, fun C b1 _ _ => ⟨0, fun cD hcD =>
      ⟨402, fun ch hch => ?_⟩⟩⟩⟩
    obtain ⟨x0, h⟩ := exists_sizeData_over eps cD ch C a1 a3 b1 hcD hch
    refine ⟨x0, ?_⟩
    rintro K rfl rfl rfl d4 d5 D hO hR
    exact (h K.s K.P K.q1 K.a K.b K.c K.Lv D d4 d5 K.ok K.Gam_eq hO hR).2.1
  refine ev_imp (ev_and h ev_recOK) fun K H X f T c => H.1 _ ?_ (H.2 X f T c)
  obtain ⟨sp, hT, hY, hA, hV, hz, h, -⟩ := c.isOver
  exact ⟨sp, hT, hY, hA, hV, hz, X, h, rfl⟩
