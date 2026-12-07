-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.StepZero.tr_of_deco
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:56:51.929106+00:00
-- url     : https://prove2.me/submissions/93c8ee62-645f-4b3e-a88d-dd478a816cb4

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Definitions.hex_07.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LvSameZero
import Theorems.hex_d9.hex_63.Thm_GlobalTheory_Mem_Col2_TC_StepZero_mv_unique
import Theorems.hex_76.hex_65.Thm_GlobalTheory_Mem_Col2_TC_StepZero_cl_of_deco
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_d7.hex_62.Thm_GlobalTheory_LvT_StartTie_exists_lift
import Theorems.hex_e7.hex_cb.Thm_GlobalTheory_Mem_Col2_ClsZero_chartIndexLevelTwistPrimes_stepZero_eq_top
import Theorems.hex_1e.hex_f1.Thm_GlobalTheory_Mem_Col2_ClsZero_levelTypePrimes_stepZero_eq_colLev
import Theorems.hex_95.hex_a2.Thm_GlobalTheory_Mem_Col2_ClsZero_stepZero_corresponding_representatives_same_deco
import Theorems.hex_02.hex_fe.Thm_GlobalTheory_Mem_Col2_ClsZero_ys0
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_19.hex_ab.Thm_GlobalTheory_Mem_DetClass_exists_lift
import Theorems.hex_0a.hex_be.Thm_GlobalTheory_TestLat_WeylLocal_exists_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.StepZero
open GlobalTheory.LvT.StartTie
attribute [local instance] starE
variable {B : Base} {X : PreX B.toPre} {I : TC B X}
namespace GlobalTheory.Mem.Col2.TC.StepZero
theorem _root_.solution (h : I.Ok) (u : B.Word) (a : I.ι) (hf : (I.stp u I.mu0 0).Free) (b : Idx I.sel (I.tup I.mu0) (I.idx I.mu0) 0)
    (b' : Idx I.sel (I.tup a) (I.idx a) 0) (q : PtAt B.R I.sel (I.tup I.mu0) (I.cst I.mu0) u 0) (q' : PtAt B.R I.sel (I.tup a) (I.cst a) u 0)
    (e : q'.1.1.deco = q.1.1.deco) (σ : B.fields.K →+* ℂ) :
    (I.stp u a 0).trTo B.fields.emb σ b' q' = (I.stp u I.mu0 0).trTo B.fields.emb σ b q := by
  have hcl := cl_of_deco h u a b' b b' q q' e
  have h0 : (show PtAt B.R I.sel (I.tup I.mu0) (I.cst I.mu0) u 0 from (I.stp u I.mu0 0).rep ((I.stp u I.mu0 0).cl b q)).1.1.deco =
      (show PtAt B.R I.sel (I.tup a) (I.cst a) u 0 from (I.stp u a 0).rep ((I.stp u a 0).cl b' q')).1.1.deco := by
    have := ClsZero.stepZero_corresponding_representatives_same_deco h u a b' ((I.stp u I.mu0 0).cl b q)
    rw [← hcl] at this
    exact this.symm
  have hm := (I.stp u a 0).mv_smul b' q'
  obtain ⟨g, g1, g2, g3⟩ := exists_lift (fun N => ClsZero.ys0 I.mu0 ▸ rfl)
    ((ClsZero.levelTypePrimes_stepZero_eq_colLev h I.mu0 b).trans (ClsZero.levelTypePrimes_stepZero_eq_colLev h a b').symm) (ClsZero.chartIndexLevelTwistPrimes_stepZero_eq_top h I.mu0 b) (ClsZero.chartIndexLevelTwistPrimes_stepZero_eq_top h a b')
    ((I.stp u a 0).mv b' q') ((I.stp u I.mu0 0).rep ((I.stp u I.mu0 0).cl b q)) q ((I.stp u a 0).rep ((I.stp u a 0).cl b' q')) h0
    (e.symm.trans (congrArg (fun r : PtAt B.R I.sel (I.tup a) (I.cst a) u 0 => r.1.1.deco) hm).symm)
  have hg : (I.stp u I.mu0 0).mv b q = g := mv_unique _ hf b q g g1
  show (I.stp u a 0).tr B.fields.emb σ b' _ = (I.stp u I.mu0 0).tr B.fields.emb σ b _
  rw [hg]
  exact congrArg₂ (trFr B.fields.emb σ) (congrArg (ufGL B.fields.E (B.R.N 0)) g2.symm) g3.symm
end GlobalTheory.Mem.Col2.TC.StepZero
