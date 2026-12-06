-- Prove2me | solution 2 for GlobalTheory.TypeAsm.realPts_Gam_eq_trI_image_NOinf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:30:31.806166+00:00
-- url     : https://prove2.me/submissions/795c5da9-9003-4c55-b584-a0065b363cb5

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_fb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointGramMinorsAgreeProof
import Definitions.hex_1e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivFramesSameSecondLatticeFiberProof
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Definitions.hex_7c.hex_92.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibRat
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_ca.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointsBaseLatticeStabilizerFixedFrameUnipote
import Theorems.hex_ee.hex_ef.Thm_GlobalTheory_TypeAsm_GLinkPf_mem_gam_iff
import Theorems.hex_c6.hex_8c.Thm_GlobalTheory_TypeAsm_GLinkPf_trI_act
import Theorems.hex_6a.hex_98.Thm_GlobalTheory_TypeAsm_GLinkPf_eq_of_act
import Theorems.hex_cc.hex_0b.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_noratC_holds
import Theorems.hex_e8.hex_f8.Thm_Formalism_L2_SG_Pf_ratPt_holds
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise NNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TypeAsm
namespace GlobalTheory.TypeAsm
theorem _root_.solution : ∀ (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word) (C : Choice X 1), Std D large₂ →
    ∀ N : GlobalTheory.DegCnt.NF (HV D) D.R.rS, N.F = F0 X u → N.F' = F0 X u →
      GlobalTheory.DegVol.realPts (fun τ => phiV C τ) (N.Gam (VS D).L0 : Set ((VS D).V ≃ₗ[D.host.E] (VS D).V)) =
        trI C '' Formalism.L2.SG.PoincareInHH.PoincareSetting.NOinf X u := by
  intro D _ X _ u C _ N hF hF'
  ext m
  constructor
  · rintro ⟨n, hn, hm⟩
    have hL := (GLinkPf.mem_gam_iff u N hF hF' n).1 hn
    obtain ⟨x, hx⟩ := Formalism.L2.SG.Pf.ratPt_holds D X n hL.1.1
    refine ⟨x.1, (Formalism.L2.SG.Pf.NcReal.JX.NOf.noratC_holds X u x.1).2 ⟨x, n, hx, rfl, hL⟩, ?_⟩
    exact GLinkPf.eq_of_act C (GLinkPf.trI_act C hx) (fun τ y => hm τ y)
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨x, n, hx, rfl, hL⟩ := (Formalism.L2.SG.Pf.NcReal.JX.NOf.noratC_holds X u s).1 hs
    exact ⟨n, (GLinkPf.mem_gam_iff u N hF hF' n).2 hL, fun τ y => GLinkPf.trI_act C hx τ y⟩
end GlobalTheory.TypeAsm
