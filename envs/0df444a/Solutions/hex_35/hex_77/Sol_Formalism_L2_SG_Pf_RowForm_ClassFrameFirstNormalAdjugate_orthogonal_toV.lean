-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.ClassFrameFirstNormalAdjugate.orthogonal_toV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T19:55:13.370352+00:00
-- url     : https://prove2.me/submissions/927eb061-dedd-47b9-a567-f036dfa8febc

import Mathlib
import Definitions.hex_e6.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_SecondNormalTransport
import Definitions.hex_76.hex_71.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_OrthogonalComplementRational
import Definitions.hex_ce.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_FinrankOrthAddLe
import Definitions.hex_90.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_FrameZEqLinZu
import Theorems.hex_dd.hex_97.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameFirstNormalAdjugate_orth_fvec
import Theorems.hex_e2.hex_cc.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameFirstNormalAdjugate_toV_famE
import Theorems.hex_2a.hex_d6.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameFirstNormalAdjugate_frame_zt
import Theorems.hex_16.hex_9c.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameFirstNormalAdjugate_toV_Mfam
import Theorems.hex_cc.hex_07.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameFirstNormalAdjugate_uue_le
import Theorems.hex_47.hex_ed.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_memOrthQ
import Theorems.hex_2b.hex_6a.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_orthAntiQ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
  Formalism.L2.SG.Pf.RowForm.ClassFramePositivePartDecomposition
open scoped Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.ClassFrameFirstNormalAdjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
  (s : Formalism.L2.SG.TermOp.GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u'))
namespace Formalism.L2.SG.Pf.RowForm.ClassFrameFirstNormalAdjugate
theorem _root_.solution {Λ : Submodule (𝓞 D.host.E) (VS D).V} {y : Fin X.B.I.n → X.B.I.E}
    (hy : orthogonalComplementRational X u u' (Mof X Y u u' s) y) :
    Formalism.L2.SG.Pf.Level.toV X y ∈ Hp Λ (lf D (X.Fu u)) s.frame := by
  have h1 : ∀ a, (VS D).hT ((X.Fu u).fvec a) (Formalism.L2.SG.Pf.Level.toV X y) = 0 := fun a => by
    rw [← toV_famE, ← Formalism.L2.SG.Pf.Level.iota_hE, hy.1 a, map_zero]
  have h2 : ∀ b, (VS D).hT (s.frame.fl.fvec b) (Formalism.L2.SG.Pf.Level.toV X y) = 0 := fun b => by
    rw [← toV_Mfam, ← Formalism.L2.SG.Pf.Level.iota_hE, hy.2 b, map_zero]
  have o1 := (orth_fvec (X.Fu u)).2 h1
  have o2 := (orth_fvec s.frame.fl).2 h2
  apply PI.UnitaryGroupMassFormula.ScalEquivGen.orthAntiQ (uue_le (Λ := Λ) (lf D (X.Fu u)) s.frame rfl (frame_zt X Y u u' s))
  rw [PI.UnitaryGroupMassFormula.ScalEquivGen.memOrthQ]
  intro x hx
  obtain ⟨x1, hx1, x2, hx2, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add, LinearMap.add_apply, PI.UnitaryGroupMassFormula.ScalEquivGen.memOrthQ.mp o1 x1 hx1,
    PI.UnitaryGroupMassFormula.ScalEquivGen.memOrthQ.mp o2 x2 hx2, add_zero]
end Formalism.L2.SG.Pf.RowForm.ClassFrameFirstNormalAdjugate
