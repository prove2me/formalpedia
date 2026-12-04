-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.classFrameAll_pi_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:21:13.075581+00:00
-- url     : https://prove2.me/submissions/f63e3068-95ac-4fdc-9a45-485e9abb8ef9

import Mathlib
import Definitions.hex_bd.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealDecompL
import Definitions.hex_a5.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO3FrameValTrans
import Definitions.hex_a2.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ScalarAgreeRatCOfScalT
import Definitions.hex_02.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameMoveH
import Definitions.hex_9f.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameSDecomp
import Definitions.hex_73.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameAll
import Theorems.hex_48.hex_9d.Thm_Formalism_L2_SG_RealObj_InfCut_sinfU_inv
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets
  Formalism.L2.SG.MassDataConc Formalism.L2.SG.MassDataForm MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (Y : Formalism.L2.SG.Full.Full X)
  (u u' : D.what₂.Word) (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E)
  (ψ : AddChar (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF X.B.I.F) ℂ) (sd C Th : ℝ)
  (vR : Term D u u' (X.Fu u) (Y.what₂ u) → ℝ) (Q : Formalism.L2.SG.PairVal.PairSys D u u' (X.Fu u) (Y.what₂ u))
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (i0 i0' : ∀ _ : NumberField.InfinitePlace X.B.I.F, Fin D.R.k) (νq : X.B.I.Ginf → Measure X.B.I.Ginf)
  (κ : Term D u u' (X.Fu u) (Y.what₂ u) → ℕ)
namespace Formalism.L2.SG.Pf.RowForm
theorem _root_.solution (w : D.what₂.Word) {k g h : X.B.I.Ginf} (hk : k ∈ X.SinfU w) (hg : g ∈ X.SinfU w)
    (hh : h ∈ X.SinfU w) (e : X.piU w k = X.piU w g⁻¹ * X.piU w h) :
    X.piU w k⁻¹ = X.piU w h⁻¹ * X.piU w g := by
  have rep := X.piU_rep w
  have hki := Formalism.L2.SG.RealObj.InfCut.sinfU_inv X w hk
  have hgi := Formalism.L2.SG.RealObj.InfCut.sinfU_inv X w hg
  have hhi := Formalism.L2.SG.RealObj.InfCut.sinfU_inv X w hh
  have e1 : X.piU w k * (X.piU w h⁻¹ * X.piU w g) = 1 := by
    rw [e, mul_assoc, ← mul_assoc (X.piU w h), ← rep.2.1 h hh h⁻¹ hhi, mul_inv_cancel, rep.1, one_mul,
      ← rep.2.1 g⁻¹ hgi g hg, inv_mul_cancel, rep.1]
  calc X.piU w k⁻¹ = X.piU w k⁻¹ * (X.piU w k * (X.piU w h⁻¹ * X.piU w g)) := by rw [e1, mul_one]
    _ = X.piU w h⁻¹ * X.piU w g := by rw [← mul_assoc, ← rep.2.1 k⁻¹ hki k hk, inv_mul_cancel, rep.1, one_mul]
end Formalism.L2.SG.Pf.RowForm
