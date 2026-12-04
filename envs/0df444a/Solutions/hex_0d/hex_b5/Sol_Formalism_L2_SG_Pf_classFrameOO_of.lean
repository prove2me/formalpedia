-- Prove2me | solution 1 for Formalism.L2.SG.Pf.classFrameOO_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:11:46.708959+00:00
-- url     : https://prove2.me/submissions/d1a97dd0-2202-4685-b687-1364de9bf06c

import Mathlib
import Definitions.hex_d4.hex_c9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrame
import Definitions.hex_34.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ClassFrameCut
import Theorems.hex_cb.hex_e8.Thm_Formalism_L2_SG_Pf_RowForm_cTerm_irrel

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.Pf.RowForm
  MeasureTheory
namespace Formalism.L2.SG.Pf
theorem _root_.solution {D : D7} (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
    (vR : Term D u u' (X.Fu u) (Y.what₂ u) → ℝ)
    (i0 i0' : ∀ _ : NumberField.InfinitePlace X.B.I.F, Fin D.R.k) (νq : X.B.I.Ginf → Measure X.B.I.Ginf)
    (κ : Term D u u' (X.Fu u) (Y.what₂ u) → ℕ)
    (hB : NormalFormC X Y u u' vR i0 i0' νq κ)
    (hC : CommonFrameC X Y u u' vR i0 i0' νq κ) (hV : LemmaVLiftC X Y u u' κ) (hAt : AtPtRelevantC X Y u u') :
    ClassFrameOO X Y u u' vR i0 i0' νq κ := by
  intro R ρ
  obtain ⟨U, U', ζ, hζ, hU⟩ := hC R ρ
  refine ⟨U, U', ζ, hζ, fun s => ?_⟩
  by_cases hs : s.1.relevant
  · obtain ⟨A, B, hAB⟩ := hB R ρ s hs
    have h1 := hAB.trans (hU s A B hAB)
    unfold chiOO frameVal at h1
    rw [h1, smul_smul]
  · rw [hV R ρ s hs, smul_zero, cTerm_irrel X Y u u' vR hAt _ hs, mul_zero, zero_smul]
end Formalism.L2.SG.Pf
