-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.vIndepLiftC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:05:42.57537+00:00
-- url     : https://prove2.me/submissions/a66d86ef-2590-45cf-a477-cdccd69504e3

import Mathlib
import Definitions.hex_34.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ClassFrameCut
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_8d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO1FrameValPiIso
import Theorems.hex_48.hex_17.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryProducts_comp_smul_mid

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting MeasureTheory
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
  (vR : Term D u u' (X.Fu u) (Y.what₂ u) → ℝ)
  (i0 i0' : ∀ _ : NumberField.InfinitePlace X.B.I.F, Fin D.R.k) (νq : X.B.I.Ginf → Measure X.B.I.Ginf)
  (κ : Term D u u' (X.Fu u) (Y.what₂ u) → ℕ)
namespace Formalism.L2.SG.Pf.RowForm
theorem _root_.solution (hF : OOtNuC X Y u u' νq κ) (hNu : Formalism.L2.SG.RealObj.NuQOK X u u' νq)
    (hVI : Formalism.L2.SG.RealObj.VIndep X u u' 1 i0 i0' νq) : VIndepLiftC X Y u u' i0 i0' κ := by
  intro R ρ s hrel h₁ h₁' h₂ h₂' hD₁ hD₂
  obtain ⟨a, ha⟩ := hF R ρ s hrel
  have hV := hVI hNu s.1.pt.1 h₁ h₁' h₂ h₂' hD₁ hD₂
  unfold chiOO
  rw [ha, smul_smul, ClassFrameUnitaryProducts.comp_smul_mid, ClassFrameUnitaryProducts.comp_smul_mid, hV]
end Formalism.L2.SG.Pf.RowForm
