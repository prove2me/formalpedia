-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.Asm.twKer_whit_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:36:22.719816+00:00
-- url     : https://prove2.me/submissions/63be46c3-8d32-41dd-82ea-bb5155162b5c

import Definitions.hex_e6.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_StepForm
import Definitions.hex_6b.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnipotentBounds_UnipBLeDerUnipOne
import Theorems.hex_8b.hex_0f.Thm_PositivityTheory_RgUd_Form_Asm_twKer_mono
import Theorems.hex_59.hex_9f.Thm_PositivityTheory_RgUd_Form_Asm_unipB_le_derUnip_one
import Theorems.hex_ee.hex_7d.Thm_PositivityTheory_RgUd_Form_Asm_lvlChar_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.LocGL
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.Asm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Form.Asm
theorem _root_.solution {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V)
    (ψ : AddChar k Circle) :
    twKer π (unipB k (Fin N)) (whitChar ψ N) ≤ twKer π (derUnip k N 1) (lvlChar k ψ N 1) := by
  refine twKer_mono π (unipB_le_derUnip_one N) _ _ (fun u => ?_)
  rw [lvlChar_eq]
  rfl
end PositivityTheory.RgUd.Form.Asm
