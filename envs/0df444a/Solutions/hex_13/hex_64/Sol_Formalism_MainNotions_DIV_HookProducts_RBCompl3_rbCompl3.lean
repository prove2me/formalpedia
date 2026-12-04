-- Prove2me | solution 1 for Formalism.MainNotions.DIV.HookProducts.RBCompl3.rbCompl3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:14:38.154685+00:00
-- url     : https://prove2.me/submissions/0b930755-d840-445e-8031-e48949dd5068

import Definitions.hex_17.hex_4d.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AbsPhFSubLeOfLe
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_eb.hex_e3.Def_Formalism_SharpRestriction_Divisibility_HookProducts_Compl3Record
import Theorems.hex_01.hex_51.Thm_Formalism_MainNotions_DIV_HookProducts_RBCompl3_compl3_record
import Theorems.hex_50.hex_96.Thm_Formalism_LFunctionChainParameters_LatticeToWeightTransfer_Model_sizes
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.RBCompl3
open Formalism.BasicNotions
namespace Formalism.MainNotions.DIV.HookProducts.RBCompl3
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) :
    ∃ C x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, Formalism.L2.DIV.Compl3 (Fm.L x i) (Fm.X x i) Fm.Csz C := by
  refine ⟨20 + 6 / eps, Fm.x1 + 1, fun x hx i => ?_⟩
  have hx1 : Fm.x1 < x := by linarith
  have h := compl3_record (Fm.D x i) (Fm.L x i) (Fm.X x i) Fm.Csz (Fm.params x hx1 i) (Fm.sizes x hx1 i)
  rwa [Fm.L_eps x i] at h
end Formalism.MainNotions.DIV.HookProducts.RBCompl3
