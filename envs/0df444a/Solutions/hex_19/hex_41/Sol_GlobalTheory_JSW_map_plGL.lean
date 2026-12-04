-- Prove2me | solution 1 for GlobalTheory.JSW.map_plGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:29:28.950154+00:00
-- url     : https://prove2.me/submissions/601794d4-8f63-49a1-bda5-2802a2d7eed4

import Mathlib
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_dc.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothSpanLeMspan
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_b0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableToGLEntry
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Theorems.hex_85.hex_0e.Thm_GlobalTheory_JSW_plGL_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory GlobalTheory.JSW
open GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
open Classical
namespace GlobalTheory.JSW
theorem _root_.solution (w : InfinitePlace E) (g : GL (Fin a) ℂ) (w' : InfinitePlace E) :
    Matrix.GeneralLinearGroup.map (Pi.evalRingHom (fun _ : InfinitePlace E => ℂ) w') (plGL w g) =
      if w' = w then g else 1 := by
  classical
  ext i j
  change (plGL w g : Matrix (Fin a) (Fin a) (Cinf E)) i j w' = _
  rw [plGL_apply]
  split_ifs <;> rfl
end GlobalTheory.JSW
