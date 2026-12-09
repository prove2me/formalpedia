-- Prove2me | solution 1 for GlobalTheory.HCAlphaGL.continuous_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T00:04:16.340246+00:00
-- url     : https://prove2.me/submissions/6da033ae-bf2a-43d5-9f72-d5874bd7d294

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_de.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZeroMemSphSpace
import Definitions.hex_01.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarishChandraReproducingFunctionGLinfinityStatement
import Definitions.hex_87.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraExistsReproducingTestFunctionGL
import Theorems.hex_22.hex_f0.Thm_GlobalTheory_CuspRep_val_mem_invSet
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.HCAlphaGL
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.HCAlphaGL
theorem _root_.solution (φ : Sm E a) (g : GA E a) :
    Continuous fun y : GL (Fin a) (Cinf E) => φ.1 (g * infGL E a y) := by
  have h1 : ContinuousOn (chart φ.1 g) (invSet E a) := (φ.2 g).continuousOn
  have h2 : Continuous fun y : GL (Fin a) (Cinf E) => toL y.val := by
    show Continuous fun y : GL (Fin a) (Cinf E) => (y : Matrix (Fin a) (Fin a) (Cinf E))
    exact Units.continuous_val
  have e : (fun y : GL (Fin a) (Cinf E) => φ.1 (g * infGL E a y)) = fun y => chart φ.1 g (toL y.val) :=
    funext fun y => (chart_val φ.1 g y).symm
  rw [e]
  exact h1.comp_continuous h2 fun y => val_mem_invSet y
end GlobalTheory.HCAlphaGL
