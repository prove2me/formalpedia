-- Prove2me | solution 1 for GlobalTheory.GamMul.toGL_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:39:13.416026+00:00
-- url     : https://prove2.me/submissions/1b7c9ef2-9b0d-47ae-a9d7-8cd9c3e04e13

import Mathlib
import Definitions.hex_02.hex_86.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsSelfDualFor
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands
open GlobalTheory GlobalTheory.GamMul
variable {R : Type} [CommRing R]
namespace GlobalTheory.GamMul
theorem _root_.solution {n : ℕ} (g : GL (Fin n) R) : toGL (g : Matrix (Fin n) (Fin n) R) = g := by
  unfold toGL
  rw [dif_pos g.isUnit]
  exact Units.ext rfl
end GlobalTheory.GamMul
