-- Prove2me | solution 1 for GlobalTheory.PartialIdemSum.sum_mul_of_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:52:19.39168+00:00
-- url     : https://prove2.me/submissions/56255f92-357c-413f-b2d6-cd0fd2b336b8

import Mathlib
import Definitions.hex_4c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsLocFac
import Definitions.hex_a8.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdemAtUniqueOrth
import Definitions.hex_d7.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdempotentSumPartialProperties
import Theorems.hex_33.hex_50.Thm_GlobalTheory_PartialIdemSum_mul_sum_of_isIdemAt
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.AdForm GlobalTheory.LocMod GlobalTheory.Mem GlobalTheory.Mem.Col2 Formalism.L2.Col Formalism.L2.Forms
open scoped Classical
open GlobalTheory GlobalTheory.PartialIdemSum
namespace GlobalTheory.PartialIdemSum
theorem _root_.solution {D : D7} (S : Finset (Formalism.L2.DIV.Pl D.host.E)) (f : Formalism.L2.DIV.Pl D.host.E → AE D)
    (hf : ∀ P ∈ S, Formalism.L2.NTheta.IsIdemAt (f P) P) {x : AE D} {R : Formalism.L2.DIV.Pl D.host.E}
    (hx : Formalism.L2.NTheta.IsIdemAt x R) (hR : R ∉ S) : (∑ P ∈ S, f P) * x = 0 := by
  rw [mul_comm, mul_sum_of_isIdemAt hx S f hf, if_neg hR]
end GlobalTheory.PartialIdemSum
