-- Prove2me | solution 1 for GlobalTheory.GaussMean.Test.gaussSum_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:36:51.170568+00:00
-- url     : https://prove2.me/submissions/9e084218-9a97-48e9-bde7-f8ecfaa00555

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_7b.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaussDensDefinite
import Theorems.hex_4c.hex_d8.Thm_GlobalTheory_GaussMean_gauss_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.Test
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.AutInhab
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace GlobalTheory.GaussMean.Test
theorem _root_.solution {I I' : AutInst} {e : I'.E ≃+* I.E} {s : Bool} {x : Fin I.n → I.E}
    {A : Matrix (Fin I.n) (Fin I'.n) I.E} {xf : I.Gf} (h : IsPerpInst I I' e s x A xf) :
    gaussSum I (sgn I.E s) (1, xf) ≠ 0 := by
  intro h0
  have := ENNReal.tsum_eq_zero.1 h0 ⟨x, h.2.2.2.2.2.1, h.2.2.1⟩
  rw [ENNReal.ofReal_eq_zero] at this
  exact absurd this (not_le.2 (Finset.prod_pos fun v _ => gauss_pos _))
end GlobalTheory.GaussMean.Test
