-- Prove2me | solution 1 for GlobalTheory.UnrTate.valuation_le_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:21:12.879703+00:00
-- url     : https://prove2.me/submissions/f006f90b-20e8-4a64-aeeb-7ac3b4cb17c1

import Mathlib
import Definitions.hex_0d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValAtOfUnder
import Definitions.hex_e3.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdealCountLeOrder
import Theorems.hex_de.hex_e3.Thm_GlobalTheory_UnrTate_count_spanSingleton_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open GlobalTheory GlobalTheory.UnrTate
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.UnrTate
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) {𝔞 : FractionalIdeal (𝓞 E)⁰ E} {y : E} (hy : y ∈ 𝔞) :
    w.valuation E y ≤ WithZero.exp (-FractionalIdeal.count E w 𝔞) := by
  by_cases hy0 : y = 0
  · rw [hy0, map_zero]; exact zero_le'
  have hle : FractionalIdeal.spanSingleton (𝓞 E)⁰ y ≤ 𝔞 := (FractionalIdeal.spanSingleton_le_iff_mem).2 hy
  have hc := FractionalIdeal.count_mono E w ((FractionalIdeal.spanSingleton_ne_zero_iff).mpr hy0) hle
  rw [count_spanSingleton_eq w hy0] at hc
  have hv : w.valuation E y ≠ 0 := (map_ne_zero _).mpr hy0
  rw [← WithZero.exp_log hv, WithZero.exp_le_exp]
  linarith
end GlobalTheory.UnrTate
