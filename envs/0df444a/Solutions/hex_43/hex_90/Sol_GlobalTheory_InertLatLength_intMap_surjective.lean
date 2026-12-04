-- Prove2me | solution 1 for GlobalTheory.InertLatLength.intMap_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T19:05:33.374069+00:00
-- url     : https://prove2.me/submissions/2f5d952b-a4ac-48f8-8303-612858f4e875

import Mathlib
import Definitions.hex_c8.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_GraphHeightLattice
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_2f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrreducibleOfValued
import Definitions.hex_d2.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OrdLEqNegLog
import Definitions.hex_69.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DoublingNormDetInertPlaceLatticeLength
import Theorems.hex_21.hex_ab.Thm_GlobalTheory_LFun_InertChart_mem_intLoc_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InertLatLength
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.IndefiniteRowSideFullHecke.GraphHeightLattice
open GlobalTheory.LFun (toCompl latAt IsFrameAt)
open GlobalTheory.LFun.InertChart
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)} {n : ℕ}
namespace GlobalTheory.InertLatLength
theorem _root_.solution (hw : Formalism.UG.IsInertAt F E v w) (h : w.under (𝓞 F) = v) :
    Function.Surjective (intMap h) := by
  intro z
  obtain ⟨y, hy⟩ := (toCompl_bijective hw h).2 (z : w.adicCompletion E)
  have hy' : y ∈ intLoc F E v := (mem_intLoc_iff hw h y).2 (by rw [hy]; exact z.2)
  exact ⟨⟨y, hy'⟩, Subtype.ext hy⟩
end GlobalTheory.InertLatLength
