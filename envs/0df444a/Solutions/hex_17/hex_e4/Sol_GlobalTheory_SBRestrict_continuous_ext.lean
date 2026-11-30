-- Prove2me | solution 1 for GlobalTheory.SBRestrict.continuous_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:39:17.924995+00:00
-- url     : https://prove2.me/submissions/3398c621-6b5b-490f-a871-4f1513cfb11e

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_b2.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSubmoduleSupportClosed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix Topology
noncomputable section
open GlobalTheory GlobalTheory.SBRestrict
variable {k : Type} [Field k] {Y Y' : Type}
variable [TopologicalSpace k]
namespace GlobalTheory.SBRestrict
theorem _root_.solution [IsTopologicalRing k] (I : Set (Y × Y')) :
    Continuous (ext (k := k) I) := by
  refine continuous_pi fun r => continuous_pi fun q => ?_
  by_cases h : (r, q) ∈ I
  · simp only [ext, h, dite_true]; exact continuous_const
  · simp only [ext, h, dite_false]; fun_prop
end GlobalTheory.SBRestrict
