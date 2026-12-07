-- Prove2me | solution 2 for ReciprocityTheory.DiscreteGroups.LocalClassField.UnramifiedExtensions.mem_resK_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:48:47.776871+00:00
-- url     : https://prove2.me/submissions/35a9ae39-49d2-410c-8e93-cb8716a312aa

import Definitions.hex_77.hex_8c.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnrDefs
import Definitions.hex_0a.hex_93.Def_Lemmata_PadicNatCastNorm_NormNatCastOfNotDvd
import Definitions.hex_28.hex_bb.Def_Lemmata_FirstBlockLemmaC_Imports
import Definitions.hex_3d.hex_b5.Def_Lemmata_FirstBlockLemmaD_Imports
import Definitions.hex_10.hex_98.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormSubEqOneOfPowEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField ReciprocityTheory.DiscreteGroups.LocalClassField.UnramifiedExtensions
open _root_.Neutral.B1 ReciprocityTheory.DiscreteGroups.LocalClassField
variable {p : ℕ} [Fact p.Prime]
theorem solution (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (c : kbar p) :
    c ∈ resK p K ↔ ∃ x : Obar p, (x : PadicAlgCl p) ∈ K ∧ res x = c := by 
  exact Iff.rfl
