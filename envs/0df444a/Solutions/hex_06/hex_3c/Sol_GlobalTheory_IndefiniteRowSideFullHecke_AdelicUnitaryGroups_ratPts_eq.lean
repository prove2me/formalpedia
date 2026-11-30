-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.ratPts_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T06:45:13.73997+00:00
-- url     : https://prove2.me/submissions/de92d322-5478-4d06-adf4-ec9267850809

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_65.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_AdelicUnitaryGroups

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  (hc : CMData F E) (V : HSpace E)
namespace GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups
theorem _root_.solution : ratPts hc V = HFinIn (AF F) hc.sig V.gram := by
  ext g
  constructor
  · rintro ⟨γ, rfl⟩; exact ⟨γ.1, γ.2, rfl⟩
  · rintro ⟨γ, hγ, e⟩; exact ⟨⟨γ, hγ⟩, Subtype.ext e⟩
end GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups
