-- Prove2me | solution 1 for GlobalTheory.VolRatioCheck.embOf_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:37:09.853474+00:00
-- url     : https://prove2.me/submissions/8e3c7668-fa83-4b19-aa84-736ba284a994

import Mathlib
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_7f.hex_56.Def_Development_AbelianVarietyTheory_Counterexamples_PlaceInjectivity_PlaceInjective
import Theorems.hex_e8.hex_8a.Thm_Formalism_BasicNotions_factEmb
import Theorems.hex_0a.hex_5e.Thm_Formalism_FrobeniusOrbits_Final_cmType


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField MeasureTheory
open GlobalTheory GlobalTheory.VolRatioCheck
namespace GlobalTheory.VolRatioCheck
theorem _root_.solution (D : D7) (ρ : D.what₂.Tau) :
    embOf D ρ ∈ D.host.cmType :=
  ((factEmb D.R D.host).2 _).2 (D.eTau ρ).2
end GlobalTheory.VolRatioCheck
