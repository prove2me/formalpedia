-- Prove2me | solution 1 for GlobalTheory.VolRatioCheck.place_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:48:15.543427+00:00
-- url     : https://prove2.me/submissions/05ef2e9e-b463-4471-9edb-18a53e43e79d

import Mathlib
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_7f.hex_56.Def_Development_AbelianVarietyTheory_Counterexamples_PlaceInjectivity_PlaceInjective
import Theorems.hex_3f.hex_c8.Thm_GlobalTheory_VolRatioCheck_embOf_mem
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
theorem _root_.solution (D : D7) :
    Function.Injective fun ρ : D.what₂.Tau => InfinitePlace.mk (embOf D ρ) := by
  intro ρ ρ' h
  have hb := (factEmb D.R D.host).1
  rcases InfinitePlace.mk_eq_iff.1 h with h1 | h1
  · exact D.eTau.injective (Subtype.ext (hb.1 h1))
  · exfalso
    have e1 := embOf_mem D ρ
    have e2 := embOf_mem D ρ'
    rw [← h1] at e2
    exact (D.host.der.cmType.1 _).1 e1 e2
end GlobalTheory.VolRatioCheck
