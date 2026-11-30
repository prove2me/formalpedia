-- Prove2me | solution 1 for P2M_GlobalTheory_IndefiniteRowSideFullHecke_LemmaAtAllGoodPlaces_LemmaAll_aux__16b8dfd43277
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:21:54.394552+00:00
-- url     : https://prove2.me/submissions/a8f9c48b-1c4d-42ce-902d-fb0c7c4efd23

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_25.hex_60.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ReadingAllLemmas
import Theorems.hex_8a.hex_b5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LemmaAtAllGoodPlaces_GoodAll_goodTw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LemmaAtAllGoodPlaces
namespace GlobalTheory.IndefiniteRowSideFullHecke.LemmaAtAllGoodPlaces
namespace LemmaAll
theorem _root_.solution {D : Formalism.BasicNotions.D7} {bkP : BlochKatoReduction.BK D} {E : IntegralHeckeForms.XD D} {N0 : D.ntw.Tw → ℕ}
    (h : LemmaAll D bkP E N0) : IntegralHeckeForms.aux₃ D bkP E N0 := by
  intro i hi hs eps' he hF S hS A
  obtain ⟨Q, k', ψ', hg⟩ := h i hi hs eps' he hF S hS A
  exact ⟨Q, k', ψ', hg.goodTw⟩
end LemmaAll
end GlobalTheory.IndefiniteRowSideFullHecke.LemmaAtAllGoodPlaces
