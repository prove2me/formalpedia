-- Prove2me | solution 1 for UpperTheory.GalC.Gen.rrDefTr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:55:46.292139+00:00
-- url     : https://prove2.me/submissions/e9fd07f4-ccd6-43cf-bd70-0d155fe2e81f

import Definitions.hex_73.hex_75.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NStageTrivialCharacterCoeffEqAlt
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_ef.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_BuDefQEta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Gen
open Formalism.BasicNotions Formalism.MainNotions NumberField
open GlobalTheory.HeightCounting
variable {D : D7} (Λ : Raw D)
set_option maxHeartbeats 1600000
set_option smartUnfolding false
namespace UpperTheory.GalC.Gen
theorem _root_.solution (h : DV.RRDef D) : DV.RRDef Λ.rec' := by
  have e : (rowsEta D.what₂ Λ.η Λ.hη).RRset = D.what₂.RRset := by
    first
      | rfl
      | with_unfolding_all rfl
  intro x
  have := h x
  rw [← e] at this
  exact this
end UpperTheory.GalC.Gen
