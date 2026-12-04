-- Prove2me | solution 1 for GlobalTheory.JSW.WhitModel.NA_inter_supS_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:20:20.238825+00:00
-- url     : https://prove2.me/submissions/de4ce6fe-6627-40cc-9c77-ba0d7574ae23

import Mathlib
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_31.hex_4c.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Equivariance
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_bf.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NAInterSupSSubset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.WhitModel
open GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace GlobalTheory.JSW.WhitModel
theorem _root_.solution (S : Finset (HeightOneSpectrum (𝓞 E))) (m : ℕ) :
    NA E (m + 1) ∩ supS E (m + 1) S ⊆ mirS E S m := by
  rintro u ⟨⟨h0, h1⟩, hS⟩
  refine ⟨hS, fun j => ?_⟩
  split_ifs with h
  · subst h; exact h1 _
  · exact h0 _ _ (lt_of_le_of_ne (Fin.le_last j) h)
end GlobalTheory.JSW.WhitModel
