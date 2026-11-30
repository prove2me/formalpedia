-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.rowLevCard_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:47:08.303898+00:00
-- url     : https://prove2.me/submissions/9f4eae72-5fca-46c7-b511-8cd57784eab0

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_e4.hex_03.Def_Formalism_GL3MeanSquares_GenusMassVolumeResults
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_62.hex_ea.Def_Formalism_GL3MeanSquares_FinalB
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Theorems.hex_e1.hex_8b.Thm_Formalism_MainNotions_StandardLattice_card_GL_subtype_eq_card_matrix
import Theorems.hex_17.hex_10.Thm_Formalism_MainNotions_StandardLattice_det_eq_one_of_unitriangular
import Theorems.hex_75.hex_40.Thm_Formalism_MainNotions_StandardLattice_card_matrices_with_free_support
import Theorems.hex_ec.hex_f6.Thm_Formalism_MainNotions_StandardLattice_isLevel_iff_free_support
import Theorems.hex_2d.hex_a3.Thm_Formalism_MainNotions_StandardLattice_card_free_positions

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution : RowLevCard := by
  intro g k m hg hm he
  have : Fact g.Prime := ⟨hg⟩
  obtain ⟨c, hc⟩ := he
  obtain ⟨rS, hrS⟩ : ∃ rS, m / 2 - 1 = rS := ⟨_, rfl⟩
  have hn : k + m - 1 = rS + (k + 1) + rS := by omega
  rw [hrS, hn]
  have hdet : ∀ A : Matrix (Fin (rS + (k + 1) + rS)) (Fin (rS + (k + 1) + rS)) (ZMod g), IsRowLev k rS A → A.det = 1 := by
    intro A hA
    apply det_eq_one_of_unitriangular
    refine ⟨fun i j hji => ?_, hA.2.1⟩
    have hji' : j.val < i.val := hji
    by_cases c1 : blk rS k j.val < blk rS k i.val
    · exact hA.1 i j c1
    · refine hA.2.2.1 i j ?_ hji
      unfold blk at c1 ⊢
      split_ifs at c1 ⊢ <;> omega
  rw [card_GL_subtype_eq_card_matrix _ hdet]
  have e : Nat.card {A : Matrix (Fin (rS + (k + 1) + rS)) (Fin (rS + (k + 1) + rS)) (ZMod g) // IsRowLev k rS A} =
      Nat.card {A : Matrix (Fin (rS + (k + 1) + rS)) (Fin (rS + (k + 1) + rS)) (ZMod g) //
        ∀ i j, ¬ IsFreePosition k rS _ (i, j) → A i j = if i = j then 1 else 0} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun A => isLevel_iff_free_support k rS _ A)
  rw [e, card_matrices_with_free_support, card_free_positions, ZMod.card, pow_add]
  congr 2
  have : (rS + (k + 1) + rS) ^ 2 = (k + 1) ^ 2 + 2 * rS + 2 * (rS * (2 * k + 1 + 2 * rS)) := by ring
  rw [this]; omega
end Formalism.MainNotions.StandardLattice
