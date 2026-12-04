-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.lattice_length_of_formulas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:00:13.085657+00:00
-- url     : https://prove2.me/submissions/9a09b2f0-a646-4c7f-99d3-4b14da9cdefa

import Definitions.hex_6e.hex_16.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PowSmulLatticeLeWeightLatticeTop
import Definitions.hex_03.hex_e2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfHeckeRamified
import Definitions.hex_59.hex_81.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SlopeFormulaOfCharacterFinite
import Definitions.hex_3c.hex_76.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SecondBranchInclLengthOfLengths
import Theorems.hex_b1.hex_a7.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rational_level_zero_of_integral
import Theorems.hex_4c.hex_df.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_weight_lattice_inclusions
import Theorems.hex_b8.hex_6b.Thm_Formalism_MainNotions_product_first_zeroth_parts_LemmaC_one
import Theorems.hex_60.hex_0e.Thm_Formalism_MainNotions_product_first_zeroth_parts_LemmaC_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (Tt : Formalism.L2.Forms.FormsTied D u) (h4 : HeckeIntegralLevelZero D u) (h9 : HeckeRamifiedLevelZero D u) (hL : BranchLatticeLengths D u) :
    LatticeInclusionLength D u := by
  intro w hw hs v
  have hR : Rat0 D u := rational_level_zero_of_integral w hw hs h4
  obtain ⟨hUB, hDS⟩ := h4 w hw hs v
  have ram := h9 v
  obtain ⟨hI1, hI2⟩ := weight_lattice_inclusions D u Tt w hw hs v
  obtain ⟨hL1, hL2⟩ := hL w hw hs v
  exact ⟨fun hd => ⟨hI1 hd, hL1 hd, LemmaC_one hR w hw v (hI1 hd) hUB hDS ram⟩,
    fun hb => ⟨hI2 hb, hL2 hb, LemmaC_two hR w hw v _ hb (hI2 hb) hUB hDS ram⟩⟩
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
