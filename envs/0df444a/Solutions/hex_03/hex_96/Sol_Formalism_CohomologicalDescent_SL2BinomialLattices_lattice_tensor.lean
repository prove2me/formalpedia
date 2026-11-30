-- Prove2me | solution 1 for Formalism.CohomologicalDescent.SL2BinomialLattices.lattice_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T23:29:49.971537+00:00
-- url     : https://prove2.me/submissions/2e13578c-48e5-48db-8d26-c89a72e7b5a5

import Definitions.hex_bf.hex_a4.Def_Formalism_PieriBlockIdeals_ExponentBoundCounterexample
import Definitions.hex_ca.hex_06.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ProdInitialMinorsMemDetSpan
import Definitions.hex_b5.hex_8f.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CountLeftInvSeqAlternatingWordEven
import Definitions.hex_ed.hex_77.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_MaxValEqZeroOfLt
import Definitions.hex_a6.hex_ee.Def_Formalism_RankGapBounds_RankGapProofs_FormsTensorLocalization
import Definitions.hex_4e.hex_01.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_SL2BinomialLattices
import Theorems.hex_fe.hex_99.Thm_Formalism_CohomologicalDescent_SL2BinomialLattices_map_baseChange_polyBC_eq_span
import Theorems.hex_fa.hex_61.Thm_Formalism_CohomologicalDescent_SL2BinomialLattices_map_mem_weyl_alt
import Theorems.hex_a4.hex_17.Thm_Formalism_CohomologicalDescent_LA_la_word_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f5.hex_c3.Thm_Formalism_GradedWeylDivisibility_bidetMem
import Theorems.hex_36.hex_04.Thm_Formalism_GradedWeylDivisibility_dualWeylMap
import Theorems.hex_48.hex_23.Thm_Formalism_GradedWeylDivisibility_lclosedeq_applyWord_map
import Theorems.hex_f8.hex_a4.Thm_Formalism_GradedWeylDivisibility_lclosedeq_hw_map
import Theorems.hex_cc.hex_b4.Thm_Formalism_GradedWeylDivisibility_ldlat_map_bidet
import Theorems.hex_68.hex_af.Thm_Formalism_GradedWeylDivisibility_standardMonomialSpanDomain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial CategoryTheory TensorProduct
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.SL2BinomialLattices
open Formalism.GradedWeylDivisibility Formalism.RankGapBounds.JumpSetsAlt Formalism.CohomologicalDescent.LA
universe u v u' v'
namespace Formalism.CohomologicalDescent.SL2BinomialLattices
theorem _root_.solution : LatticeTensor := by
  intro R O _ _ _ r n hn ν
  constructor
  · rw [map_baseChange_polyBC_eq_span]
    apply le_antisymm
    · apply Submodule.span_le.2
      rintro _ ⟨f, hf, rfl⟩
      exact map_mem_weyl_alt R O hn ν f hf
    · apply Submodule.span_le.2
      rintro _ ⟨w, rfl⟩
      apply Submodule.subset_span
      refine ⟨applyWord R w (hw R hn ν), la_word_mem R hn ν w, ?_⟩
      rw [← lclosedeq_applyWord_map, lclosedeq_hw_map]
  · intro _
    rw [map_baseChange_polyBC_eq_span]
    apply le_antisymm
    · apply Submodule.span_le.2
      rintro _ ⟨f, hf, rfl⟩
      exact dualWeylMap R O (algebraMap R O) r n ν f hf
    · rw [standardMonomialSpanDomain O r n ν]
      apply Submodule.span_le.2
      rintro _ ⟨K, sz, hsz, I, hshape, rfl⟩
      apply Submodule.subset_span
      exact ⟨bideterminant R sz hsz I, hshape ▸ bidetMem R r n K sz hsz I, ldlat_map_bidet _ sz hsz I⟩
end Formalism.CohomologicalDescent.SL2BinomialLattices
