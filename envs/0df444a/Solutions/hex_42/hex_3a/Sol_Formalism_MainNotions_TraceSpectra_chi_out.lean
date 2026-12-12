-- Prove2me | solution 1 for Formalism.MainNotions.TraceSpectra.chi_out
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:05:45.035001+00:00
-- url     : https://prove2.me/submissions/f5f874d1-ba5f-4b48-a901-4629d1f8e770

import Definitions.hex_70.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_PlDefs
import Definitions.hex_4e.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RestPlOf
import Definitions.hex_33.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ProdRangeZmod
import Definitions.hex_04.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RenameMemSupported
import Definitions.hex_47.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_FrRevInj
import Definitions.hex_b2.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosULeIff
import Definitions.hex_2b.hex_1f.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValuationOneEqZero
import Definitions.hex_cd.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_MemLin
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_ce.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_MemSupportedOf
import Theorems.hex_e4.hex_bf.Thm_Formalism_MainNotions_TraceSpectra_chain_mem
import Theorems.hex_dc.hex_c0.Thm_Formalism_MainNotions_NormalSetCounting_restSpec
import Theorems.hex_33.hex_e9.Thm_Formalism_MainNotions_PairMembershipBlocks_restSpec
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TraceSpectra
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.TestSideWords.TwistedFiltration.G3 Formalism.MainNotions.G.GLWeightTheory
variable {n' r : ℕ} [NeZero n'] [NeZero r] {Fr : Frames n' r} {L₁ N₁ : ℕ} {p : ℕ} {O : Type} [CommRing O]
  [IsDomain O] [IsDiscreteValuationRing O] {J : ℕ} [NeZero J] (Dt : SignedChainData p O r J)
namespace Formalism.MainNotions.TraceSpectra
theorem _root_.solution (hV : Fr.Valid L₁ N₁) (hT : TieS Fr Dt) (j j' : ZMod J) (hj : j' ≠ j) (i : Fin (Dt.nch j)) (y : ℤ)
    (hy : y ∈ Fr.letters (segZ j')) : mlOf Fr Dt.nL j' y ∉ Dt.chainML j i := by
  rw [chain_mem Dt hT]
  rcases restSpec n' r Fr L₁ N₁ hV J Dt.nL hT.2.1 j' y hy with ⟨l, _, hm⟩ | ⟨m, _, hm⟩ | ⟨m, _, hm⟩ <;> rw [hm]
  · rintro (⟨m', h⟩ | ⟨l', h, _⟩)
    · cases h
    · exact hj (ML.ll.inj h).1
  · rintro (⟨m', h⟩ | ⟨l', h, _⟩) <;> cases h
  · rintro (⟨m', h⟩ | ⟨l', h, _⟩)
    · exact hj (sub_left_inj.1 (ML.wc.inj h).1)
    · cases h
end Formalism.MainNotions.TraceSpectra
