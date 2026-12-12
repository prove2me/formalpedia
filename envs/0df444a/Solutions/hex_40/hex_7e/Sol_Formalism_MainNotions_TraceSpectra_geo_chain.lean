-- Prove2me | solution 1 for Formalism.MainNotions.TraceSpectra.geo_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:05:51.400808+00:00
-- url     : https://prove2.me/submissions/eed18e63-dab1-433b-aace-43a0262b0fbc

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
import Theorems.hex_92.hex_38.Thm_Formalism_MainNotions_TraceSpectra_posU_bounds
import Theorems.hex_85.hex_8e.Thm_Formalism_MainNotions_NormalSetCounting_ll_between
import Theorems.hex_dc.hex_c0.Thm_Formalism_MainNotions_NormalSetCounting_restSpec
import Theorems.hex_33.hex_e9.Thm_Formalism_MainNotions_PairMembershipBlocks_restSpec
import Theorems.hex_86.hex_05.Thm_Formalism_MainNotions_Proposition5Numerics_dg_fr_le
import Theorems.hex_de.hex_97.Thm_Formalism_MainNotions_Proposition5Numerics_llPos_lt
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_93.hex_3d.Thm_P2M_Formalism_MainNotions_Proposition5Numerics_posU_ll__b1a4dc74e412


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
theorem _root_.solution (hV : Fr.Valid L₁ N₁) (hT : TieS Fr Dt) (j : ZMod J) (i : Fin (Dt.nch j)) (y : ℤ)
    (hy : y ∈ Fr.letters (segZ j)) :
    (y < posU Fr (Dt.nL j) (segZ j) i.val ↔ mlOf Fr Dt.nL j y ∈ Dt.chainML j i) ∧
      Dt.modelLet.vec (mlOf Fr Dt.nL j y) = LZ.vec y := by
  have hi : i.val < Dt.nL j + 1 := by have := i.isLt; have h2 := hT.2.2.2.2.1 j; omega
  have hpU := posU_bounds Dt hV hT j i
  have hcard := hT.2.1 j
  rcases restSpec n' r Fr L₁ N₁ hV J Dt.nL hT.2.1 j y hy with ⟨l, rfl, hm⟩ | ⟨m, rfl, hm⟩ | ⟨m, rfl, hm⟩
  · rw [hm, chain_mem Dt hT]
    have hl := l.isLt
    refine ⟨⟨fun h => Or.inr ⟨l, rfl, ?_⟩, ?_⟩, ?_⟩
    · by_contra hc
      push_neg at hc
      have hi' : i.val < Dt.nL j := lt_of_le_of_lt hc hl
      rw [Formalism.MainNotions.Proposition5Numerics.posU_ll' (Fr := Fr) (segZ j) (Dt.nL j) i.val hi'] at h
      rcases Nat.eq_or_lt_of_le hc with he | hlt
      · rw [he] at h
        exact lt_irrefl _ h
      · exact lt_asymm h (Formalism.MainNotions.Proposition5Numerics.llPos_lt (Fr := Fr) (segZ j) i.val l.val hlt (by rw [← hcard]; exact hl))
    · rintro (⟨m, hm'⟩ | ⟨l', hl', hlt⟩)
      · cases hm'
      · have hll : l = l' := eq_of_heq (ML.ll.inj hl').2
        subst hll
        by_cases hi' : i.val < Dt.nL j
        · rw [Formalism.MainNotions.Proposition5Numerics.posU_ll' (Fr := Fr) (segZ j) (Dt.nL j) i.val hi']
          exact Formalism.MainNotions.Proposition5Numerics.llPos_lt (Fr := Fr) (segZ j) l.val i.val hlt (by rw [← hcard]; exact hi')
        · have he : posU Fr (Dt.nL j) (segZ j) i.val = Fr.fr (segZ j) 0 := by
            unfold posU
            rw [if_neg hi', show i.val - Dt.nL j = 0 by omega]
          rw [he]
          exact (Formalism.MainNotions.NormalSetCounting.ll_between (Fr := Fr) (nL := Dt.nL) hT.2.1 j l).2
    · show Dt.sgn j l = decide (Even (llPos Fr (segZ j) l.val))
      exact hT.2.2.1 j l
  · rw [hm, chain_mem Dt hT]
    have hmr := m.isLt
    refine ⟨⟨fun h => absurd h (not_lt.2 ?_), fun h => ?_⟩, ?_⟩
    · exact le_trans hpU.2 (Formalism.MainNotions.Proposition5Numerics.dg_fr_le hV (segZ j) (Nat.zero_le _) (by omega))
    · rcases h with ⟨m', h'⟩ | ⟨l', h', _⟩ <;> cases h'
    · show true = decide (Even (Fr.fr (segZ j) (r - 1 - m.val)))
      exact (decide_eq_true (hV.2.2.2.2.1 _ _ (by omega)).2).symm
  · rw [hm, chain_mem Dt hT]
    have hmr := m.isLt
    refine ⟨⟨fun _ => Or.inl ⟨m, rfl⟩, fun _ => ?_⟩, ?_⟩
    · exact lt_of_le_of_lt (Formalism.MainNotions.Proposition5Numerics.dg_fr_le hV (segZ j - 1) (by omega) (by omega)) hpU.1
    · show true = decide (Even (Fr.fr (segZ j - 1) (r - 1 - m.val)))
      exact (decide_eq_true (hV.2.2.2.2.1 _ _ (by omega)).2).symm
end Formalism.MainNotions.TraceSpectra
