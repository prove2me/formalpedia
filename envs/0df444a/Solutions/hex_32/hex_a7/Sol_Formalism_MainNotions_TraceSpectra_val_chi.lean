-- Prove2me | solution 1 for Formalism.MainNotions.TraceSpectra.val_chi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:24:24.34559+00:00
-- url     : https://prove2.me/submissions/bb3bb0b1-65bf-49b1-b4a2-1cc73882b87c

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
import Theorems.hex_40.hex_7e.Thm_Formalism_MainNotions_TraceSpectra_geo_chain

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
theorem _root_.solution (hVA : ValAeval) (hV : Fr.Valid L₁ N₁) (hT : TieS Fr Dt) (j : ZMod J) (i : Fin (Dt.nch j))
    (F : MvPolynomial (ℤ × Fin r) (KK O))
    (hF : F ∈ supported (KK O) {v : ℤ × Fin r | v.1 ∈ Fr.letters (segZ j)}) :
    valS LZ {y | y < posU Fr (Dt.nL j) (segZ j) i.val} F ≤
      valS Dt.modelLet (Dt.chainML j i) (chi Fr Dt.nL (KK O) j F) := by
  unfold chi
  refine hVA (KK O) ℤ (ML J Dt.nL r) r LZ Dt.modelLet {y | y < posU Fr (Dt.nL j) (segZ j) i.val}
    {y | y ∈ Fr.letters (segZ j)} (Dt.chainML j i) (mlOf Fr Dt.nL j) _ F hF ?_ ?_
  · intro v hvL hvS
    have hvL' : v.1 ∈ Fr.letters (segZ j) := hvL
    have hg := geo_chain Dt hV hT j i v.1 hvL'
    exact ⟨if_pos hvL', hg.1.1 hvS, hg.2⟩
  · intro v hvL hvS
    have hvL' : v.1 ∈ Fr.letters (segZ j) := hvL
    rw [if_pos hvL']
    exact X_mem_supported.2 (fun h => hvS ((geo_chain Dt hV hT j i v.1 hvL').1.2 h))
end Formalism.MainNotions.TraceSpectra
