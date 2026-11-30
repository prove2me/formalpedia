-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LChain2.first_variant_reduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:45:11.177298+00:00
-- url     : https://prove2.me/submissions/2a715dc5-3c82-49cf-bde9-8401584f7999

import Definitions.hex_f9.hex_bc.Def_Formalism_SizeWindowBrackets_Chain2aCoreNoAnalytic
import Definitions.hex_6e.hex_a6.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PChain
import Definitions.hex_2e.hex_29.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SlopeInequalityOfLattices
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_74.hex_45.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_AdmissibleSchurLemma
import Definitions.hex_76.hex_2f.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_OneLeThresholdMulPowers
import Definitions.hex_b2.hex_38.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_StronglyIrreducible
import Definitions.hex_3c.hex_be.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ProjectiveLines
import Definitions.hex_77.hex_1c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SlopeIneqMean
import Definitions.hex_18.hex_f8.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_HtGram
import Definitions.hex_13.hex_a3.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_PolygonSlopeSum
import Definitions.hex_95.hex_65.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SizeMu
import Definitions.hex_47.hex_6b.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ChainLatticeSizesModelEventually
import Theorems.hex_85.hex_ae.Thm_Formalism_LFunctionChainParameters_LChain2_sizeConditions_of_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField Matrix
open Formalism.HN
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LChain2
open Formalism Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
namespace Formalism.LFunctionChainParameters.LChain2
theorem _root_.solution : Core2aToCore := by
  rintro eD eL K cHH eK CL ε x ⟨H, i1, i2, i3, W, i4, i5, m, D, ell, G, C, cT, N, TT, T2, a, w, Fm, η, θ,
    hx, hε, heD, heL, hcHH, hHost, hB, hLoss⟩
  obtain ⟨hSet, hN5, hSI, hHHB, hFPar⟩ := sizeConditions_of_split D ell G C cT N TT T2 a w Fm η θ eK K CL hB
  obtain ⟨hLat, hPl, hSz, hv, hd, heB, hDIV, hE, hHC, hCnt, hSl, hHH, hFP, hWin, hRest, hCost, hSize⟩ := hB
  exact ⟨H, i1, i2, i3, W, i4, i5, TT, inferInstance, m, _, mkData G C.cHH D ell N TT T2 a w Fm, C, XppH H G,
    D, ell, N, TT, T2, a, w, Equiv.refl _, ePhi, η, XpTx G.x G.ε, θ, hx, hε, heD, heL, hcHH, hHost,
    ⟨fun _ => rfl, fun _ _ _ => rfl, rfl, rfl, fun _ => rfl⟩,
    ⟨hSet, hDIV, hE, hHC, hCnt, hSl, hN5, hLoss, hSI, hHHB, hFPar⟩, hWin, ⟨le_refl _, le_refl _⟩,
    hx ▸ hε ▸ hRest, hx ▸ hCost, hx ▸ hε ▸ hSize⟩
end Formalism.LFunctionChainParameters.LChain2
