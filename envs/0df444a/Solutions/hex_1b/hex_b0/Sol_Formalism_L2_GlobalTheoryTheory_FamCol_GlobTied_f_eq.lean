-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamCol.GlobTied.f_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T06:43:17.841741+00:00
-- url     : https://prove2.me/submissions/aa3beb8b-9ae4-4552-9162-5ea834c983d5

import Definitions.hex_62.hex_9b.Def_Formalism_LocalToGlobal_GlobalTheory_FamCol
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Definitions.hex_38.hex_ee.Def_Formalism_LocalToGlobal_GlobalTheory_ArithP
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_bd.hex_f8.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SecondPriceSumWeightsUncovered
import Definitions.hex_47.hex_6b.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ChainLatticeSizesModelEventually
import Definitions.hex_4f.hex_33.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_AnalyticFirstToLatticeDiscriminant
import Definitions.hex_34.hex_1b.Def_Formalism_LocalToGlobal_GlobalTheory_FamColP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamCol
open Formalism Formalism.BasicNotions Formalism.HN Formalism.LFunctionChainParameters Formalism.L2.Col Formalism.L2.DIV
open Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain2
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]
open Formalism.L2.GlobalTheoryTheory.FamCol.GlobTied
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {num : ScNum} {G : Glob} {TT : Finset H}
  {a : H → ℝ} {w : Fin R.m → E0 × H → ℝ} (T : GlobTied W num G TT a w)
include T
namespace Formalism.L2.GlobalTheoryTheory.FamCol.GlobTied
theorem _root_.solution : X.f = (PhiSet (H := H)).card := by
  unfold Fields.f
  rw [Fintype.card_congr T.σ, Fintype.card_coe]
end Formalism.L2.GlobalTheoryTheory.FamCol.GlobTied
