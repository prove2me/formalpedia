-- Prove2me | Definitions.hex_34.hex_1b.Def_Formalism_LocalToGlobal_GlobalTheory_FamColP
-- name    : Formalism_LocalToGlobal_GlobalTheory_FamColP
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T05:55:58.504337+00:00
-- url     : https://prove2.me/theorems/341b96b1-3af6-5928-ad9b-b5a2c4821288
-- title:
--   Fam Col P
-- statement:
--   Definitions and structural lemmas for Fam Col P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamColP.lean

import Definitions.hex_62.hex_9b.Def_Formalism_LocalToGlobal_GlobalTheory_FamCol
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Definitions.hex_38.hex_ee.Def_Formalism_LocalToGlobal_GlobalTheory_ArithP
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_bd.hex_f8.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SecondPriceSumWeightsUncovered
import Definitions.hex_47.hex_6b.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ChainLatticeSizesModelEventually
import Definitions.hex_4f.hex_33.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_AnalyticFirstToLatticeDiscriminant
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada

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
namespace Formalism.L2.GlobalTheoryTheory.FamCol
open Formalism Formalism.BasicNotions Formalism.HN Formalism.LFunctionChainParameters Formalism.L2.Col Formalism.L2.DIV
section One
variable {K : Type} [Field K] [NumberField K] [StarRing K] {I : Type}
variable {C : ColObj K I} {P : PlDat K I}
variable [IsTotallyComplex K] {m : ℕ} (R : RowArg C)
end One
section Two
variable {K : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] {I : Type} {m : ℕ}
  (C : ColIface K I) {P : PlDat K I} (R : RowArg C.toColObj)
end Two
section Three
variable {K : Type} [Field K] [NumberField K] [StarRing K] {I : Type} {P : PlDat K I}
end Three
section Family
open Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
  Formalism.LFunctionChainParameters.LChain2
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] {W : H → Type} [∀ u0, Fintype (W u0)] {m : ℕ}
end Family
section Rec
end Rec
section FamPt
open Formalism.MainNotions
variable {eps : ℝ} (Fm : FamP eps) {x : ℝ} (hx : Fm.x1 < x) (i : Fm.Ix x) {Del h0 : ℕ}
@[reducible] def plOfFam (Lv : Arith.Lev (Arith.datumOf (Fm.D x i) (Fm.L x i) Del h0)) (sd : (Fm.D x i).what₂.LL) :
    PlDat (Fm.D x i).what₂.LL (Fm.D x i).what₂.Word :=
  ⟨Arith.datumOf (Fm.D x i) (Fm.L x i) Del h0, Arith.cstOf Fm, Lv, sd, fun u => (Fm.D x i).s.letter u⟩
variable {Lv : Arith.Lev (Arith.datumOf (Fm.D x i) (Fm.L x i) Del h0)} {sd : (Fm.D x i).what₂.LL}
end FamPt
section Tied
open Formalism.MainNotions Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LHost
end Tied
section Conc
end Conc
section Dat
end Dat
section ConcNum
open Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain2
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]
namespace GlobTied
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {num : ScNum} {G : Glob} {TT : Finset H}
  {a : H → ℝ} {w : Fin R.m → E0 × H → ℝ} (T : GlobTied W num G TT a w)
include T
end GlobTied
end ConcNum
end Formalism.L2.GlobalTheoryTheory.FamCol
end


