-- Prove2me | solution 1 for GlobalTheory.FinPl.RamUnit.rep_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:02:30.330408+00:00
-- url     : https://prove2.me/submissions/b76d9bd2-f5de-4fd0-8638-e18c2ffa7c04

import Mathlib
import Definitions.hex_45.hex_53.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_DoubleCollapse
import Definitions.hex_fd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RamifiedOperatorBijectiveFiniteTranslationCombin
import Definitions.hex_df.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairOperatorStatement
import Definitions.hex_51.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SetIntegralFundamentalDomainRightTranslateInvari
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumWithLatKerEqMulSumWithKerLat
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousIntegralCompactAutomorphicQuotientPara
import Definitions.hex_7c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RamUnitaryHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing GlobalTheory.IndefiniteRowSideFullHecke.AdjointOperatorIdentities
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.RamUnit
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {p : SplitPt D k} {S : HSp D} {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.FinPl.RamUnit
theorem _root_.solution (β : Frame p S n) (g : GL n k) (f : GA D S → ℂ) (x : GA D S) :
    β.rep g f x = f (x * β.gl g) := rfl
end GlobalTheory.FinPl.RamUnit
