-- Prove2me | Definitions.hex_3e.hex_63.Def_Formalism_LocalToGlobal_GlobalTheory_AnalyticConclusionOfProp25
-- name    : Formalism_LocalToGlobal_GlobalTheory_AnalyticConclusionOfProp25
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T06:27:45.406518+00:00
-- url     : https://prove2.me/theorems/3e630cc5-abaa-42f0-9718-4a29abd1116d
-- title:
--   Analytic Conclusion Of Prop25
-- statement:
--   Definitions and structural lemmas for Analytic Conclusion Of Prop25, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/AnalyticConclusionOfProp25.lean

import Definitions.hex_52.hex_df.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PrimeCongruenceConditions
import Definitions.hex_4f.hex_33.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_AnalyticFirstToLatticeDiscriminant
import Definitions.hex_44.hex_be.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmoothedRemainderRealIntegralFormula
import Mathlib
import Definitions.hex_bb.hex_91.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpNegLeDivPowFour
import Definitions.hex_0a.hex_c9.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PrimesInProgressionCountLowerBound
import Definitions.hex_a4.hex_5c.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmallPrimeFactorSumBound
import Definitions.hex_7d.hex_bf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PsiZeroIntegral
import Definitions.hex_d5.hex_dc.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HasDerivAtLogSquareAntiderivative
import Definitions.hex_08.hex_b4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ShortIntervalImpliesProgressionsStatement
import Definitions.hex_5b.hex_50.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SizeEstimates
import Definitions.hex_8a.hex_99.Def_Formalism_GL3MeanSquares_ZeroFreeRegionGl2PrimeChoiceResults
import Definitions.hex_b1.hex_4f.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_CongruenceSubgroupTorsionFree
import Definitions.hex_a2.hex_ad.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_NoExceptionalOfNoRealZero
import Definitions.hex_f1.hex_08.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PrimePairOfBoxAndWeakMeanSquareHypotheses
import Definitions.hex_26.hex_fa.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_BoxCountOfZeroDensity
import Definitions.hex_ad.hex_83.Def_Formalism_LocalToGlobal_GlobalTheory_GL2_Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.MergeGL2
open Formalism.LFunctionChainParameters Formalism.HermitianLattices
def EndFor (c' ε A C x : ℝ) (q d : ℕ) [Fact q.Prime] [Fact d.Prime] : Prop :=
  LBr2.PrimePairBounds ε C x q d ∧ Formalism.FrobeniusOrbits.HostHyp q d ∧ ∀ e : ℕ, ((2 ^ e : ℕ) : ℝ) ≤ x ^ A →
    ThickSetMeanBounds.ThinScales (LHost.hostData e q d) (LChain2.hostEll e q d) (Real.exp (x ^ (ε / 3)))
      (Real.exp (-c' * x ^ (ε / 8))) ∧
    ThickSetMeanBounds.ValuesAtX (LHost.hostData e q d) (LChain2.hostEll e q d) x ε C
def AnalyticEndW : Prop :=
  ∃ c' : ℝ, 0 < c' ∧ ∀ ε A C₂ C₂' x₂ C₄ x₄ : ℝ, 0 < ε → ε ≤ 1 → 0 < A → 0 < C₂ → 0 < C₄ →
    ZeroFreeRegionGL2.BoxCountHyp C₂ → ZeroFreeRegionGL2.BoxTailHyp ε C₂' x₂ → WeakMeanSquareEstimates.MeanSquareHypW ε C₄ x₄ →
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∃ (q d : ℕ) (_ : Fact q.Prime) (_ : Fact d.Prime), EndFor c' ε A C₂' x q d
def AnalyticEnd : Prop :=
  ∃ c' : ℝ, 0 < c' ∧ ∀ ε A C₂ C₂' x₂ C₄ x₄ : ℝ, 0 < ε → ε ≤ 1 → 0 < A → 0 < C₂ → 0 < C₄ →
    ZeroFreeRegionGL2.BoxCountHyp C₂ → ZeroFreeRegionGL2.BoxTailHyp ε C₂' x₂ → ZeroFreeRegionGL2.MeanSquareHyp ε C₄ x₄ →
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∃ (q d : ℕ) (_ : Fact q.Prime) (_ : Fact d.Prime), EndFor c' ε A C₂' x q d
def AnalyticEndSel : Prop :=
  ∃ c' : ℝ, 0 < c' ∧ ∀ ε A C₂ C₂' x₂ C₄ x₄ : ℝ, 0 < ε → ε ≤ 1 → 0 < A → 0 < C₂ → 0 < C₄ →
    ZeroFreeRegionGL2.BoxCountHyp C₂ → ZeroFreeRegionGL2.BoxTailHyp ε C₂' x₂ → WeakMeanSquareEstimates.MeanSquareHypW ε C₄ x₄ →
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → FiltrationCocycleLiftCriterion.QDExists ε C₂' x ∧
      ∃ (_ : Fact (FiltrationCocycleLiftCriterion.qSel ε C₂' x).Prime) (_ : Fact (FiltrationCocycleLiftCriterion.dSel ε C₂' x).Prime),
        EndFor c' ε A C₂' x (FiltrationCocycleLiftCriterion.qSel ε C₂' x) (FiltrationCocycleLiftCriterion.dSel ε C₂' x)
def AnalyticEndTied : Prop :=
  ∃ c' : ℝ, 0 < c' ∧ ∀ ε A C₂ C₂' x₂ C₄ x₄ : ℝ, 0 < ε → ε ≤ 1 → 0 < A → 0 < C₂ → 0 < C₄ →
    ZeroFreeRegionGL2.BoxCountHyp C₂ → ZeroFreeRegionGL2.BoxTailHyp ε C₂' x₂ → WeakMeanSquareEstimates.MeanSquareHypW ε C₄ x₄ →
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ D : Formalism.BasicNotions.D7, FiltrationCocycleLiftCriterion.QDTied D x ε C₂' →
      ∃ (_ : Fact D.host.q.Prime) (_ : Fact D.host.d.Prime), EndFor c' ε A C₂' x D.host.q D.host.d
def CVal0 : ℝ := 1200 * (Real.log 4 + 4) + 1
def q1At (ε x : ℝ) : ℕ := FiltrationCocycleLiftCriterion.qSel ε CVal0 x
def dAt (ε x : ℝ) : ℕ := FiltrationCocycleLiftCriterion.dSel ε CVal0 x
def AnalyticEndClosed : Prop :=
  ∃ c' : ℝ, 0 < c' ∧ ∀ ε A C₄ x₄ : ℝ, 0 < ε → ε ≤ 1 → 0 < A → 0 < C₄ →
    ZeroDensityInBoxes.ZeroDensityBox → WeakMeanSquareEstimates.MeanSquareHypW ε C₄ x₄ →
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → FiltrationCocycleLiftCriterion.QDExists ε CVal0 x ∧
      ∃ (_ : Fact (q1At ε x).Prime) (_ : Fact (dAt ε x).Prime), EndFor c' ε A CVal0 x (q1At ε x) (dAt ε x)
def AnalyticEndClosedTied : Prop :=
  ∃ c' : ℝ, 0 < c' ∧ ∀ ε A C₄ x₄ : ℝ, 0 < ε → ε ≤ 1 → 0 < A → 0 < C₄ →
    ZeroDensityInBoxes.ZeroDensityBox → WeakMeanSquareEstimates.MeanSquareHypW ε C₄ x₄ →
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ D : Formalism.BasicNotions.D7, FiltrationCocycleLiftCriterion.QDTied D x ε CVal0 →
      ∃ (_ : Fact D.host.q.Prime) (_ : Fact D.host.d.Prime), EndFor c' ε A CVal0 x D.host.q D.host.d
section LatticeGramTransferCondition
open Formalism Formalism.D5 Formalism.HN Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
  Formalism.LFunctionChainParameters.LChain2 Formalism.LFunctionChainParameters.LHost Formalism.LFunctionChainParameters.LBr2 Formalism.LFunctionChainParameters.LBrDiv Formalism.LFunctionChainParameters.SectionsFourToSixTransfer Formalism.LFunctionChainParameters.LChain6
def CoreAt (q d : ℕ) [Fact q.Prime] [Fact d.Prime] (A Cord eD eL K cHH eK eW KW ε x : ℝ) : Prop :=
  ∃ (e : ℕ) (Ω : Type) (_ : Fintype Ω)
    (W : Ω → HA e → Type) (_ : ∀ o u0, Fintype (W o u0)) (_ : ∀ o u0, Nonempty (W o u0)) (m : ℕ)
    (k : ℝ) (C : Consts) (N : ℕ)
    (TT T2 : Finset (HA e)) (a btH : Ω → HA e → ℝ) (w : Ω → HA e → Fin m → E0 × HA e → ℝ)
    (Fc : ∀ o u0, FamC (W o u0) m) (Rw : ∀ o u0, Rows (Fc o u0).toFam) (O : ∀ o, SizeCountLevelObjects (HA e) (W o) m TT)
    (Lp : HA e → Ω → LossP (HA e) m)
    (P : Formalism.LFunctionChainParameters.PrimeWindowSizeBounds.Par) (π : Ω → ℝ) (s sB : Finset ℕ) (BAD : ℕ → HA e → Prop) (Sig : ℕ → Ω → ℝ) (η κ off : ℝ)
    (g₁ g₂ : ℕ) (logOm C0 cZ cL cE5 c5 C0S : ℝ),
    C.eDiv ≤ eD ∧ C.eLoss ≤ eL ∧ 1 ≤ C.cHH ∧ C.cHH ≤ cHH ∧ ConstsBound C K ∧ 28 ≤ C.cSl1 ∧
    P.e₂ = e ∧ P.η = η ∧ (∀ o, (O o).Sc = P.Sc) ∧
    ((2 ^ e : ℕ) : ℝ) ≤ x ^ A ∧
    g₁.Prime ∧ g₂.Prime ∧
    PerHost e q d logOm ∧
    LossHyp (hostData e q d) (glob6 x ε k (hostV e q d) g₁ g₂ C.cHH) C N TT a w (fun o u0 => (Fc o u0).toFam) Lp P π s sB
      BAD Sig Cord eW KW ∧
    ∀ o, 0 < π o →
      Inputs6d (hostData e q d) (hostEll e q d) x ε k (hostV e q d) C N TT T2 (a o) (w o) (Fc o) (Rw o) (O o) η eK K logOm
        C0 cZ cL cE5 c5 C0S κ off (btH o) g₁ g₂
def Chain6AtClosed : Prop :=
  ∃ Cord : ℝ, 0 ≤ Cord ∧ ∀ eD eL A K cHH eK eW KW ε C₄ x₄ : ℝ, 0 < ε → ε < 1 / 4 → 0 < A → 0 < C₄ →
    ZeroDensityInBoxes.ZeroDensityBox → WeakMeanSquareEstimates.MeanSquareHypW ε C₄ x₄ →
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∃ (_ : Fact (q1At ε x).Prime) (_ : Fact (dAt ε x).Prime),
      (CoreAt (q1At ε x) (dAt ε x) A Cord eD eL K cHH eK eW KW ε x →
        Formalism.Gz x ≤ x ^ ((1 : ℝ) / 2 + (eD + eL + 6) * ε))
end LatticeGramTransferCondition
end Formalism.L2.GlobalTheoryTheory.MergeGL2


