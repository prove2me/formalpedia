-- Prove2me | Definitions.hex_14.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RecursionInclusionExceptional
-- name    : Formalism_PieriBlockIdeals_PieriColumnMinors_RecursionInclusionExceptional
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T06:55:53.14931+00:00
-- url     : https://prove2.me/theorems/141ba00b-0643-548b-892e-8264b8597449
-- title:
--   Recursion Inclusion Exceptional
-- statement:
--   Definitions and structural lemmas for Recursion Inclusion Exceptional, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/RecursionInclusionExceptional.lean

import Definitions.hex_77.hex_87.Def_Formalism_PieriBlockIdeals_StatementE
import Definitions.hex_42.hex_86.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_WeightBounds
import Definitions.hex_0f.hex_ad.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LargeParameterEstimates
import Definitions.hex_11.hex_cf.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkageAlt
import Definitions.hex_1d.hex_01.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_AuxStatement14
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_ca.hex_06.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ProdInitialMinorsMemDetSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct MvPolynomial
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
namespace Formalism.CohomologicalDescent.E
open Formalism.UG Formalism.RankGapBounds.FormsTensorLocalization Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.LD Formalism.CohomologicalDescent.UnitNormBounds Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds
def ThinAE : Prop :=
  ExIntervalLt → ExCut → ∀ P : Par, P.Hyp → P.Large → ∀ (ι : Type) (W : Wts ι), W.Ok P → ∀ J : ℕ → ℕ,
    (W.sizeData₂ P J).ThinA P
def ThickAE : Prop :=
  ExIntervalLt → ExCut → ∀ P : Par, P.Hyp → P.Large → ∀ (ι : Type) (W : Wts ι), W.Ok P → ∀ J : ℕ → ℕ,
    (W.sizeData₂ P J).ThickA P
def CloudAE : Prop :=
  ExIntervalLt → ExCut → ∀ P : Par, P.Hyp → P.Large → ∀ (ι : Type) (W : Wts ι), W.Ok P → ∀ J : ℕ → ℕ,
    (W.sizeData₂ P J).CloudA P
def BeyondHE : Prop :=
  ExIntervalLt → ExCut → ∀ P : Par, P.Hyp → P.Large → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (W : Wts ι),
    W.Ok P → ∀ l : ℕ, l.Prime → P.lJ < (l : ℝ) → P.h < (l : ℝ) →
    (∀ τ, W.ex P τ l = 0) ∧ W.JA P l = 0 ∧ W.JW P l = 0
def RecIncl7E : Prop :=
  ExIntervalLt → ExCut → LemmaDGraded → ∀ P : Par, P.Hyp → P.Large →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (W : Wts ι), W.Ok P →
    ∀ X : ℕ → HidaSetting ι P.Nr W.lam, (∀ l : ℕ, l.Prime → ¬ IsUnit ((l : ℕ) : (X l).O)) →
    (∀ l : ℕ, l.Prime → W.WRange P l → (X l).WInputs l (kc P) W.j W.T2 (W.iW P l)) →
    ∀ l : ℕ, l.Prime → (X l).Incl l (W.Jrec7 P l) ∧ (X l).Jmin l ≤ W.Jrec7 P l
def InputsRec7E : Prop :=
  ExIntervalLt → ExCut → ∀ P : Par, P.Hyp → P.Large →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (W : Wts ι), W.Ok P → Fintype.card ι = P.f →
    W.Sp.card ≤ 5 → (W.sizeData₂ P (W.Jrec7 P)).Inputs P
def RecSum7E : Prop :=
  ExIntervalLt → ExCut → PrimeCountingBound → ∀ P : Par, P.Hyp → P.Large →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (W : Wts ι), W.Ok P → Fintype.card ι = P.f →
    W.Sp.card ≤ 5 → ∀ Q : Finset ℕ, (∀ l ∈ Q, l.Prime) →
      ∑ l ∈ Q, (W.Jrec7 P l : ℝ) * Real.log (l : ℝ) ≤
        totalBound P W.T2.card (30 * (P.m : ℝ) * P.b * P.L ^ 2)
def CorollaryExceptionalStrict : Prop :=
  ExIntervalLt → ExCut → LemmaDGraded → PrimeCountingBound → ∀ P : Par, P.Hyp → P.Large →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (W : Wts ι), W.Ok P → Fintype.card ι = P.f →
    W.Sp.card ≤ 5 →
    ∀ X : ℕ → HidaSetting ι P.Nr W.lam, (∀ l : ℕ, l.Prime → ¬ IsUnit ((l : ℕ) : (X l).O)) →
    (∀ l : ℕ, l.Prime → W.WRange P l → (X l).WInputs l (kc P) W.j W.T2 (W.iW P l)) →
    (∀ l : ℕ, l.Prime → (X l).Incl l (W.Jrec7 P l) ∧ (X l).Incl l ((X l).Jmin l) ∧
      (X l).Jmin l ≤ W.Jrec7 P l) ∧
    ∀ Q : Finset ℕ, (∀ l ∈ Q, l.Prime) →
      ∑ l ∈ Q, (W.Jrec7 P l : ℝ) * Real.log (l : ℝ) ≤
          totalBound P W.T2.card (30 * (P.m : ℝ) * P.b * P.L ^ 2) ∧
      ∑ l ∈ Q, ((X l).Jmin l : ℝ) * Real.log (l : ℝ) ≤
          totalBound P W.T2.card (30 * (P.m : ℝ) * P.b * P.L ^ 2)
def Tail7E : Prop :=
  ExIntervalLt → ExCut → PrimeCountingBound → ∀ (P : Par) (X' A : ℝ), P.Hyp → P.Large → LargeParameterEstimates.Rows P X' A → LargeParameterEstimates.Big P.L P.x X' A →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (W : Wts ι), W.Ok P → Fintype.card ι = P.f →
    W.Sp.card ≤ 5 →
    ∀ X : ℕ → HidaSetting ι P.Nr W.lam, (∀ l : ℕ, l.Prime → ¬ IsUnit ((l : ℕ) : (X l).O)) →
    (∀ l : ℕ, l.Prime → W.WRange P l → (X l).WInputs l (kc P) W.j W.T2 (W.iW P l)) →
    (∀ l : ℕ, l.Prime → (X l).Incl l (W.Jrec7 P l) ∧ (X l).Incl l ((X l).Jmin l) ∧
      (X l).Jmin l ≤ W.Jrec7 P l) ∧
    ∀ Q : Finset ℕ, (∀ l ∈ Q, l.Prime) →
      ∑ l ∈ Q, (W.Jrec7 P l : ℝ) * Real.log (l : ℝ) ≤
          30 * (W.T2.card : ℝ) * (P.m : ℝ) * P.b * P.L ^ 2 + 2 * (P.m : ℝ) * P.b ∧
      ∑ l ∈ Q, ((X l).Jmin l : ℝ) * Real.log (l : ℝ) ≤
          30 * (W.T2.card : ℝ) * (P.m : ℝ) * P.b * P.L ^ 2 + 2 * (P.m : ℝ) * P.b
def Ev7E : Prop :=
  ExIntervalLt → ExCut → PrimeCountingBound → ∀ ε C : ℝ, 0 < ε → ∃ x0 : ℝ, ∀ P : Par, P.Hyp → x0 ≤ P.x → P.L = P.x ^ ε →
    LargeParameterEstimates.Rows P (Real.exp (P.x ^ (ε / 3))) (P.x ^ C) → P.b ^ ((4 : ℝ) / 5) ≤ P.w'' / P.S →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (W : Wts ι), W.Ok P → Fintype.card ι = P.f →
    W.Sp.card ≤ 5 →
    ∀ X : ℕ → HidaSetting ι P.Nr W.lam, (∀ l : ℕ, l.Prime → ¬ IsUnit ((l : ℕ) : (X l).O)) →
    (∀ l : ℕ, l.Prime → W.WRange P l → (X l).WInputs l (kc P) W.j W.T2 (W.iW P l)) →
    (∀ l : ℕ, l.Prime → (X l).Incl l (W.Jrec7 P l) ∧ (X l).Incl l ((X l).Jmin l) ∧
      (X l).Jmin l ≤ W.Jrec7 P l) ∧
    ∀ Q : Finset ℕ, (∀ l ∈ Q, l.Prime) →
      ∑ l ∈ Q, (W.Jrec7 P l : ℝ) * Real.log (l : ℝ) ≤
          30 * (W.T2.card : ℝ) * (P.m : ℝ) * P.b * P.x ^ (2 * ε) + 2 * (P.m : ℝ) * P.b ∧
      ∑ l ∈ Q, ((X l).Jmin l : ℝ) * Real.log (l : ℝ) ≤
          30 * (W.T2.card : ℝ) * (P.m : ℝ) * P.b * P.x ^ (2 * ε) + 2 * (P.m : ℝ) * P.b
example : ∃ B : Prop, Formalism.CohomologicalDescent.ShortWeightBounds.ThinAReal = (Formalism.CohomologicalDescent.LA.LemmaAZ → B) ∧ ThinAE = (ExIntervalLt → ExCut → B) :=
  ⟨_, rfl, rfl⟩
example : ∃ B : Prop, Formalism.CohomologicalDescent.ShortWeightBounds.ThickAReal = (Formalism.CohomologicalDescent.LA.LemmaAZ → B) ∧ ThickAE = (ExIntervalLt → ExCut → B) :=
  ⟨_, rfl, rfl⟩
example : ∃ B : Prop, Formalism.CohomologicalDescent.ShortWeightBounds.CloudAReal = (Formalism.CohomologicalDescent.LA.LemmaAZ → B) ∧ CloudAE = (ExIntervalLt → ExCut → B) :=
  ⟨_, rfl, rfl⟩
example : ∃ B : Prop, Formalism.CohomologicalDescent.ShortWeightBounds.BeyondH = (Formalism.CohomologicalDescent.LA.LemmaAZ → B) ∧ BeyondHE = (ExIntervalLt → ExCut → B) :=
  ⟨_, rfl, rfl⟩
example : ∃ B : Prop, Formalism.CohomologicalDescent.ShortWeightBounds.RecIncl7 = (Formalism.CohomologicalDescent.LA.LemmaAZ → B) ∧ RecIncl7E = (ExIntervalLt → ExCut → B) :=
  ⟨_, rfl, rfl⟩
example : ∃ B : Prop, Formalism.CohomologicalDescent.ShortWeightBounds.InputsRec7 = (Formalism.CohomologicalDescent.LA.LemmaAZ → B) ∧ InputsRec7E = (ExIntervalLt → ExCut → B) :=
  ⟨_, rfl, rfl⟩
example : ∃ B : Prop, Formalism.CohomologicalDescent.ShortWeightBounds.RecSum7 = (Formalism.CohomologicalDescent.LA.LemmaAZ → B) ∧ RecSum7E = (ExIntervalLt → ExCut → B) :=
  ⟨_, rfl, rfl⟩
example : ∃ B : Prop, Formalism.CohomologicalDescent.ShortWeightBounds.CorollaryOfRecord7 = (Formalism.CohomologicalDescent.LA.LemmaAZ → B) ∧ CorollaryExceptionalStrict = (ExIntervalLt → ExCut → B) :=
  ⟨_, rfl, rfl⟩
example : ∃ B : Prop, Formalism.CohomologicalDescent.LargeParameterEstimates.CorollaryOfRecord7Tail = (Formalism.CohomologicalDescent.LA.LemmaAZ → B) ∧ Tail7E = (ExIntervalLt → ExCut → B) :=
  ⟨_, rfl, rfl⟩
example : ∃ B : Prop, Formalism.CohomologicalDescent.LargeParameterEstimates.CorollaryOfRecord7Ev = (Formalism.CohomologicalDescent.LA.LemmaAZ → B) ∧ Ev7E = (ExIntervalLt → ExCut → B) :=
  ⟨_, rfl, rfl⟩
example : ∃ B : Prop, Formalism.CohomologicalDescent.Top.CorollaryOfRecord7 = (Formalism.CohomologicalDescent.LA.LemmaAZ → B) ∧
    CorollaryOfRecord7E = (ExInterval → ExCut → B) := ⟨_, rfl, rfl⟩
example : ∃ B : Prop, Formalism.CohomologicalDescent.JD.JointRecord = (Formalism.CohomologicalDescent.LA.LemmaAZ → B) ∧
    JointRecordE = (ExInterval → ExCut → B) := ⟨_, rfl, rfl⟩
example : ∃ B : Prop, Formalism.CohomologicalDescent.Top.CorollaryOfRecord7 = (Formalism.CohomologicalDescent.LA.LemmaAZ → B) ∧
    CorollaryOfRecord7ELt = (ExIntervalLt → ExCut → B) ∧ CorollaryOfRecord7C = (ExCut → B) := ⟨_, rfl, rfl, rfl⟩
example : ∃ B : Prop, Formalism.CohomologicalDescent.JD.JointRecord = (Formalism.CohomologicalDescent.LA.LemmaAZ → B) ∧
    JointRecordELt = (ExIntervalLt → ExCut → B) ∧ JointRecordC = (ExCut → B) := ⟨_, rfl, rfl, rfl⟩
end Formalism.CohomologicalDescent.E


