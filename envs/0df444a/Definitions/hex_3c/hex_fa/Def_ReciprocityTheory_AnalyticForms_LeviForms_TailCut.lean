-- Prove2me | Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
-- name    : ReciprocityTheory_AnalyticForms_LeviForms_TailCut
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T09:09:34.72727+00:00
-- url     : https://prove2.me/theorems/3cfa9dff-0f06-4be9-ab5a-0fe7d3d7dd4f
-- title:
--   Tail Cut
-- statement:
--   Definitions and structural lemmas for Tail Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/TailCut.lean

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_33.hex_3d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasure
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_8b.hex_a1.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCutA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas
noncomputable section
open Filter Topology LeviFormBoundaryTopology
open scoped ContDiff
def RWGeStatement : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (L : LocPot X) (s : X → X → ℂ),
    (∀ y, logNormSec L s y ≤ 0) → ∀ y, Real.exp 1 ≤ rW L s y
def BdryNullStatement : Prop :=
  ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] (A : FinHolAtlas e X) (L : LocPot X) (s : X → X → ℂ) {n : ℕ} (m : Fin n → ℕ)
    (W : Fin n → Set X), IsPotential A L → IsSection A L s → IsSNC A L s m W →
    ∀ Φ : Fin e → LocPot X, (∀ i, IsPotential A (Φ i)) → maMeasure A Φ (bdry s) = 0
def RWOpenStatement : Prop :=
  ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (L : LocPot X)
    (s : X → X → ℂ), IsPotential A L → IsSection A L s →
      ContinuousOn (rW L s) (bdry s)ᶜ ∧ ∀ R : ℝ, IsOpen {y | y ∉ bdry s ∧ rW L s y < R}
def CutoffStatement : Prop :=
  ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (Θ : LocPot X) (u : X → ℝ)
    (M : ℝ), IsPotential A Θ → IsPsh A Θ → A.Smooth u → IsPsh A (Θ + LocPot.ofFun u) →
    (∀ y, u y ≤ 0) → 0 ≤ M →
      let uR := fun y => ReciprocityTheory.AnForm.A.regMax 1 ![u y, -M] - 1 / 2
      A.Smooth uR ∧ IsPsh A (Θ + LocPot.ofFun uR) ∧ (∀ y, -M - 1 ≤ uR y ∧ uR y ≤ 0) ∧
        ∀ y, -M + 1 ≤ u y → uR y = u y - 1 / 2
def MaMeasureCongrOpenStatement : Prop :=
  ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : FinHolAtlas e X) (Θ : Fin e → LocPot X) (u v : Fin e → X → ℝ) (V : Set X), IsOpen V →
    (∀ i, ∃ c : ℝ, ∀ y ∈ V, v i y = u i y + c) →
      (maMeasure A (fun i => Θ i + LocPot.ofFun (u i))).restrict V =
        (maMeasure A (fun i => Θ i + LocPot.ofFun (v i))).restrict V
end
end ReciprocityTheory.AnForm.P


