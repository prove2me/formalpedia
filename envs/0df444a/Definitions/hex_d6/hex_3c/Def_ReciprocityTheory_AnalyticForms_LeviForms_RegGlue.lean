-- Prove2me | Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
-- name    : ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:19:18.807165+00:00
-- url     : https://prove2.me/theorems/d63c2d3a-29e2-53da-aa1e-8696313e60b6
-- title:
--   Reg Glue
-- statement:
--   Definitions and structural lemmas for Reg Glue, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/RegGlue.lean

import Definitions.hex_45.hex_14.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChart
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_d1.hex_6e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AtlasIndep
import Definitions.hex_1d.hex_92.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShift
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.AnForm.P
open MeasureTheory Metric ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
noncomputable section
def chartBall {e : ℕ} {X : Type} [TopologicalSpace X] (B : FinHolAtlas e X) (j : Fin B.n) (ρ : ℝ) :
    Set X :=
  (B.chart j).source ∩ B.chart j ⁻¹' ball 0 ρ
def RegMaxDominatedStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] [DecidableEq ι] (η : ℝ) (t : ι → ℝ) (k₀ : ι)
    (I : Finset ι), 0 < η → k₀ ∈ I → (∀ j ∉ I, t j + η ≤ t k₀) →
      ReciprocityTheory.AnForm.A.regMax η t =
        ReciprocityTheory.AnForm.A.regMax η (fun j => if j ∈ I then t j else t k₀ - η)
def GlueCutoffStatement : Prop :=
  ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] (A B : FinHolAtlas e X), A.Compatible B →
    (∀ j, closedBall (0 : Fin e → ℂ) 2 ⊆ (B.chart j).target) →
    ∃ η : Fin B.n → X → ℝ, ∀ j, A.Smooth (η j) ∧ (∀ y, -1 ≤ η j y ∧ η j y ≤ 0) ∧
      (∀ y ∈ chartBall B j 1, η j y = 0) ∧ ∀ y ∉ chartBall B j (9 / 8), η j y = -1
def cutψ (s : ℝ) : ℝ := Real.smoothTransition (64 * (s - 1) / 17)
def cutP {e : ℕ} (z : Fin e → ℂ) : ℝ := ∏ i, (1 - cutψ (‖z i‖ ^ 2))
open Classical in

def glueCut {e : ℕ} {X : Type} [TopologicalSpace X] (B : FinHolAtlas e X) (j : Fin B.n) (y : X) :
    ℝ :=
  if y ∈ (B.chart j).source then cutP (B.chart j y) - 1 else -1
section Glue
variable {e : ℕ} {X : Type} [TopologicalSpace X]
open Classical in

def glueArg (B : FinHolAtlas e X) (f η : Fin B.n → X → ℝ) (δ Mb : ℝ) (j : Fin B.n) (y : X) : ℝ :=
  if y ∈ chartBall B j (5 / 4) then f j y + 4 * δ * η j y else -Mb - 10
end Glue
def RegGlueStatement : Prop :=
  ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A B : FinHolAtlas e X) (Θ th : LocPot X), A.Compatible B →
    (∀ x, ∃ j, x ∈ chartBall B j 1) → (∀ j, closedBall (0 : Fin e → ℂ) 2 ⊆ (B.chart j).target) →
    IsPotential A Θ → IsPosPot A Θ → IsPotential A th →
    ∃ K : ℝ, 0 < K ∧ ∀ (δ Mb : ℝ) (f : Fin B.n → X → ℝ), 0 < δ → δ ≤ 1 →
      (∀ j, A.SmoothOn (chartBall B j (5 / 4)) (f j)) →
      (∀ j, ∀ y ∈ chartBall B j (5 / 4), |f j y| ≤ Mb) →
      (∀ j, IsPshOn A (chartBall B j (5 / 4)) (th + LocPot.ofFun (f j))) →
      (∀ j k, ∀ y ∈ chartBall B j (5 / 4) ∩ chartBall B k (5 / 4), |f j y - f k y| ≤ δ) →
      ∃ F : X → ℝ, A.Smooth F ∧ IsPsh A (th + LocPot.ofFun F + Θ.rsmul (K * δ)) ∧
        ∀ j, ∀ y ∈ chartBall B j (5 / 4), |F y - f j y| ≤ K * δ
end
end ReciprocityTheory.AnForm.P


