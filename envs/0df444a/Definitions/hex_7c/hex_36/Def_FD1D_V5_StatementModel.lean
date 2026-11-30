-- Prove2me | Definitions.hex_7c.hex_36.Def_FD1D_V5_StatementModel
-- name    : FD1D_V5_StatementModel
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T12:39:38.771828+00:00
-- url     : https://prove2.me/theorems/7c36db00-57fd-4ea6-8a62-d8333da9124b
-- title:
--   Statement Model
-- statement:
--   Definitions and structural lemmas for Statement Model, from Yash Kanoria (ykanoria/FD1d-Lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Tight upper bound for fully dynamic matching on the line development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/StatementModel.lean

import Mathlib
set_option autoImplicit true
namespace FD1D.V5.Palomar
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory Topology unitInterval
abbrev Inventory (m : ℕ) := Fin m → unitInterval
abbrev Noise := unitInterval × unitInterval
def noiseLaw : Measure Noise :=
  (volume : Measure unitInterval).prod volume
instance noiseLaw_isProbabilityMeasure :
    IsProbabilityMeasure noiseLaw := by
  unfold noiseLaw
  infer_instance
structure OnlinePolicy (m : ℕ) where
  select : Inventory m → unitInterval → Fin m
  selectMeasurable :
    Measurable (fun p : Inventory m × unitInterval => select p.1 p.2)
  stepMeasurable :
    Measurable (fun p : Inventory m × Noise =>
      Function.update p.1 (select p.1 p.2.1) p.2.2)
def step (P : OnlinePolicy m) (s : Inventory m) (z : Noise) :
    Inventory m :=
  Function.update s (P.select s z.1) z.2
abbrev ProcessState (m : ℕ) := Inventory m × Noise
def processAdvance (P : OnlinePolicy m)
    (p : ProcessState m × Noise) : ProcessState m :=
  (step P p.1.1 p.1.2, p.2)
theorem processAdvance_measurable (P : OnlinePolicy m) :
    Measurable (processAdvance P) := by
  exact (P.stepMeasurable.comp measurable_fst).prodMk measurable_snd
def processKernel (P : OnlinePolicy m) :
    Kernel (ProcessState m) (ProcessState m) :=
  (Kernel.id ×ₖ Kernel.const (ProcessState m) noiseLaw).map
    (processAdvance P)
instance processKernel_isMarkovKernel (P : OnlinePolicy m) :
    IsMarkovKernel (processKernel P) := by
  unfold processKernel
  exact Kernel.IsMarkovKernel.map _ (processAdvance_measurable P)
def initialProcessLaw (μ₀ : Measure (Inventory m)) :
    Measure (ProcessState m) :=
  μ₀.prod noiseLaw
instance initialProcessLaw_isProbabilityMeasure
    (μ₀ : Measure (Inventory m)) [IsProbabilityMeasure μ₀] :
    IsProbabilityMeasure (initialProcessLaw μ₀) := by
  unfold initialProcessLaw
  infer_instance
def historyKernel (P : OnlinePolicy m) (n : ℕ) :
    Kernel ((i : Finset.Iic n) → ProcessState m) (ProcessState m) :=
  (processKernel P).comap
    (fun h => h ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (by fun_prop)
instance historyKernel_isMarkovKernel (P : OnlinePolicy m) (n : ℕ) :
    IsMarkovKernel (historyKernel P n) := by
  unfold historyKernel
  infer_instance
def trajectoryFrom (P : OnlinePolicy m)
    (μ₀ : Measure (Inventory m)) [IsProbabilityMeasure μ₀] :
    Measure (ℕ → ProcessState m) :=
  Kernel.trajMeasure (X := fun _ => ProcessState m)
    (initialProcessLaw μ₀) (historyKernel P)
def trajectoryFromState (P : OnlinePolicy m) (s₀ : Inventory m) :
    Measure (ℕ → ProcessState m) :=
  trajectoryFrom P (Measure.dirac s₀)
def uniformInventoryLaw (m : ℕ) : Measure (Inventory m) :=
  Measure.pi fun _ : Fin m => (volume : Measure unitInterval)
instance uniformInventoryLaw_isProbabilityMeasure :
    IsProbabilityMeasure (uniformInventoryLaw m) := by
  unfold uniformInventoryLaw
  infer_instance
def uniformTrajectory (P : OnlinePolicy m) :
    Measure (ℕ → ProcessState m) :=
  trajectoryFrom P (uniformInventoryLaw m)
def processCost (P : OnlinePolicy m) (z : ProcessState m) : ℝ :=
  |(z.1 (P.select z.1 z.2.1) : ℝ) - (z.2.1 : ℝ)|
def trajectoryRMSCostFromState
    (P : OnlinePolicy m) (s₀ : Inventory m) (t : ℕ) : ℝ :=
  Real.sqrt
    (∫ path : ℕ → ProcessState m,
      processCost P (path t) ^ 2 ∂trajectoryFromState P s₀)
def initializationCost (initial demand : Inventory m) : ℝ :=
  ∑ j, |(demand j : ℝ) - (initial j : ℝ)|
def initializedAverageCost
    (P : OnlinePolicy m) (initial demand : Inventory m) (N : ℕ)
    (path : ℕ → ProcessState m) : ℝ :=
  (initializationCost initial demand +
      ∑ t ∈ Finset.range (N - m), processCost P (path t)) / (N : ℝ)
def regularization (m : ℕ) : ℕ :=
  2000 * Nat.clog 2 (m + 1)
def treeDepth (m : ℕ) : ℕ :=
  Nat.log 2 (max 1 (m / regularization m))
def leafCount (m : ℕ) : ℕ :=
  2 ^ treeDepth m
def operationCount (m : ℕ) : ℕ :=
  20 * (treeDepth m + 1)
def memoryCount (m : ℕ) : ℕ :=
  m + 4 * leafCount m
def universalConstant : ℝ :=
  72000 / Real.log 2
structure PolicyGuarantees (m : ℕ) (P : OnlinePolicy m) : Prop where
  arbitraryInitialRMS :
    ∀ s₀ : Inventory m,
      Filter.limsup (trajectoryRMSCostFromState P s₀) atTop ≤
        universalConstant * Real.log ((m + 1 : ℕ) : ℝ) / (m : ℝ)
  initializedFiniteHorizon :
    ∀ N : ℕ, 2 * m ^ 2 ≤ N →
      ∀ initial demand : Inventory m,
        (∫ path : ℕ → ProcessState m,
          initializedAverageCost P initial demand N path
            ∂uniformTrajectory P) ≤
          universalConstant * Real.log ((m + 1 : ℕ) : ℝ) / (m : ℝ)
structure ResourceGuarantees : Prop where
  operationsExplicit :
    ∀ {m : ℕ}, 2 ≤ m →
      (operationCount m : ℝ) ≤
        (100 / Real.log 2) * Real.log (m : ℝ)
  memoryExplicit :
    ∀ {m : ℕ}, 1 ≤ m → memoryCount m ≤ 5 * m
  operationsAsymptotic :
    (fun m : ℕ => (operationCount m : ℝ)) =O[atTop]
      (fun m : ℕ => Real.log (m : ℝ))
  memoryAsymptotic :
    (fun m : ℕ => (memoryCount m : ℝ)) =O[atTop]
      (fun m : ℕ => (m : ℝ))
structure OptimalDynamicMatchingUpperBound : Prop where
  policy :
    ∀ (m : ℕ), 2 ≤ m →
      ∃ P : OnlinePolicy m, PolicyGuarantees m P
end
end FD1D.V5.Palomar


