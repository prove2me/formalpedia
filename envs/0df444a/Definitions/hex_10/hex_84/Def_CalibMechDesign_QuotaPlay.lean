-- Prove2me | Definitions.hex_10.hex_84.Def_CalibMechDesign_QuotaPlay
-- name    : CalibMechDesign_QuotaPlay
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-17T22:15:27.754978+00:00
-- url     : https://prove2.me/theorems/108428b1-d716-5768-afb6-8f9c706f297f
-- title:
--   The fractional quota mechanism with permanent exit
-- statement:
--   Given causal effective-report lotteries $D_n$ and an allocation rule $r$, the mechanism chooses the allocation lottery
--   $$\sum_j D_n(j\mid h,m) r(\cdot\mid j)$$
--   upon report $m$ while participation continues. After the first refusal, it gives the outside allocation in every subsequent period. The effective-report weight then vanishes for every type. The accompanying finite-horizon mean averages a statistic of the prefix and current record under the induced play law.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix C.2.2, Proposition C.1, pp. 56–59, allocation from effective reports and exit rule. Fractional quota implementation.

import Definitions.hex_13.hex_a5.Def_CalibMechDesign_Dynamic

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
namespace CalibMechDesign
namespace QuotaPlay

/-- Every preceding report in the public history was a participation. -/
def Live {Θ A : Type*} {n : ℕ} (h : Fin n → (Θ ⊕ Unit) × A) : Prop :=
  ∀ i, (h i).1 ≠ Sum.inr ()

/-- Mass put on effective report j after a raw action. Its total is zero after exit. -/
noncomputable def weight {Θ A : Type*} (defaultType : Θ) (D : (n : ℕ) → (Fin (n+1) → Θ) → Θ → ℝ)
    (n : ℕ) (h : Fin n → (Θ ⊕ Unit) × A) (m : Θ ⊕ Unit) (j : Θ) : ℝ := by
  classical
  exact if Live h then m.elim (fun t => D n (Fin.snoc (α := fun _ : Fin (n+1) => Θ)
    (fun l => (h l).1.elim id (fun _ => defaultType)) t) j) (fun _ => 0) else 0

/-- The public allocation lottery for a participating report. -/
noncomputable def rule {Θ A : Type*} [Fintype Θ] [DecidableEq A] (defaultType : Θ) (a0 : A)
    (D : (n : ℕ) → (Fin (n+1) → Θ) → Θ → ℝ) (r : Θ → A → ℝ)
    (n : ℕ) (h : Fin n → (Θ ⊕ Unit) × A) (m : Θ) (a : A) : ℝ := by
  classical
  exact if Live h then ∑ j, weight defaultType D n h (Sum.inl m) j * r j a else if a = a0 then 1 else 0

/-- Apply the quota lottery to the allocation rule while the agent participates. -/
noncomputable def mechanism {Θ A : Type*} [Fintype Θ] [Fintype A] [DecidableEq A]
    [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (defaultType : Θ) (a0 : A) (D : (n : ℕ) → (Fin (n+1) → Θ) → Θ → ℝ) (r : Θ → A → ℝ) :
    DynMech Unit Θ A where
  κ n := by
    have : DiscreteMeasurableSpace (Θ ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
    exact Kernel.ofFunOfCountable (fun x => ∑ a, ENNReal.ofReal (rule defaultType a0 D r n x.2.1 x.2.2 a) • Measure.dirac a)

/-- Mean of a history-dependent period statistic through a finite horizon. -/
noncomputable def mean {Θ A : Type*} [Fintype Θ] [MeasurableSpace Θ] [MeasurableSpace A]
    (f : Θ → ℝ) (a0 : A) (φ : DynMech Unit Θ A) (st : AgentStrategy Θ Θ A)
    (G : (n : ℕ) → (Fin n → Rec Θ Θ A) → Rec Θ Θ A → ℝ) (T : ℕ) : ℝ :=
  (1/(T:ℝ)) * ∫ x, ∑ i : Fin T, G i.val (fun l => x.2 (l.castLE i.isLt.le)) (x.2 i)
      ∂playLaw (Measure.dirac ()) f a0 φ st T
end QuotaPlay
end CalibMechDesign


