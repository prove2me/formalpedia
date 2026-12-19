-- Prove2me | solution 1 for CVQKD.Parallel.Probability.hasSum_fin_product
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:37.746497+00:00
-- url     : https://prove2.me/submissions/bae5bd82-4710-451b-ae1a-a388bd7db963

import Definitions.hex_bb.hex_89.Def_CVQKD_Components_ClassicalDefinitions
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_21.hex_80.Def_CVQKD_Components_ParameterBounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Probability.Moments.Basic

noncomputable section

set_option maxHeartbeats 800000
open scoped BigOperators
open CVQKD
open CVQKD.Components

theorem solution (m : ℕ) (α : Fin m → Type*)
    (f : (i : Fin m) → α i → ℝ) (s : Fin m → ℝ)
    (hf : ∀ i, HasSum (f i) (s i)) (hn : ∀ i x, 0 ≤ f i x) :
    HasSum (fun x : (i : Fin m) → α i => ∏ i, f i (x i)) (∏ i, s i) := by
  induction m with
  | zero =>
      classical
      let : (i : Fin 0) → Fintype (α i) := fun i => Fin.elim0 i
      simp
  | succ m ih =>
      have ht := ih (fun i => α i.succ) (fun i => f i.succ) (fun i => s i.succ)
        (fun i => hf i.succ) (fun i => hn i.succ)
      have hp := (hf 0).mul ht ((hf 0).summable.mul_of_nonneg ht.summable (hn 0)
        (fun x => Finset.prod_nonneg (fun i _hi => hn i.succ (x i))))
      rw [← (Fin.consEquiv α).hasSum_iff]
      simpa only [Function.comp_def, Fin.consEquiv_apply, Fin.prod_univ_succ,
        Fin.cons_zero, Fin.cons_succ] using hp
