-- Prove2me | solution 1 for Mata2024.Bridges.rawUpperMarkKernelPathwise
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:14:04.621289+00:00
-- url     : https://prove2.me/submissions/22aef97b-b321-46c8-863b-5a86b4f08489

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_c7.hex_ae.Thm_Mata2024_Bridges_upperReflectionAtJumpRestart
import Theorems.hex_c2.hex_b8.Thm_Mata2024_Bridges_upperKillClocksBeforeJump
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024 Classical
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (Y X : ℝ≥0→ℝ) (hY : IsCadlag Y) (hX : IsCadlag X)
    (s : ℝ≥0) (hs : 0 < s) (hCont : ContinuousWithinAt Y (Iio s) s)
    (hBefore : ∀ t < s,X t=Y t) (b x z q : ℝ) (hAt : X s=Y s+z)
    (f H : ℝ→ℝ) :
    let U (v : ℝ) (p : ℝ≥0→ℝ) (t : ℝ≥0) (_ : Unit) :=
      b-(max (b-v) (LevyExtrema.SBA.runSup p t)-p t)
    let T := strictBelow (U x X) 0 ()
    let D := strictBelow (U x Y) 0 ()
    let I (K : ℝ≥0→Unit→ℝ) (T : WithTop ℝ≥0) :=
      ∫ t in Ici (0:ℝ), if (t.toNNReal:WithTop ℝ≥0) < T then Real.exp (-q*t)*f (K t.toNNReal ()) else 0
    I (U x X) (min T s)+(if (s:WithTop ℝ≥0) ≤ T then disc q s else 0)*H (U x X s ()) =
    I (U x Y) (min D s)+(if (s:WithTop ℝ≥0) ≤ D then disc q s else 0)*H (min b (U x Y s ()+z)) := by
  dsimp only
  let U (v : ℝ) (p : ℝ≥0→ℝ) (t : ℝ≥0) (_ : Unit) :=
    b-(max (b-v) (LevyExtrema.SBA.runSup p t)-p t)
  let T := strictBelow (U x X) 0 ()
  let D := strictBelow (U x Y) 0 ()
  let I (K : ℝ≥0→Unit→ℝ) (T : WithTop ℝ≥0) :=
    ∫ t in Ici (0:ℝ), if (t.toNNReal:WithTop ℝ≥0) < T then Real.exp (-q*t)*f (K t.toNNReal ()) else 0
  obtain ⟨hEq,hXat,_⟩ := Mata2024.Bridges.upperReflectionAtJumpRestart Y X hY hX s hs hCont hBefore b x z hAt
  have K := Mata2024.Bridges.upperKillClocksBeforeJump
    (fun t => U x X t ()) (fun t => U x Y t ()) s hEq
  change min T (s:WithTop ℝ≥0)=min D (s:WithTop ℝ≥0) ∧
      ((s:WithTop ℝ≥0) ≤ T ↔ (s:WithTop ℝ≥0) ≤ D) at K
  change I (U x X) (min T s)+_ = I (U x Y) (min D s)+_
  have hRew : H (U x X s ())=H (min b (U x Y s ()+z)) := congrArg H hXat
  have Hc : (if (s:WithTop ℝ≥0) ≤ T then disc q s else 0) =
      (if (s:WithTop ℝ≥0) ≤ D then disc q s else 0) := by
    by_cases h : (s:WithTop ℝ≥0) ≤ T
    · rw [if_pos h,if_pos (K.2.mp h)]
    · rw [if_neg h,if_neg (fun H => h (K.2.mpr H))]
  rw [K.1,hRew,Hc]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ici
  intro t _
  dsimp only
  split_ifs with h
  · have E : U x X t.toNNReal () = U x Y t.toNNReal () :=
      hEq t.toNNReal (WithTop.coe_lt_coe.mp (h.trans_le (min_le_right _ _)))
    rw [E]
  · rfl
