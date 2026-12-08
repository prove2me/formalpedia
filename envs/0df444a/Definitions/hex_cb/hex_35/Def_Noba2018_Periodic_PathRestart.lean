-- Prove2me | Definitions.hex_cb.hex_35.Def_Noba2018_Periodic_PathRestart
-- name    : Noba2018_Periodic_PathRestart
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-08T18:38:43.715454+00:00
-- url     : https://prove2.me/theorems/cb35b5a3-c076-5eef-a132-cf4951370be3
-- title:
--   Actual periodic barrier reflection on a canonical path
-- statement:
--   For a given path and increasing observation times, define the reflected cash record, each periodic dividend, the controlled reserve, and the discounted payment retained up to strict ruin.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for Lemma 3.1.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic
open MeasureTheory Set
open scoped NNReal ENNReal _root_.Classical
set_option autoImplicit false
noncomputable section

namespace Noba2018.Periodic.PathRestart

def pathBarrierRecord (X : ℝ≥0 → ℝ) (T : ℕ → ℝ≥0) (x b : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => max (pathBarrierRecord X T x b n) (x+X (T n)-b)

def pathBarrierPayment (X : ℝ≥0 → ℝ) (T : ℕ → ℝ≥0) (x b : ℝ) (n : ℕ) : ℝ :=
  pathBarrierRecord X T x b (n+1)-pathBarrierRecord X T x b n

def pathBarrierSurplus (X : ℝ≥0 → ℝ) (T : ℕ → ℝ≥0) (x b : ℝ) (t : ℝ≥0) : ℝ :=
  x+X t - ∑' n, if T n ≤ t then pathBarrierPayment X T x b n else 0

def pathBarrierEarned (X : ℝ≥0 → ℝ) (T : ℕ → ℝ≥0) (q x b : ℝ) (n : ℕ) : ℝ≥0∞ :=
  if ∀ s < T n, 0 ≤ pathBarrierSurplus X T x b s then
    ENNReal.ofReal (Real.exp (-q*(T n : ℝ))*pathBarrierPayment X T x b n)
  else 0

end Noba2018.Periodic.PathRestart


