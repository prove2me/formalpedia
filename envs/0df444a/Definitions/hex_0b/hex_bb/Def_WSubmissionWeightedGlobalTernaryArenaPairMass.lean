-- Prove2me | Definitions.hex_0b.hex_bb.Def_WSubmissionWeightedGlobalTernaryArenaPairMass
-- name    : WSubmissionWeightedGlobalTernaryArenaPairMass
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:45:19.050725+00:00
-- url     : https://prove2.me/theorems/0bbbeb40-0921-501d-98e0-d640f3f1c135
-- title:
--   W module Submission.Weighted.Global.TernaryArenaPairMass
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_04.hex_fa.Def_WSubmissionWeightedGlobalTernaryArenaSourceSetup
import Definitions.hex_78.hex_62.Def_WSubmissionWeightedGlobalTernaryNativeMomentBounds
import Definitions.hex_f4.hex_a6.Def_WSubmissionWeightedGlobalTernarySignedPadding
import Definitions.hex_c8.hex_e1.Def_WSubmissionThreeSumArithmeticStageBounds
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

/-! A pointwise polynomial magnitude envelope for the actual canonical
source pair records. This does not rely on asymptotic entropy estimates. -/
noncomputable section
namespace ThreeSum.WeightedGlobalArenaPairMass
open WeightedGlobalArenaSourceSetup TernaryCanonicalDictionaries WeightedGlobalNativeMomentBounds
open WeightedGlobalNativeCompleteFrontend
open WeightedGlobalCoverGoodMaps WeightedGlobalLocalParameters StageBounds
variable {p m F r : ℕ} [Fact p.Prime]

def tableWidth (maps : Fin F→Weight m p) (cap : ℕ) : ℕ :=
  max (localRecords maps cap false).length (localRecords maps cap true).length
def base (maps : Fin F→Weight m p) (cap : ℕ) : ℕ :=
  (tableWidth maps cap+1)^2*2^(fixedLength m)
def envelope (maps : Fin F→Weight m p) (cap M n : ℕ) : ℕ :=
  M^(base maps cap)*(n+1)^(2*base maps cap+2)

theorem fixed_pow_clog (M A n : ℕ) (hM : 1<M) :
    A^(Nat.clog M (n^2))≤M^A*(n+1)^(2*A) := by
  have hA : A≤M^A := (Nat.lt_pow_self hM).le
  have hc := Nat.clog_mono_right M (Nat.pow_le_pow_left (Nat.le_succ n) 2)
  have hp := (Nat.pow_le_pow_right hM.le hc).trans
    (WeightedGlobalSignedPadding.clog_power_bound hM (by positivity : 0<(n+1)^2))
  calc
    _≤(M^A)^(Nat.clog M (n^2)) := Nat.pow_le_pow_left hA _
    _=(M^(Nat.clog M (n^2)))^A := by rw [← pow_mul,← pow_mul,Nat.mul_comm A]
    _≤(M*(n+1)^2)^A := Nat.pow_le_pow_left hp A
    _=_ := by rw [mul_pow,← pow_mul]

theorem pairMass_le (maps : Fin F→Weight m p) (τ cap : ℕ)
    (Q : WeightedGlobalGoodOutputCatalog.Output m) (I : Input) (M n : ℕ)
    (hM : 1<M) (hr : r≤Nat.clog M (n^2)) (hl : I.nB≤n) (hc : I.nC≤n) :
    pairBound (setup (r := r) maps τ cap Q I)*2^(N m r)≤envelope maps cap M n := by
  let R := tableWidth maps cap+1
  let A := base maps cap
  have hlp : (localRecords maps cap false).length^r≤R^r :=
    Nat.pow_le_pow_left ((le_max_left _ _).trans (Nat.le_succ _)) _
  have hrp : (localRecords maps cap true).length^r≤R^r :=
    Nat.pow_le_pow_left ((le_max_right _ _).trans (Nat.le_succ _)) _
  have hsize : pairBound (setup (r := r) maps τ cap Q I)≤(n*R^r)*(n*R^r) := by
    dsimp [pairBound,setup,source,LightTernarySourceHost.size]
    exact Nat.mul_le_mul (Nat.mul_le_mul hl (by simpa using hlp))
      (Nat.mul_le_mul hc (by simpa using hrp))
  have hrep : (n*R^r)*(n*R^r)*2^(N m r)=n^2*A^r := by
    dsimp [A,base,N,R]
    simp only [mul_pow,← Nat.pow_mul]
    rw [show 2*r=r+r by omega,pow_add,Nat.mul_comm (fixedLength m) r]
    ring
  have hA : A^r≤M^A*(n+1)^(2*A) :=
    (Nat.pow_le_pow_right (show 1≤A by
      dsimp [A,base]
      exact Nat.succ_le_of_lt (by positivity)) hr).trans (fixed_pow_clog M A n hM)
  calc
    _≤(n*R^r)*(n*R^r)*2^(N m r) := Nat.mul_le_mul_right _ hsize
    _=n^2*A^r := hrep
    _≤(n+1)^2*(M^A*(n+1)^(2*A)) :=
      Nat.mul_le_mul (by nlinarith) hA
    _=envelope maps cap M n := by
      dsimp [envelope,A]
      rw [pow_add]
      ring

theorem envelope_powerBound (maps : Fin F→Weight m p) (cap M : ℕ) :
    PowerBound (envelope maps cap M) (2*base maps cap+2) := by
  change PowerBound (fun n => M^(base maps cap)*(n+1)^(2*base maps cap+2)) _
  have hplus : PowerBound (fun n => n+1) 1 :=
    ArithmeticStageBounds.identity_powerBound.add_same
      ((PowerBound.const 1).mono_exponent (by norm_num))
  simpa using (PowerBound.const (M^base maps cap)).mul
    (hplus.pow (2*base maps cap+2))

end ThreeSum.WeightedGlobalArenaPairMass
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


