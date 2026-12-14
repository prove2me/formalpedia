-- Prove2me | Definitions.hex_56.hex_ea.Def_WSubmissionWeightedGlobalLightTernaryDimensionsBudget
-- name    : WSubmissionWeightedGlobalLightTernaryDimensionsBudget
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:46:05.951671+00:00
-- url     : https://prove2.me/theorems/56eaa48a-4c7f-539e-8bac-7bab126b8f65
-- title:
--   W module Submission.Weighted.Global.LightTernaryDimensionsBudget
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_20.hex_bb.Def_WSubmissionWeightedGlobalLightTernaryDimensions
import Definitions.hex_7c.hex_f4.Def_WSubmissionWeightedGlobalTernaryExtensionBudget
import Definitions.hex_9a.hex_25.Def_WSubmissionThreeSumApspLangTasks
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

/-! Pointwise polynomial word needs for the executed dimension initializer. -/
namespace ThreeSum.LightWeightedGlobalDimensions
open Light WeightedGlobalSignedPadding TernaryExtensionEncoding
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

def coefficientBase (M b p K : ℕ) := M+b+p+8*p^(4*K+1)+10
def coefficient (M b p K : ℕ) := 5000*(coefficientBase M b p K)^2

theorem r_le {M : ℕ} (hM : 1<M) (n : ℕ) : r M n≤n^2 :=
  Nat.clog_le_of_le_pow (Nat.lt_pow_self hM).le

theorem J_le {M b : ℕ} (hM : 1<M) (hb : 1<b) (n U : ℕ) : J M b n U≤n^2+4*U+3 := by
  have hr := r_le hM n
  have hc : Nat.clog b (4*U+1)≤4*U+1 := Nat.clog_le_of_le_pow (Nat.lt_pow_self hb).le
  unfold J paddedLength digitLength
  omega

theorem word_linear_bound {M b p K : ℕ} [Fact p.Prime]
    (hM : 1<M) (hb : 1<b) (n U : ℕ) :
    word M b p K n U≤1000*(coefficientBase M b p K)^2*(n^2+4*U+3) := by
  let C := coefficientBase M b p K
  let D := n^2+4*U+3
  have hC : 1≤C := by dsimp [C,coefficientBase]; omega
  have hD : 1≤D := by dsimp [D]; omega
  have hMle : M≤C := by dsimp [C,coefficientBase]; omega
  have hble : b≤C := by dsimp [C,coefficientBase]; omega
  have hple : p≤C := by dsimp [C,coefficientBase]; omega
  have hnle : n^2≤D := by dsimp [D]; omega
  have hUle : 4*U+1≤D := by dsimp [D]; omega
  have hrle : r M n≤D := (r_le hM n).trans hnle
  have hJle : J M b n U≤D := J_le hM hb n U
  have hq := menu_field_upper (p := p) (J M b n U+2) K
  have hc : 8*p^(4*K+1)≤C := by dsimp [C,coefficientBase]; omega
  have hqle : p^(dim M b p K n U)≤8*C*D := by
    change p^(menuDegree p (J M b n U+2) K)≤_
    have hD3 : J M b n U+2+1≤4*D := by omega
    have hm := Nat.mul_le_mul hc hD3
    exact hq.trans (by nlinarith)
  have hdle : dim M b p K n U≤8*C*D :=
    (WeightedGlobalExtensionBudget.degree_le_field_size (p := p) _).trans hqle
  have ht := menu_field_lower (p := p) (J M b n U+2) K
  have htarget : 8*(J M b n U+3)*p^(4*K)≤8*C*D := by
    apply le_trans _ hqle
    simpa only [dim,show J M b n U+2+1=J M b n U+3 by omega] using ht
  have hu : word M b p K n U≤2*(
      LightWeightedGlobalDigitLength.word C D+LightWeightedGlobalDigitLength.word C D+
      LightWeightedGlobalDigitLength.word C (8*C*D)+8*C*D+D+D+8*C*D+100) := by
    unfold word LightWeightedGlobalDigitLength.word
    gcongr
  apply hu.trans
  change _≤1000*C^2*D
  have hC2 : C≤C^2 := by nlinarith
  have hCD : C≤C*D := Nat.le_mul_of_pos_right C (by omega)
  have hC2D : C^2≤C^2*D := Nat.le_mul_of_pos_right (C^2) (by omega)
  have hDD : D≤C^2*D := Nat.le_mul_of_pos_left D (by positivity)
  have hCDD : C*D≤C^2*D := Nat.mul_le_mul_right D hC2
  have hone : 1≤C^2*D := Nat.succ_le_of_lt (by positivity)
  unfold LightWeightedGlobalDigitLength.word
  ring_nf
  omega

theorem word_polynomial {M b p K : ℕ} [Fact p.Prime]
    (hM : 1<M) (hb : 1<b) (n U : ℕ) :
    word M b p K n U≤coefficient M b p K*(n+1)^2*(U+1) := by
  have hN : n^2≤(n+1)^2 := by gcongr; omega
  have hNmul : (n+1)^2≤(n+1)^2*(U+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hUmul : U+1≤(n+1)^2*(U+1) := Nat.le_mul_of_pos_left _ (by positivity)
  have hD : n^2+4*U+3≤5*((n+1)^2*(U+1)) := by omega
  apply (word_linear_bound hM hb n U).trans
  unfold coefficient
  nlinarith [Nat.mul_le_mul_left (1000*(coefficientBase M b p K)^2) hD]

def need (M b p K n U : ℕ) : Need := ⟨word M b p K n U,4,2⟩

theorem poly_need {M b p K : ℕ} [Fact p.Prime] (hM : 1<M) (hb : 1<b) :
    PolyNeed (need M b p K) := by
  let A := coefficient M b p K
  have hA : 4≤A := by
    have hh : 1≤coefficientBase M b p K := by unfold coefficientBase; omega
    dsimp [A,coefficient]
    nlinarith
  have hAC : A≤2^Nat.size A := (Nat.lt_size_self A).le
  refine ⟨Nat.size A,2,fun n U => ?_⟩
  have hProd : 1≤((n+1)*(U+1))^2 := Nat.succ_le_of_lt (by positivity)
  have hBig : A≤polyBound (Nat.size A) 2 [n,U] := by
    have hh := hAC.trans (Nat.le_mul_of_pos_right (2^Nat.size A) (show 0<((n+1)*(U+1))^2 by positivity))
    simpa [polyBound] using hh
  refine ⟨?_,by change 4≤_; omega,by change 2≤_; omega⟩
  change word M b p K n U≤polyBound (Nat.size A) 2 [n,U]
  apply (word_polynomial hM hb n U).trans
  have hU : U+1≤(U+1)^2 := by nlinarith
  have hscalar := Nat.mul_le_mul hAC (Nat.mul_le_mul_left ((n+1)^2) hU)
  simpa [polyBound,mul_pow,mul_assoc] using hscalar


theorem program_meets_of_ok {lim : Limits} {M b p K n U dst depth : ℕ} [Fact p.Prime]
    (μ : ℕ → ℤ) (hM : 1<M) (hb : 1<b) (hn : 0<n)
    (hok : (need M b p K n U).Ok lim dst depth) :
    Meets lim (program M b p K) 0 depth [n,U,dst] μ (time M b p K n U)
      (fun z ν => z=((p^(dim M b p K n U) : ℕ) : ℤ) ∧
        Seg ν dst [(r M n : ℤ),J M b n U,dim M b p K n U,(p^(dim M b p K n U) : ℕ)] ∧
        Kept μ ν dst) := by
  exact program_meets μ hM hb hn hok.space hok.cells
    (by have hh := hok.depth; change depth+2≤lim.depth at hh; omega) hok.word

end ThreeSum.LightWeightedGlobalDimensions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


