-- Prove2me | Definitions.hex_32.hex_98.Def_YuHalf_M401
-- name    : YuHalf_M401
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-13T06:44:58.356684+00:00
-- url     : https://prove2.me/theorems/3298abb0-268a-5eda-8e7a-4aef042651e7

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Positivity
import Definitions.hex_28.hex_9e.Def_YuHalf_M400
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# C-B3 certificate: the generic base gap at `realArith` is the real base gap

`baseGap_real_eq` (contract with `BaseSound.lean`, W7): at `QStab.Sec9.realArith` the generic base gap
`baseGap` of `QStab/Cert/BaseExpr.lean` equals `E G((1 + T_ρ f)/2) - (r - 1) B̂(E f)` with `ρ = rhoOf r` and
`f = baseFun (baseSets idx)`, the quantity of `BaseReduced` (`QStab/Stage2/Conditions.lean`; (M) Lemma 9.11 (9.29),
`refs/M/qstability_below_one_v6.txt` l. 3051-3148; `refs/check/programs/induction.py`, `base`, l. 352-379).

* `rA_*`: the `realArith` operations are the real ones.
* `ptOf`, `cubeEquiv`, `sum_cube3`: the codes `0, …, 7` enumerate `{-1, 1}³` (`code3`).
* `foldl_range_add`, `foldl_range_ite`: the left folds over `List.range n` are finite sums.
* `kf_real`, `wt_real`, `sum_K_eq_one`: the weights are the noise kernel, which sums to `1`.
* `memOf_iff`: the membership tests `memOf` are the sets `baseSets` (finite check).
* `wsum_true`, `wsum_false`, `half_one_add_T`, `one_sub_half`: `p_x = (1 + T_ρ f x)/2`, `q_x = 1 - p_x`.
* `G_eq_G2`: `G p = G2 p (1 - p)` for every real `p` (`1 - (2p - 1)² = 4 p (1 - p)`).
* `rhoA_real`, `Ef_real`, `powS_real`, `PhatA_real`, `BhatA_real`, `EG_real`, and `baseGap_real_eq`.
-/

set_option autoImplicit false

namespace QStab.Sec9.CB3

open QStab QStab.Sec9 Finset

/-! ## The `realArith` operations -/

theorem rA_add (a b : ℝ) : realArith.add a b = a + b := rfl

theorem rA_neg (a : ℝ) : realArith.neg a = -a := rfl

theorem rA_mul (a b : ℝ) : realArith.mul a b = a * b := rfl

theorem rA_inv (a : ℝ) : realArith.inv a = a⁻¹ := rfl

theorem rA_sqrt (a : ℝ) : realArith.sqrt a = Real.sqrt a := rfl

theorem rA_sq (a : ℝ) : realArith.sq a = a ^ 2 := by
  show a * a = a ^ 2; ring

theorem rA_ofRat (n : ℤ) (d : ℕ) : realArith.ofRat n d = (n : ℝ) / (d : ℝ) := rfl

theorem rA_sub (a b : ℝ) : realArith.sub a b = a - b := by
  show a + -b = a - b; ring

theorem rA_div (a b : ℝ) : realArith.div a b = a / b := by
  show a * b⁻¹ = a / b; ring

theorem rA_ofInt (n : ℤ) : realArith.ofInt n = (n : ℝ) := by
  show (n : ℝ) / ((1 : ℕ) : ℝ) = n; simp

theorem rA_LG : realArith.LG = ((LG : ℚ) : ℝ) := by
  show ((327 : ℤ) : ℝ) / ((500 : ℕ) : ℝ) = ((LG : ℚ) : ℝ); norm_num [LG]

theorem rA_UG : realArith.UG = ((UG : ℚ) : ℝ) := by
  show ((-6 : ℤ) : ℝ) / ((25 : ℕ) : ℝ) = ((UG : ℚ) : ℝ); norm_num [UG]

theorem rA_VG : realArith.VG = ((VG : ℚ) : ℝ) := by
  show ((113 : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) = ((VG : ℚ) : ℝ); norm_num [VG]

/-! ## Codes of the points of `{-1, 1}³` -/

/-- The point of `{-1,1}³` with code `c` (bit `i` = coordinate `i`; inverse of `code3` on `c < 8`). -/
def ptOf (c : Nat) : Fin 3 → Bool := fun i => c.testBit i.val

theorem code3_lt (x : Fin 3 → Bool) : code3 x < 8 := by
  unfold code3; split_ifs <;> omega

theorem code3_ptOf : ∀ c : Fin 8, code3 (ptOf c) = c := by decide

theorem ptOf_code3 : ∀ x : Fin 3 → Bool, ptOf (code3 x) = x := by decide

/-- `{-1, 1}³ ≃ Fin 8` by the binary code. -/
def cubeEquiv : (Fin 3 → Bool) ≃ Fin 8 where
  toFun x := ⟨code3 x, code3_lt x⟩
  invFun c := ptOf c
  left_inv x := ptOf_code3 x
  right_inv c := Fin.ext (code3_ptOf c)

/-- Sums over the cube are sums over the codes `0, …, 7`. -/
theorem sum_cube3 (F : (Fin 3 → Bool) → ℝ) : ∑ x, F x = ∑ c ∈ range 8, F (ptOf c) := by
  rw [← Fin.sum_univ_eq_sum_range (fun c => F (ptOf c)) 8]
  exact Fintype.sum_equiv cubeEquiv F (fun c : Fin 8 => F (ptOf c))
    (fun x => by simp only [cubeEquiv, Equiv.coe_fn_mk]; rw [ptOf_code3])

/-! ## Left folds over `List.range` -/

theorem foldl_range_add (g : ℕ → ℝ) (a : ℝ) (n : ℕ) :
    (List.range n).foldl (fun acc y => acc + g y) a = a + ∑ y ∈ range n, g y := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, sum_range_succ]; simp; ring

theorem foldl_range_ite (P : ℕ → Prop) [DecidablePred P] (g : ℕ → ℝ) (a : ℝ) (n : ℕ) :
    (List.range n).foldl (fun acc y => if P y then acc + g y else acc) a =
      a + ∑ y ∈ range n, if P y then g y else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, sum_range_succ]
    simp only [List.foldl_cons, List.foldl_nil]
    split_ifs <;> ring

/-! ## The noise kernel -/

theorem kf_real (ρ : ℝ) (a b : Bool) : kf realArith ρ a b = kfac ρ a b := by
  unfold kf kfac
  split_ifs <;> simp only [rA_mul, rA_add, rA_sub, rA_ofInt, rA_ofRat] <;> push_cast <;> ring

theorem wt_real (ρ : ℝ) (c d : ℕ) : wt realArith ρ c d = ∏ i : Fin 3, kfac ρ (ptOf c i) (ptOf d i) := by
  rw [Fin.prod_univ_three]
  simp only [wt, rA_mul, kf_real]
  rfl

theorem sum_kfac (ρ : ℝ) (a : Bool) : ∑ b : Bool, kfac ρ a b = 1 := by
  cases a <;> simp [kfac] <;> ring

theorem sum_K_eq_one (ρ : ℝ) (x : Fin 3 → Bool) : ∑ y : Fin 3 → Bool, ∏ i, kfac ρ (x i) (y i) = 1 := by
  have h := (Finset.prod_univ_sum (fun _ : Fin 3 => (univ : Finset Bool)) (fun i b => kfac ρ (x i) b)).symm
  rw [Fintype.piFinset_univ] at h
  rw [h, Finset.prod_congr rfl (fun i _ => sum_kfac ρ (x i))]
  simp

/-! ## The base sets -/

theorem memOf_iff : ∀ (idx : Fin 7) (d : Fin 8), (code3 (ptOf d) ∈ baseSets idx ↔ memOf idx.val d = true) := by
  decide

theorem baseFun_ptOf (idx : Fin 7) {d : ℕ} (hd : d < 8) :
    baseFun (baseSets idx) (ptOf d) = if memOf idx.val d = true then 1 else -1 := by
  have h := memOf_iff idx ⟨d, hd⟩
  unfold baseFun
  by_cases hm : memOf idx.val d = true
  · rw [if_pos (h.mpr hm), if_pos hm]
  · rw [if_neg (fun h' => hm (h.mp h')), if_neg hm]

/-! ## `p_x` and `q_x` -/

theorem wsum_true (ρ : ℝ) (idx : Fin 7) (c : ℕ) :
    wsum realArith ρ (memOf idx.val) true c =
      ∑ y, (∏ i, kfac ρ (ptOf c i) (y i)) * (if code3 y ∈ baseSets idx then 1 else 0) := by
  unfold wsum
  simp only [rA_add]
  rw [foldl_range_ite (fun y => memOf idx.val y = true) (fun y => wt realArith ρ c y), rA_ofInt, sum_cube3]
  push_cast
  rw [zero_add]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hd8 := mem_range.mp hd
  rw [wt_real, code3_ptOf ⟨d, hd8⟩]
  have h := memOf_iff idx ⟨d, hd8⟩
  rw [code3_ptOf ⟨d, hd8⟩] at h
  by_cases hm : memOf idx.val d = true
  · rw [if_pos hm, if_pos (h.mpr hm), mul_one]
  · rw [if_neg hm, if_neg (fun h' => hm (h.mp h')), mul_zero]

theorem wsum_false (ρ : ℝ) (idx : Fin 7) (c : ℕ) :
    wsum realArith ρ (memOf idx.val) false c =
      ∑ y, (∏ i, kfac ρ (ptOf c i) (y i)) * (if code3 y ∈ baseSets idx then 0 else 1) := by
  unfold wsum
  simp only [rA_add]
  rw [foldl_range_ite (fun y => memOf idx.val y = false) (fun y => wt realArith ρ c y), rA_ofInt, sum_cube3]
  push_cast
  rw [zero_add]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hd8 := mem_range.mp hd
  rw [wt_real, code3_ptOf ⟨d, hd8⟩]
  have h := memOf_iff idx ⟨d, hd8⟩
  rw [code3_ptOf ⟨d, hd8⟩] at h
  by_cases hm : memOf idx.val d = true
  · rw [if_neg (by simp [hm]), if_pos (h.mpr hm), mul_zero]
  · rw [if_pos (by simpa using hm), if_neg (fun h' => hm (h.mp h')), mul_one]

theorem pq_sum (ρ : ℝ) (idx : Fin 7) (x : Fin 3 → Bool) :
    (∑ y, (∏ i, kfac ρ (x i) (y i)) * (if code3 y ∈ baseSets idx then (1 : ℝ) else 0)) +
      (∑ y, (∏ i, kfac ρ (x i) (y i)) * (if code3 y ∈ baseSets idx then (0 : ℝ) else 1)) = 1 := by
  rw [← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl (fun y _ => ?_)).trans (sum_K_eq_one ρ x)
  split_ifs <;> ring

theorem T_eq_pq (ρ : ℝ) (idx : Fin 7) (x : Fin 3 → Bool) :
    T ρ (baseFun (baseSets idx)) x =
      (∑ y, (∏ i, kfac ρ (x i) (y i)) * (if code3 y ∈ baseSets idx then (1 : ℝ) else 0)) -
        (∑ y, (∏ i, kfac ρ (x i) (y i)) * (if code3 y ∈ baseSets idx then (0 : ℝ) else 1)) := by
  unfold T baseFun
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  split_ifs <;> ring

theorem half_one_add_T (ρ : ℝ) (idx : Fin 7) (x : Fin 3 → Bool) :
    (1 + T ρ (baseFun (baseSets idx)) x) / 2 =
      ∑ y, (∏ i, kfac ρ (x i) (y i)) * (if code3 y ∈ baseSets idx then 1 else 0) := by
  have h1 := pq_sum ρ idx x
  rw [T_eq_pq]; linarith

theorem one_sub_half (ρ : ℝ) (idx : Fin 7) (x : Fin 3 → Bool) :
    1 - (1 + T ρ (baseFun (baseSets idx)) x) / 2 =
      ∑ y, (∏ i, kfac ρ (x i) (y i)) * (if code3 y ∈ baseSets idx then 0 else 1) := by
  have h1 := pq_sum ρ idx x
  rw [T_eq_pq]; linarith

/-! ## `G = G2` -/

theorem G_eq_G2 (p : ℝ) : G p = G2 realArith p (1 - p) := by
  have h1 : 1 - (2 * p - 1) ^ 2 = 4 * (p * (1 - p)) := by ring
  simp only [G, psi, Spec.D, hfun, lam, G2, rA_add, rA_mul, rA_sub, rA_div, rA_sqrt, rA_sq, rA_ofInt, rA_LG,
    rA_UG, rA_VG, h1]
  push_cast
  ring

/-! ## The remaining pieces -/

theorem rhoA_real (r : ℝ) : rhoA realArith r = rhoOf r := by
  simp only [rhoA, rhoOf, rA_sqrt, rA_sub, rA_sq, rA_ofInt]
  push_cast
  ring_nf

theorem Ef_real (idx : Fin 7) : Ef realArith (memOf idx.val) = E (baseFun (baseSets idx)) := by
  unfold Ef E
  simp only [rA_mul, rA_add, rA_ofRat, rA_ofInt]
  rw [foldl_range_add, sum_cube3]
  rw [Finset.sum_congr rfl (fun d hd => baseFun_ptOf idx (mem_range.mp hd))]
  simp only [Fintype.card_fin]
  push_cast
  rw [zero_add]
  have e : ∀ d ∈ range 8, (if memOf idx.val d = true then (1 : ℝ) else -1) =
      (if memOf idx.val d = true then ((1 : ℤ) : ℝ) else ((-1 : ℤ) : ℝ)) := by
    intro d _; push_cast; rfl
  rw [Finset.sum_congr rfl e]
  push_cast
  ring

theorem powS_real (m : ℝ) (n : ℕ) : powS realArith m n = m ^ (n + 1) := by
  induction n with
  | zero => simp [powS]
  | succ n ih => simp only [powS, rA_mul, ih]; ring

theorem ofFn_getD (c : Cell) (j : Fin 12) : (List.ofFn c.coef).getD j.val 0 = c.coef j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp

theorem PhatA_real (c : Cell) (m : ℝ) : PhatA realArith (List.ofFn c.coef) m = Phat c m := by
  unfold PhatA Phat
  simp only [rA_add, rA_mul, rA_ofRat, rA_ofInt, powS_real]
  rw [foldl_range_add, ← Fin.sum_univ_eq_sum_range]
  refine congrArg₂ (· + ·) (by push_cast; ring) (Finset.sum_congr rfl (fun j _ => ?_))
  rw [ofFn_getD]
  norm_num

theorem BhatA_real (c : Cell) (m : ℝ) : BhatA realArith (List.ofFn c.coef) m = Bhat c m := by
  unfold BhatA Bhat
  rw [rA_mul, rA_sub, rA_sq, rA_ofInt, PhatA_real]
  push_cast
  ring

theorem EG_real (ρ : ℝ) (idx : Fin 7) :
    EG realArith ρ (memOf idx.val) = E (fun x => G ((1 + T ρ (baseFun (baseSets idx)) x) / 2)) := by
  unfold EG E
  simp only [rA_mul, rA_add, rA_ofRat, rA_ofInt]
  rw [foldl_range_add, sum_cube3]
  have key : ∀ c ∈ range 8,
      G2 realArith (wsum realArith ρ (memOf idx.val) true c) (wsum realArith ρ (memOf idx.val) false c) =
        G ((1 + T ρ (baseFun (baseSets idx)) (ptOf c)) / 2) := by
    intro c _
    rw [wsum_true, wsum_false, ← half_one_add_T, ← one_sub_half, G_eq_G2]
  rw [Finset.sum_congr rfl key]
  simp only [Fintype.card_fin]
  push_cast
  ring

/-- **Contract with W7 (`BaseSound.lean`).** At `realArith` the generic gap is the real base gap of
`BaseReduced`. -/
theorem baseGap_real_eq (c : Cell) (idx : Fin 7) (r : ℝ) :
    baseGap realArith (List.ofFn c.coef) (memOf idx.val) r =
      E (fun x => G ((1 + T (rhoOf r) (baseFun (baseSets idx)) x) / 2)) -
        (r - 1) * Bhat c (E (baseFun (baseSets idx))) := by
  unfold baseGap
  rw [rA_sub, rA_mul, rA_sub, rA_ofInt, rhoA_real, EG_real, BhatA_real, Ef_real]
  push_cast
  ring

end QStab.Sec9.CB3
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
/-!
# C-B5 certificate: interval arithmetic core (computational, no Mathlib)

Fixed-point outward-rounded intervals for the kernel checker of `(C)` Lemma `continuationcert`
(`QStab/Stage2/Cont/CertIface.lean`, contract `continuation_cert`; design `scratch/cb5/DESIGN.md`).

* `Iv`: an interval `[lo/S, hi/S]` with `Int` endpoints at scale `S = 2^64` and a validity flag `ok`
  (`ok = false` means "no information", e.g. the explicit value `Iv.bad`). Among the arithmetic primitives on
  valid operands only `inv` produces it, namely for an interval that is not strictly positive (it then returns
  `Iv.bad`); the other primitives propagate the operands' flags, and the elementary evaluators below inherit
  this. The integration evaluators also conjoin admissibility guards into `ok` (`pieceI`: `a ≤ lo ≤ hi`;
  `topI`: `t_K ≤ s0_lo`; `FI`: `s_hi ≤ s0_lo` and `k ≤ K`), so they can return `ok = false` on valid inputs, e.g.
  `(pieceI 1 0 0).ok = false` and `(FI jtab (Iv.pt 1)).ok = false` (regressions in `IvTest.lean`).
  The real semantics (`Iv.mem`, in `IvSound.lean`) is *weak*: `I.mem x :↔ (I.ok = true → lo/S ≤ x ≤ hi/S)`,
  so every operation is sound without side conditions and the final tests `posB`/`negB` demand `ok`.
* All operations round outward (floor for lower ends, ceil for upper ends) and call the kernel-accelerated
  `Nat`/`Int` primitives directly. `isqrt` is Newton's iteration with fuel from a decision-tree guess; its
  result is only *proposed*: `sqrtLoN`/`sqrtHiN` validate it a posteriori (`r² ≤ N`, resp. `N ≤ r²`) with
  trivially valid fallbacks.
* Elementary evaluators: `sigM`, `sigP` (`σ_∓ = (1 ∓ x)/2`), `rs` (`σ^{-1/2}`), `phiOf`, `dphiOf`, `ddphiOf`
  (`φ, φ', φ''` from `σ_∓^{-1/2}`), `DI` (`D(x) = √(1+√(1-x²))`), `eI` (`e(s)`), `sOfI` (`s(x)`), `s0I`.
* J-table interface: `JT` (binary search tree of numerators of partial midpoint/trapezoid sums at the
  grid `t_k = k/4096`), `stepOK`/`tabOK` (kernel step checks), `pieceI`/`topI` (partial and top pieces),
  `FI` (enclosure of `F` on an interval `X ⊆ [0, 1)`), `FsupI` (enclosure of `F(1) = J(s0)`).
-/

set_option autoImplicit false

namespace QStab.Cont.Cert

/-- The scale `S = 2^64`. -/
def S : Nat := 18446744073709551616

/-- `S^2 = 2^128`. -/
def S2 : Nat := 340282366920938463463374607431768211456

/-! ## `Int` helpers (constructor cases, no instances) -/

/-- `a ≤ b`. -/
def ile : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.ble a b
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => true
  | Int.negSucc a, Int.negSucc b => Nat.ble b a

/-- `a < b`. -/
def ilt : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.blt a b
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => true
  | Int.negSucc a, Int.negSucc b => Nat.blt b a

/-- Minimum. -/
def imin (a b : Int) : Int := cond (ile a b) a b

/-- Maximum. -/
def imax (a b : Int) : Int := cond (ile a b) b a

/-- `⌊x / S⌋`. -/
def fdS : Int → Int
  | Int.ofNat n => Int.ofNat (Nat.div n S)
  | Int.negSucc n => Int.negSucc (Nat.div n S)

/-- `⌈x / S⌉`. -/
def cdS : Int → Int
  | Int.ofNat n => Int.ofNat (Nat.div (Nat.add n 18446744073709551615) S)
  | Int.negSucc n => Int.negOfNat (Nat.div (Nat.succ n) S)

/-- `⌊x / d⌋` (meaningful for `d > 0`). -/
def fdN (x : Int) (d : Nat) : Int :=
  match x with
  | Int.ofNat n => Int.ofNat (Nat.div n d)
  | Int.negSucc n => Int.negSucc (Nat.div n d)

/-- `⌈x / d⌉` (meaningful for `d > 0`). -/
def cdN (x : Int) (d : Nat) : Int :=
  match x with
  | Int.ofNat n => Int.ofNat (Nat.div (Nat.add n (Nat.sub d 1)) d)
  | Int.negSucc n => Int.negOfNat (Nat.div (Nat.succ n) d)

/-! ## Intervals -/

/-- The interval `[lo/S, hi/S]` (meaningful only when `ok = true`). -/
structure Iv where
  /-- lower numerator -/
  lo : Int
  /-- upper numerator -/
  hi : Int
  /-- validity flag -/
  ok : Bool

namespace Iv

/-- The exact point `n / S`. -/
def pt (n : Nat) : Iv := ⟨Int.ofNat n, Int.ofNat n, true⟩

/-- The interval `[lo/S, hi/S]` (valid). -/
def cst (lo hi : Int) : Iv := ⟨lo, hi, true⟩

/-- No information. -/
def bad : Iv := ⟨0, 0, false⟩

/-- The point `1`. -/
def one : Iv := pt S

/-- Sum. -/
def add (a b : Iv) : Iv := ⟨Int.add a.lo b.lo, Int.add a.hi b.hi, a.ok && b.ok⟩

/-- Difference. -/
def sub (a b : Iv) : Iv := ⟨Int.sub a.lo b.hi, Int.sub a.hi b.lo, a.ok && b.ok⟩

/-- Negation. -/
def neg (a : Iv) : Iv := ⟨Int.neg a.hi, Int.neg a.lo, a.ok⟩

/-- Doubling. -/
def dbl (a : Iv) : Iv := ⟨Int.add a.lo a.lo, Int.add a.hi a.hi, a.ok⟩

/-- Product (four corner products, outward rounded). -/
def mul (a b : Iv) : Iv :=
  let p1 := Int.mul a.lo b.lo
  let p2 := Int.mul a.lo b.hi
  let p3 := Int.mul a.hi b.lo
  let p4 := Int.mul a.hi b.hi
  ⟨fdS (imin (imin p1 p2) (imin p3 p4)), cdS (imax (imax p1 p2) (imax p3 p4)), a.ok && b.ok⟩

/-- Square. -/
def sq (a : Iv) : Iv :=
  let p1 := Int.mul a.lo a.lo
  let p2 := Int.mul a.hi a.hi
  cond (ile 0 a.lo) ⟨fdS p1, cdS p2, a.ok⟩
    (cond (ile a.hi 0) ⟨fdS p2, cdS p1, a.ok⟩ ⟨0, cdS (imax p1 p2), a.ok⟩)

/-- Inverse of a positive interval (`ok = false` unless `0 < lo` and `0 < hi`). -/
def inv (a : Iv) : Iv :=
  match a.lo, a.hi with
  | Int.ofNat (Nat.succ n), Int.ofNat (Nat.succ m) =>
      ⟨Int.ofNat (Nat.div S2 (Nat.succ m)), Int.ofNat (Nat.div (Nat.add S2 n) (Nat.succ n)), a.ok⟩
  | _, _ => bad

/-- Newton's iteration `x ↦ ⌊(x + ⌊n/x⌋)/2⌋` for the floor square root, while it decreases. -/
def isqrtAux : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | fuel + 1, n, x =>
    let y := Nat.shiftRight (Nat.add x (Nat.div n x)) 1
    cond (Nat.blt y x) (isqrtAux fuel n y) x

/-- Initial guess `2^(2i+2) ≥ √n` for `n ∈ [2^(4i), 2^(4i+4))` (decision tree for `2^64 ≤ n < 2^192`). -/
def guess (n : Nat) : Nat :=
  cond (Nat.blt n 18446744073709551616) 4294967296
  (cond (Nat.ble 6277101735386680763835789423207666416102355444464034512896 n) (Nat.succ n)
  (cond (Nat.blt n 340282366920938463463374607431768211456)
    (cond (Nat.blt n 79228162514264337593543950336)
      (cond (Nat.blt n 1208925819614629174706176)
        (cond (Nat.blt n 4722366482869645213696)
          (cond (Nat.blt n 295147905179352825856)
            (17179869184)
            (68719476736))
          (cond (Nat.blt n 75557863725914323419136)
            (274877906944)
            (1099511627776)))
        (cond (Nat.blt n 309485009821345068724781056)
          (cond (Nat.blt n 19342813113834066795298816)
            (4398046511104)
            (17592186044416))
          (cond (Nat.blt n 4951760157141521099596496896)
            (70368744177664)
            (281474976710656))))
      (cond (Nat.blt n 5192296858534827628530496329220096)
        (cond (Nat.blt n 20282409603651670423947251286016)
          (cond (Nat.blt n 1267650600228229401496703205376)
            (1125899906842624)
            (4503599627370496))
          (cond (Nat.blt n 324518553658426726783156020576256)
            (18014398509481984)
            (72057594037927936)))
        (cond (Nat.blt n 1329227995784915872903807060280344576)
          (cond (Nat.blt n 83076749736557242056487941267521536)
            (288230376151711744)
            (1152921504606846976))
          (cond (Nat.blt n 21267647932558653966460912964485513216)
            (4611686018427387904)
            (18446744073709551616)))))
    (cond (Nat.blt n 1461501637330902918203684832716283019655932542976)
      (cond (Nat.blt n 22300745198530623141535718272648361505980416)
        (cond (Nat.blt n 87112285931760246646623899502532662132736)
          (cond (Nat.blt n 5444517870735015415413993718908291383296)
            (73786976294838206464)
            (295147905179352825856))
          (cond (Nat.blt n 1393796574908163946345982392040522594123776)
            (1180591620717411303424)
            (4722366482869645213696)))
        (cond (Nat.blt n 5708990770823839524233143877797980545530986496)
          (cond (Nat.blt n 356811923176489970264571492362373784095686656)
            (18889465931478580854784)
            (75557863725914323419136))
          (cond (Nat.blt n 91343852333181432387730302044767688728495783936)
            (302231454903657293676544)
            (1208925819614629174706176))))
      (cond (Nat.blt n 95780971304118053647396689196894323976171195136475136)
        (cond (Nat.blt n 374144419156711147060143317175368453031918731001856)
          (cond (Nat.blt n 23384026197294446691258957323460528314494920687616)
            (4835703278458516698824704)
            (19342813113834066795298816))
          (cond (Nat.blt n 5986310706507378352962293074805895248510699696029696)
            (77371252455336267181195264)
            (309485009821345068724781056)))
        (cond (Nat.blt n 24519928653854221733733552434404946937899825954937634816)
          (cond (Nat.blt n 1532495540865888858358347027150309183618739122183602176)
            (1237940039285380274899124224)
            (4951760157141521099596496896))
          (cond (Nat.blt n 392318858461667547739736838950479151006397215279002157056)
            (19807040628566084398385987584)
            (79228162514264337593543950336)))))))

/-- Proposed floor square root (never trusted). -/
def isqrt (n : Nat) : Nat := cond (Nat.beq n 0) 0 (isqrtAux 80 n (guess n))

/-- Validated lower root: `r` with `r² ≤ n·S` (so `r/S ≤ √(n/S)`). -/
def sqrtLoN (n : Nat) : Nat :=
  let N := Nat.mul n S
  let r := isqrt N
  cond (Nat.ble (Nat.mul r r) N) r 0

/-- Validated upper root: `r` with `n·S ≤ r²` (so `√(n/S) ≤ r/S`). -/
def sqrtHiN (n : Nat) : Nat :=
  let N := Nat.mul n S
  let r := isqrt N
  cond (Nat.ble N (Nat.mul r r)) r
    (cond (Nat.ble N (Nat.mul (Nat.succ r) (Nat.succ r))) (Nat.succ r) (Nat.succ N))

/-- Square root (`Real.sqrt` is monotone on `ℝ`, negative parts clamp to `0`). -/
def sqrt (a : Iv) : Iv :=
  ⟨Int.ofNat (sqrtLoN a.lo.toNat), Int.ofNat (sqrtHiN a.hi.toNat), a.ok⟩

/-- Division by a positive natural number `d`. -/
def divNat (a : Iv) (d : Nat) : Iv := ⟨fdN a.lo d, cdN a.hi d, a.ok⟩

/-- Multiplication by a natural number. -/
def mulNat (a : Iv) (n : Nat) : Iv := ⟨Int.mul a.lo (Int.ofNat n), Int.mul a.hi (Int.ofNat n), a.ok⟩

/-- Intersection of two enclosures of the same number (keeps the valid one if only one is valid). -/
def meet (a b : Iv) : Iv := cond a.ok (cond b.ok ⟨imax a.lo b.lo, imin a.hi b.hi, true⟩ a) b

/-- Monotone hull `[a.lo, b.hi]` (for `f` nondecreasing, `a ∋ f(l)`, `b ∋ f(h)`). -/
def hullUp (a b : Iv) : Iv := ⟨a.lo, b.hi, a.ok && b.ok⟩

/-- Antitone hull `[b.lo, a.hi]` (for `f` nonincreasing, `a ∋ f(l)`, `b ∋ f(h)`). -/
def hullDn (a b : Iv) : Iv := ⟨b.lo, a.hi, a.ok && b.ok⟩

/-- Certified positivity. -/
def posB (a : Iv) : Bool := a.ok && ilt 0 a.lo

/-- Certified negativity. -/
def negB (a : Iv) : Bool := a.ok && ilt a.hi 0

/-- Certified nonnegativity. -/
def nonnegB (a : Iv) : Bool := a.ok && ile 0 a.lo

end Iv

open Iv

/-! ## Elementary evaluators -/

/-- `σ_-(x) = (1 - x)/2`. -/
def sigM (X : Iv) : Iv := divNat (sub one X) 2

/-- `σ_+(x) = (1 + x)/2`. -/
def sigP (X : Iv) : Iv := divNat (add one X) 2

/-- `σ^{-1/2} = 1/√σ`. -/
def rs (A : Iv) : Iv := inv (sqrt A)

/-- Cube. -/
def cube (A : Iv) : Iv := mul (sq A) A

/-- Fifth power. -/
def pow5 (A : Iv) : Iv := mul (sq (sq A)) A

/-- `φ = (σ_-^{-1/2} - σ_+^{-1/2})/4` from `A ∋ σ_-^{-1/2}`, `B ∋ σ_+^{-1/2}`. -/
def phiOf (A B : Iv) : Iv := divNat (sub A B) 4

/-- `φ' = (σ_-^{-3/2} + σ_+^{-3/2})/16`. -/
def dphiOf (A B : Iv) : Iv := divNat (add (cube A) (cube B)) 16

/-- `φ'' = 3 (σ_-^{-5/2} - σ_+^{-5/2})/64`. -/
def ddphiOf (A B : Iv) : Iv := divNat (mulNat (sub (pow5 A) (pow5 B)) 3) 64

/-- `D(x) = √(1 + √(1 - x²))`. -/
def DI (X : Iv) : Iv := sqrt (add one (sqrt (sub one (sq X))))

/-- `e(s) = 2 √(1 + s^6 / ((1 - s^4) √(1 - s^4)))`. -/
def eI (X : Iv) : Iv :=
  let s2 := sq X
  let s4 := sq s2
  let om := sub one s4
  dbl (sqrt (add one (mul (mul s4 s2) (inv (mul om (sqrt om))))))

/-- `s(x) = √(√((1 - x)/2))`. -/
def sOfI (X : Iv) : Iv := sqrt (sqrt (sigM X))

/-- `s0 = √(√(1/2))`. -/
def s0I : Iv := sqrt (sqrt (pt 9223372036854775808))

/-! ## The J-table and the enclosure of `F` -/

/-- Grid size `N = 4096`. -/
def NG : Nat := 4096

/-- Grid step numerator `S / N = 2^52`. -/
def GS : Nat := 4503599627370496

/-- `K = ⌊s0 N⌋ = 3444`. -/
def KT : Nat := 3444

/-- Grid point numerator `k S / N`. -/
def gridN (k : Nat) : Nat := Nat.mul k GS

/-- Midpoint numerator `(2k+1) S / (2N)`. -/
def midN (k : Nat) : Nat := Nat.mul (Nat.add (Nat.mul 2 k) 1) 2251799813685248

/-- A binary search tree of table entries: `get k` returns `(lo_k, hi_k)`, numerators (scale `S`) of
lower/upper bounds for `J(t_k)` (only the differences `lo_{k'} - lo_k`, `hi_{k'} - hi_k` are used). -/
inductive JT where
  /-- an entry -/
  | leaf (lo hi : Nat)
  /-- indices `< split` go left -/
  | node (split : Nat) (l r : JT)

/-- Table lookup. -/
def JT.get : JT → Nat → Nat × Nat
  | .leaf lo hi, _ => (lo, hi)
  | .node s l r, k => cond (Nat.blt k s) (JT.get l k) (JT.get r k)

/-- Step `k` given `e0 ∋ e(t_k)`, `e1 ∋ e(t_{k+1})`: `lo_{k+1} - lo_k ≤ ⌊e_lo(m_k)/N⌋` (midpoint rule) and
`hi_{k+1} - hi_k ≥ ⌈(e_hi(t_k) + e_hi(t_{k+1}))/(2N)⌉` (trapezoid rule). -/
def stepOK' (t : JT) (k : Nat) (e0 e1 : Iv) : Bool :=
  let a := JT.get t k
  let b := JT.get t (Nat.succ k)
  let em := eI (pt (midN k))
  em.ok && e0.ok && e1.ok &&
  Nat.ble b.1 (Nat.add a.1 (Nat.div em.lo.toNat 4096)) &&
  Nat.ble (Nat.add a.2 (Nat.div (Nat.add (Nat.add e0.hi.toNat e1.hi.toNat) 8191) 8192)) b.2

/-- Step `k` of the table check. -/
def stepOK (t : JT) (k : Nat) : Bool :=
  stepOK' t k (eI (pt (gridN k))) (eI (pt (gridN (Nat.succ k))))

/-- Steps `k, …, k + n - 1`, sharing the grid-point evaluations (`e0 ∋ e(t_k)`). -/
def tabOK (t : JT) : Nat → Nat → Iv → Bool
  | 0, _, _ => true
  | n + 1, k, e0 =>
    let e1 := eI (pt (gridN (Nat.succ k)))
    stepOK' t k e0 e1 && tabOK t n (Nat.succ k) e1

/-- `a + 2 ⌊(b - a)/2⌋`. -/
def evenDown (a b : Nat) : Nat := Nat.add a (Nat.mul 2 (Nat.div (Nat.sub b a) 2))

/-- Enclosure of `∫_{a/S}^{s} e` for every `s ∈ [lo/S, hi/S]` (needs `a ≤ lo ≤ hi ≤ s0·S`): midpoint rule on
`[a, evenDown a lo]` (lower) and trapezoid rule on `[a, hi]` (upper). -/
def pieceI (a lo hi : Nat) : Iv :=
  let b := evenDown a lo
  let em := eI (pt (Nat.div (Nat.add a b) 2))
  let ea := eI (pt a)
  let eh := eI (pt hi)
  ⟨fdS (Int.mul em.lo (Int.ofNat (Nat.sub b a))),
   cdN (Int.mul (Int.add ea.hi eh.hi) (Int.ofNat (Nat.sub hi a))) 36893488147419103232,
   em.ok && ea.ok && eh.ok && Nat.ble a lo && Nat.ble lo hi⟩

/-- Enclosure of the top piece `∫_{t_K}^{s0} e`: midpoint rule on `[t_K, evenDown t_K s0_lo]` and trapezoid
rule on `[t_K, s0]` with the exact end value `e(s0) = 2√2 = √8`. -/
def topI : Iv :=
  let s0 := s0I
  let tK := Nat.mul KT GS
  let b := evenDown tK s0.lo.toNat
  let em := eI (pt (Nat.div (Nat.add tK b) 2))
  let eK := eI (pt tK)
  let e8 := sqrt (pt 147573952589676412928)
  ⟨fdS (Int.mul em.lo (Int.ofNat (Nat.sub b tK))),
   cdN (Int.mul (Int.add eK.hi e8.hi) (Int.ofNat (Nat.sub s0.hi.toNat tK))) 36893488147419103232,
   s0.ok && em.ok && eK.ok && e8.ok && Nat.ble tK s0.lo.toNat⟩

/-- Enclosure of `F(1) = J(s0) = (J(t_K) - J(t_0)) + ∫_{t_K}^{s0} e`. -/
def FsupI (t : JT) : Iv :=
  let z := JT.get t KT
  let a := JT.get t 0
  add ⟨Int.subNatNat z.1 a.1, Int.subNatNat z.2 a.2, true⟩ topI

/-- Enclosure of `F(x)` for every `x ∈ X ⊆ [0, 1)`: `F(0) = 0`; otherwise, with `s = s(x) ∈ [s_lo, s_hi]`,
`k = ⌊s_lo N⌋`, `F(x) = ∫_s^{s0} e = (J(t_K) - J(t_k)) + ∫_{t_K}^{s0} e - ∫_{t_k}^{s} e`. -/
def FI (t : JT) (X : Iv) : Iv :=
  cond (ile X.hi 0) ⟨0, 0, X.ok⟩
  (let sI := sOfI X
   let slo := sI.lo.toNat
   let shi := sI.hi.toNat
   let k := Nat.div slo GS
   let z := JT.get t KT
   let a := JT.get t k
   let r := sub (add ⟨Int.subNatNat z.1 a.1, Int.subNatNat z.2 a.2, true⟩ topI) (pieceI (Nat.mul k GS) slo shi)
   ⟨r.lo, r.hi, r.ok && X.ok && sI.ok && Nat.ble shi s0I.lo.toNat && Nat.ble k KT⟩)

end QStab.Cont.Cert
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# C-B3: the kernel checker for the reduced base condition (core-only)

The generic base gap of `QStab/Cert/BaseExpr.lean` is evaluated in the outward-rounded interval arithmetic `Iv`
of `QStab/Stage2/Cont/Cert/Iv.lean` (scale `S = 2^64`; soundness `QStab/Stage2/Cont/Cert/IvSound.lean`):

* `ivArith : Arith Iv` (`ofRat n d` encloses `n/d` by `[⌊nS/d⌋, ⌈nS/d⌉]`; the other operations are those of `Iv`);
* `pieceOK coef mem a b`: the enclosure of the gap over `r ∈ [a/S, b/S]` is positive (`Iv.posB`);
* `chkCell coef idx R0 R1 (b₀ :: b₁ :: … :: bₙ)`: `b₀/S ≤ R0/10⁴`, every piece `[bᵢ/S, bᵢ₊₁/S]` passes, and
  `R1/10⁴ ≤ bₙ/S`. Hence the gap is positive on `[R0/10⁴, R1/10⁴]` (`QStab/Cert/BaseSound.lean`).

The breakpoints are found by an untrusted adaptive bisection (`scratch/cb3/gen.py`, an exact mirror of these
definitions) and re-checked by the kernel (`QStab/Cert/BaseData*.lean`, `decide +kernel`).
-/

set_option autoImplicit false

namespace QStab.Sec9.CB3

open QStab.Sec9 QStab.Cont.Cert

/-- Enclosure of `n / d` at scale `S`: `[⌊nS/d⌋, ⌈nS/d⌉]` (`bad` if `d = 0`). -/
def ivOfRat (n : Int) (d : Nat) : Iv :=
  cond (Nat.beq d 0) Iv.bad ⟨fdN (Int.mul n (Int.ofNat S)) d, cdN (Int.mul n (Int.ofNat S)) d, true⟩

/-- The interval arithmetic `Iv` as an `Arith`. -/
def ivArith : Arith Iv where
  ofRat := ivOfRat
  add := Iv.add
  neg := Iv.neg
  mul := Iv.mul
  inv := Iv.inv
  sqrt := Iv.sqrt
  sq := Iv.sq

/-- The piece `[a/S, b/S]` passes: the interval enclosure of the gap over it is positive. -/
def pieceOK (coef : List Int) (mem : Nat → Bool) (a b : Nat) : Bool :=
  Iv.posB (baseGap ivArith coef mem (Iv.cst (Int.ofNat a) (Int.ofNat b)))

/-- All pieces `[a, b₁], [b₁, b₂], …` pass and the last breakpoint covers `R1/10⁴`. -/
def chkPieces (coef : List Int) (mem : Nat → Bool) (R1 : Nat) : Nat → List Nat → Bool
  | _, [] => false
  | a, [b] => pieceOK coef mem a b && Nat.ble (Nat.mul R1 S) (Nat.mul b 10000)
  | a, b :: c :: rest => pieceOK coef mem a b && chkPieces coef mem R1 b (c :: rest)

/-- The checker for one cell `[R0/10⁴, R1/10⁴]` and one representative `idx`, with breakpoints `b₀ :: bs`. -/
def chkCell (coef : List Int) (idx R0 R1 : Nat) : List Nat → Bool
  | [] => false
  | b0 :: rest => Nat.ble (Nat.mul b0 10000) (Nat.mul R0 S) && chkPieces coef (memOf idx) R1 b0 rest

end QStab.Sec9.CB3


