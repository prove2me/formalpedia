-- Prove2me | Definitions.hex_34.hex_c5.Def_DSubmissionMultiscalePlanCanParams
-- name    : DSubmissionMultiscalePlanCanParams
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:49:27.076314+00:00
-- url     : https://prove2.me/theorems/34c5b3da-f569-541d-a7e9-2cf7febce18f
-- title:
--   D module Submission.Multiscale.PlanCanParams
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_9d.hex_92.Def_DSubmissionMultiscaleWidthPlan
import Definitions.hex_6f.hex_a5.Def_DSubmissionMultiscalePlanCanList
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_b6.hex_cc.Def_DSubmissionCompilerLayout
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! # The first planner stage: every scalar parameter of the width plan

From the Walsh width `k` (input word, `ι = ℕ`) one fixed RAM program computes every
parameter of `Multiscale.Policy` and `Multiscale.WidthPlan`:

* `params k : Out.T` (see `params`): `(beta, L, d)`; the tapes of length `d` of
  `blockSize`, `prefixSize`, `blockBits` per block; the tapes of length `L` of `blk` and
  `r` per position; and `(u, z, m, t, labelBits, a, W, R, reserve, slots, f, low, tail,
  groups, e)`. Read-back lemmas: `params_beta` … `params_e`, `sizes_look`, `prefix_look`,
  `bits_look`, `blk_look`, `r_look`, and the `_len` lemmas.
* `dry : env.Dry id Out params` on the bench `env` with input `k`, word bound `2^k` and
  work measure `k`; `params_can` is the same as a `Can`; `program`/`plan_ok` give one
  closed program with work `C·((k+2)^D+1)` and words below `(2^k+2)^D`.

How it is computed:
* every logarithm (`Nat.log 3 (2^β)`, `bitsAt`, `u = log₂(k+1)`), the ceiling logarithm
  `reserve` and `Nat.sqrt` are *counts* of `j < n` with `c^(j+1) ≤ x` (`logG`, `clogG`,
  `sqrtG`, from `PlanCanList.count_grain`), so their cost is polynomial in the exponent, not
  in the value; constant-base powers are product loops (`powG`); `C(2t,t)` uses exact
  multiplicative updates (`chooseG`); sums are accumulation loops (`sumG`);
* `prefixSize` has the closed form `(i+1)·⌊L/d⌋ + min(i+1, L mod d)` (`prefix_eq`);
* `beta k = Nat.find` is a bounded search (`PlanCanList.findD_grain`) over
  `β < C₀·(k+1)` of the feasibility word of `feasG`; the block of a position is the
  same kind of search over the prefix sizes (`blkN`, `blkN_eq`).

The constants `C₀` (`beta_lin`) and `C₁` (`labelBits_lin`, needed only for `W = 2^labelBits`)
are not effective: they come from `WidthPlan.eventually_f_pos` and the maximum over the
finitely many smaller widths. They enter the program only as literals. -/

namespace Multiscale.PlanCanParams
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open Multiscale.PlanCanList (climbs_scan count_grain findD_grain)

/-! ## Pure lemmas -/

theorem countP_lt (n c : ℕ) : (List.range n).countP (fun j => decide (j < c)) = min n c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [PlanCanList.countP_range_succ, ih]
    by_cases h : n < c <;> simp [h] <;> omega

theorem sum_ite_lt_min (n r : ℕ) : ∑ j ∈ range n, (if j < r then 1 else 0) = min n r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases h : n < r <;> simp [h] <;> omega

theorem find?_range_eq {P : ℕ → Prop} [DecidablePred P] (h : ∃ n, P n) (N : ℕ)
    (hN : Nat.find h < N) : (List.range N).find? (fun j => decide (P j)) = some (Nat.find h) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [PlanCanList.find?_range_succ]
    rcases Nat.lt_or_ge (Nat.find h) N with hl | hl
    · rw [ih hl]; rfl
    · obtain rfl : Nat.find h = N := by omega
      have : (List.range (Nat.find h)).find? (fun j => decide (P j)) = none :=
        List.find?_eq_none.2 fun x hx => by
          simpa using Nat.find_min h (List.mem_range.1 hx)
      rw [this]; simp [Nat.find_spec h]

theorem find?_getD_eq {P : ℕ → Prop} [DecidablePred P] (h : ∃ n, P n) (N : ℕ)
    (hN : Nat.find h < N) : ((List.range N).find? (fun j => decide (P j))).getD N = Nat.find h := by
  rw [find?_range_eq h N hN]; rfl

/-! ## Generic `Grain` combinators -/

noncomputable section Combinators
universe U
variable {m : Bool} {ι : Type U} {b : Bench m ι} {S : ι → ℕ}
open Bench

theorem grain_sub {x y : ι → ℕ} (h : b.Grain S x) (g : b.Grain S y) :
    b.Grain S fun i => x i - y i :=
  ⟨PolyCan.wsub h.dry g.dry (h.small.mono fun _ => Nat.sub_le _ _), h.small.mono fun _ => Nat.sub_le _ _⟩

theorem grain_min {x y : ι → ℕ} (h : b.Grain S x) (g : b.Grain S y) :
    b.Grain S fun i => min (x i) (y i) :=
  (grain_sub h (grain_sub h g)).congr fun _ => Nat.sub_sub_eq_min _ _

theorem grain_lift {n x : ι → ℕ} (h : b.Grain S x) :
    (b.scan n).Grain (fun d => S d.i) fun d => x d.i :=
  Grain.transfer h (Instant.scan b n)

/-- Constant-base powers by repeated multiplication. -/
theorem powG (c : ℕ) (hc : 1 ≤ c) {e : ι → ℕ} (he : b.Grain S e) (heS : Small S e)
    (hp : Small b.size fun i => c ^ e i) : b.Grain S fun i => c ^ e i := by
  let x : ι → ℕ → T w := fun _ j => c ^ j
  have tok : (b.climbs e w x).Grain (fun d => S d.i) fun d => c ^ d.j :=
    ⟨Dry.token b e S x, (hp.reindex During.i).mono fun d => Nat.pow_le_pow_right hc d.hj.le⟩
  have step := tok.mul (Grain.wc c)
  exact ⟨cycleG he heS x ((Dry.wc 1).congr fun _ => (pow_zero c).symm)
    (step.dry.congr fun d => (pow_succ c d.j).symm), hp⟩

/-- Integer logarithm `Nat.log c x` as the count of `j < n` with `c^(j+1) ≤ x`. -/
theorem logG (c : ℕ) (hc : 2 ≤ c) {x n : ι → ℕ} (hx : b.Grain S x) (hn : b.Grain S n)
    (hnS : Small S n) (hp : Small b.size fun i => c ^ n i) (hlt : ∀ i, x i < c ^ (n i + 1)) :
    b.Grain S fun i => Nat.log c (x i) := by
  have j := chopG hn
  have hj1 := j.add (Grain.wc 1)
  have hj1S : Small (fun d : During n => S d.i) fun d => d.j + 1 :=
    (hnS.reindex During.i).mono fun d => d.hj
  have pw := powG c (by omega) hj1 hj1S
    ((hp.reindex During.i).mono fun d => Nat.pow_le_pow_right (by omega) d.hj)
  have pv := grain_sub (Grain.wc 1) (Grain.cmp (grain_lift (n := n) hx) pw)
  have h := count_grain hn hnS (fun i j => decide (c ^ (j+1) ≤ x i)) _ pv.dry
    (fun d => by simp only [decide_eq_true_eq]; split_ifs <;> omega)
  refine h.congr fun i => ?_
  have e : (fun j => decide (c ^ (j+1) ≤ x i)) = fun j => decide (j < Nat.log c (x i)) := by
    funext j
    rcases Nat.eq_zero_or_pos (x i) with h0 | h0
    · rw [h0]; simp; omega
    · have := Nat.le_log_iff_pow_le (b := c) (by omega) (x := j+1) (y := x i) (by omega)
      apply decide_eq_decide.2; omega
  rw [e, countP_lt]
  rcases Nat.eq_zero_or_pos (x i) with h0 | h0
  · rw [h0]; simp
  · have := Nat.log_lt_of_lt_pow (b := c) (by omega) (hlt i)
    omega

/-- Ceiling binary logarithm as the count of `j < n` with `2^j < x`. -/
theorem clogG {x n : ι → ℕ} (hx : b.Grain S x) (hn : b.Grain S n)
    (hnS : Small S n) (hp : Small b.size fun i => 2 ^ n i) (hle : ∀ i, x i ≤ 2 ^ n i) :
    b.Grain S fun i => Nat.clog 2 (x i) := by
  have j := chopG hn
  have hjS : Small (fun d : During n => S d.i) During.j :=
    (hnS.reindex During.i).mono fun d => d.hj.le
  have pw := powG 2 (by omega) j hjS
    ((hp.reindex During.i).mono fun d => Nat.pow_le_pow_right (by omega) d.hj.le)
  have pv := Grain.cmp pw (grain_lift (n := n) hx)
  have h := count_grain hn hnS (fun i j => decide (2 ^ j < x i)) _ pv.dry
    (fun d => by simp only [decide_eq_true_eq]; split_ifs <;> omega)
  refine h.congr fun i => ?_
  have e : (fun j => decide (2 ^ j < x i)) = fun j => decide (j < Nat.clog 2 (x i)) := by
    funext j
    exact decide_eq_decide.2 (Nat.lt_clog_iff_pow_lt (by omega)).symm
  rw [e, countP_lt]
  have := (Nat.clog_le_iff_le_pow (b := 2) (by omega)).2 (hle i)
  omega

/-- Integer square root as the count of `j < x` with `(j+1)^2 ≤ x`. -/
theorem sqrtG {x : ι → ℕ} (hx : b.Grain S x) (hxS : Small S x) :
    b.Grain S fun i => Nat.sqrt (x i) := by
  have j := chopG hx
  have hj1 := j.add (Grain.wc 1)
  have sq := hj1.mul hj1
  have pv := grain_sub (Grain.wc 1) (Grain.cmp (grain_lift (n := x) hx) sq)
  have h := count_grain hx hxS (fun i j => decide ((j+1)*(j+1) ≤ x i)) _ pv.dry
    (fun d => by simp only [decide_eq_true_eq]; split_ifs <;> omega)
  refine h.congr fun i => ?_
  have e : (fun j => decide ((j+1)*(j+1) ≤ x i)) = fun j => decide (j < Nat.sqrt (x i)) := by
    funext j
    exact decide_eq_decide.2 (Nat.le_sqrt.symm)
  rw [e, countP_lt]
  have := Nat.sqrt_le_self (x i)
  omega

/-- Sums over `j < n i` of a family derivable on the scan bench. -/
theorem sumG {n : ι → ℕ} (hn : b.Grain S n) (hnS : Small S n) (g : ι → ℕ → ℕ)
    (hg : (b.scan n).Dry (fun d => S d.i) w fun d => g d.i d.j)
    (hs : Small b.size fun i => ∑ j ∈ range (n i), g i j) :
    b.Grain S fun i => ∑ j ∈ range (n i), g i j := by
  let F : ι → ℕ → T w := fun i j => ∑ l ∈ range j, g i l
  let c := b.climbs n w F
  have isc : c.Instant (b.scan n) fun e => e := climbs_scan b n hn.small w F
  have tok : c.Grain (fun e => S e.i) fun e => F e.i e.j :=
    ⟨Dry.token b n S F, (hs.reindex During.i).mono fun e =>
      Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 e.hj.le)⟩
  have gc : c.Grain (fun e => S e.i) fun e => g e.i e.j :=
    ⟨Dry.transfer hg isc, (hs.reindex During.i).mono fun e =>
      Finset.single_le_sum (f := g e.i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 e.hj)⟩
  have step := tok.add gc
  exact ⟨cycleG hn hnS F ((Dry.wc 0).congr fun _ => by simp [F])
    (step.dry.congr fun e => by simp [F, sum_range_succ]), hs⟩

/-- Binomial coefficients by exact multiplicative updates
(after `LinearMiddleWidthPlanRAM.choose_ram`). -/
theorem chooseG {n r : ι → ℕ} (hn : b.Grain S n) (hr : b.Grain S r) (hrs : Small S r)
    (hp : Small b.size fun i => 2 ^ (n i)) :
    b.Grain S fun i => (n i).choose (r i) := by
  let v (i : ι) (j : ℕ) := (n i).choose j
  let env := b.climbs r w v
  have hc : env.Grain (fun i => S i.i) (fun i => v i.i i.j) :=
    ⟨Dry.token (t := w) b r S v, (hp.reindex During.i).mono (fun _ => Nat.choose_le_two_pow ..)⟩
  have htop := hn.transfer (Instant.climbs (t := w) b r v)
  have hi := strideG (t := w) hr v
  have hnext := (hc.mul (grain_sub htop hi)).div (hi.add (Grain.wc 1))
  have h := cycleG (t := w) hr hrs v ((Dry.wc 1).congr (by simp [v]))
    (hnext.dry.congr fun i => by
      change (n i.i).choose i.j * (n i.i - i.j) / (i.j + 1) = (n i.i).choose (i.j + 1)
      rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos _)])
  exact ⟨h, hp.mono (fun _ => Nat.choose_le_two_pow ..)⟩

end Combinators

/-! ## Arithmetic of the policy -/

section PolicyArith
open Policy

theorem log3_le (β : ℕ) : Nat.log 3 (2 ^ β) ≤ β :=
  (Nat.log_anti_left (by norm_num) (by norm_num)).trans (Nat.log_pow (by norm_num) β).le

theorem oddL_eq (β : ℕ) : oddL β = Nat.log 3 (2 ^ β) - (1 - Nat.log 3 (2 ^ β) % 2) := by
  unfold oddL; dsimp only; split_ifs <;> omega

theorem oddL_le (β : ℕ) : oddL β ≤ β := by
  have := log3_le β; rw [oddL_eq]; omega

theorem beta_lt (β : ℕ) : β < 2 * oddL β + 4 := by
  have h1 : 2 ^ β < 3 ^ (Nat.log 3 (2 ^ β) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : Nat.log 3 (2 ^ β) + 1 ≤ oddL β + 2 := by rw [oddL_eq]; omega
  have h3 : 3 ^ (Nat.log 3 (2 ^ β) + 1) ≤ 4 ^ (oddL β + 2) :=
    (Nat.pow_le_pow_right (by norm_num) h2).trans (Nat.pow_le_pow_left (by norm_num) _)
  have h4 : (4 : ℕ) ^ (oddL β + 2) = 2 ^ (2 * oddL β + 4) := by
    rw [show 2 * oddL β + 4 = 2 * (oddL β + 2) by ring, pow_mul]; norm_num
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 (h1.trans_le (h3.trans h4.le))

theorem blocks_eq (L : ℕ) : blocks L = Nat.sqrt L + (1 - Nat.sqrt L) := by
  unfold blocks; omega

theorem blocks_le (L : ℕ) : blocks L ≤ L + 1 := by
  have := Nat.sqrt_le_self L; unfold blocks; omega

theorem blocks_pos (L : ℕ) : 0 < blocks L := by unfold blocks; omega

theorem prefix_eq (L d i : ℕ) : prefixSize L d i = (i + 1) * (L / d) + min (i + 1) (L % d) := by
  unfold prefixSize blockSize
  rw [sum_add_distrib, sum_ite_lt_min, sum_const, card_range, smul_eq_mul]

theorem prefix_le (L d i : ℕ) (hi : i < d) : prefixSize L d i ≤ L := by
  rw [prefix_eq]
  have h1 : (i + 1) * (L / d) ≤ d * (L / d) := Nat.mul_le_mul_right _ hi
  have h2 := Nat.div_add_mod L d
  omega

theorem blockSize_le (L d i : ℕ) : blockSize L d i ≤ L + 1 := by
  have := Nat.div_le_self L d; unfold blockSize; split_ifs <;> omega

theorem bitsAt_le (β S : ℕ) : bitsAt β S ≤ 2 * β := by
  unfold bitsAt
  have h : 2 ^ (2 * β) * 8 ^ (2 * S) / 17 ^ (2 * S) ≤ 2 ^ (2 * β) := by
    apply Nat.div_le_of_le_mul
    rw [mul_comm (17 ^ (2 * S))]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
  exact (Nat.log_mono_right h).trans (Nat.log_pow (by norm_num) _).le

theorem bitsArg_le (β S : ℕ) : 2 ^ (2 * β) * 8 ^ (2 * S) / 17 ^ (2 * S) ≤ 2 ^ (2 * β) := by
  apply Nat.div_le_of_le_mul
  rw [mul_comm (17 ^ (2 * S))]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)

theorem capacity_le (β : ℕ) : capacity β ≤ (β + 1) * ((β + 1) * (2 * β)) := by
  unfold capacity
  have hL := oddL_le β
  have hD := blocks_le (oddL β)
  calc ∑ i ∈ range (blocks (oddL β)), blockSize (oddL β) (blocks (oddL β)) i * blockBits β i
      ≤ ∑ _i ∈ range (blocks (oddL β)), (β + 1) * (2 * β) := by
        apply sum_le_sum; intro i _
        exact Nat.mul_le_mul ((blockSize_le _ _ _).trans (by omega)) (bitsAt_le _ _)
    _ = blocks (oddL β) * ((β + 1) * (2 * β)) := by rw [sum_const, card_range, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end PolicyArith

/-! ## The policy on a bench

A *budget* `β` on a bench is a derivable word, polynomially small in the work measure,
whose power `2^β` fits in the word bound. Every policy quantity at budget `β` is then
derivable. -/

noncomputable section PolicyGrain
universe U
variable {m : Bool} {ι : Type U} {b : Bench m ι} {S : ι → ℕ}
open Bench Policy

structure Budget (b : Bench m ι) (S : ι → ℕ) (β : ι → ℕ) : Prop where
  grain : b.Grain S β
  small : Small S β
  pow : Small b.size fun i => 2 ^ β i

variable {β : ι → ℕ}

theorem Budget.lift (hB : Budget b S β) (n : ι → ℕ) :
    Budget (b.scan n) (fun d => S d.i) fun d => β d.i :=
  ⟨grain_lift hB.grain, hB.small.reindex During.i, hB.pow.reindex During.i⟩

theorem Budget.powc (hB : Budget b S β) (c : ℕ) : Small b.size fun i => 2 ^ (c * β i) :=
  (hB.pow.pow c).mono fun i => by rw [mul_comm, pow_mul]

theorem Budget.cpow (hB : Budget b S β) (c e : ℕ) (hce : c ≤ 2 ^ e) :
    Small b.size fun i => c ^ (β i) :=
  (hB.powc e).mono fun i => by
    rw [pow_mul]; exact Nat.pow_le_pow_left hce _

theorem Budget.twice (hB : Budget b S β) : b.Grain S fun i => 2 * β i :=
  (Grain.wc 2).mul hB.grain

theorem oddLG (hB : Budget b S β) : b.Grain S fun i => oddL (β i) := by
  have hx := Grain.twoPow hB.grain hB.small hB.pow
  have l := logG 3 (by norm_num) hx hB.grain hB.small (hB.cpow 3 2 (by norm_num))
    (fun i => (Nat.pow_le_pow_left (by norm_num : 2 ≤ 3) (β i)).trans_lt
      (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)))
  exact (grain_sub l (grain_sub (Grain.wc 1) (l.residue (Grain.wc 2)))).congr fun i =>
    (oddL_eq (β i)).symm

theorem oddL_small (hB : Budget b S β) : Small S fun i => oddL (β i) :=
  hB.small.mono fun _ => oddL_le _

theorem blocksG (hB : Budget b S β) : b.Grain S fun i => blocks (oddL (β i)) := by
  have s := sqrtG (oddLG hB) (oddL_small hB)
  exact (s.add (grain_sub (Grain.wc 1) s)).congr fun i => (blocks_eq _).symm

theorem blocks_small (hB : Budget b S β) : Small S fun i => blocks (oddL (β i)) :=
  (hB.small.add (Small.const _ 1)).mono fun i => (blocks_le _).trans (by have := oddL_le (β i); omega)

section Index
variable {j : ι → ℕ} (hB : Budget b S β) (hj : b.Grain S j)
include hB hj

theorem blockSizeG :
    b.Grain S fun i => blockSize (oddL (β i)) (blocks (oddL (β i))) (j i) :=
  ((oddLG hB).div (blocksG hB)).add (hj.cmp ((oddLG hB).residue (blocksG hB)))

theorem prefixG :
    b.Grain S fun i => prefixSize (oddL (β i)) (blocks (oddL (β i))) (j i) := by
  have j1 := hj.add (Grain.wc 1)
  exact ((j1.mul ((oddLG hB).div (blocksG hB))).add
    (grain_min j1 ((oddLG hB).residue (blocksG hB)))).congr fun i => (prefix_eq _ _ _).symm

end Index

theorem bitsAtG {s : ι → ℕ} (hB : Budget b S β) (hs : b.Grain S s) (hsβ : ∀ i, s i ≤ β i) :
    b.Grain S fun i => bitsAt (β i) (s i) := by
  have h2 := hB.twice
  have h2S : Small S fun i => 2 * β i := (Small.const S 2).mul hB.small
  have hA := Grain.twoPow h2 h2S (hB.powc 2)
  have hs2 : b.Grain S fun i => 2 * s i := (Grain.wc 2).mul hs
  have hs2S : Small S fun i => 2 * s i := h2S.mono fun i => by have := hsβ i; omega
  have hE := powG 8 (by norm_num) hs2 hs2S ((hB.cpow 64 6 (by norm_num)).mono
    fun i => by
      rw [pow_mul, show (8 : ℕ) ^ 2 = 64 by norm_num]; exact Nat.pow_le_pow_right (by norm_num) (hsβ i))
  have hF := powG 17 (by norm_num) hs2 hs2S ((hB.cpow 289 9 (by norm_num)).mono
    fun i => by
      rw [pow_mul, show (17 : ℕ) ^ 2 = 289 by norm_num]; exact Nat.pow_le_pow_right (by norm_num) (hsβ i))
  have hq := (hA.mul hE).div hF
  have l := logG 2 (by norm_num) hq h2 h2S (hB.powc 2)
    (fun i => (bitsArg_le (β i) (s i)).trans_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)))
  exact l

theorem blockBitsG {j : ι → ℕ} (hB : Budget b S β) (hj : b.Grain S j)
    (hjD : ∀ i, j i < blocks (oddL (β i))) : b.Grain S fun i => blockBits (β i) (j i) :=
  bitsAtG hB (prefixG hB hj) fun i => (prefix_le _ _ _ (hjD i)).trans (oddL_le _)

/-- The capacity `∑ n_i r_i` at budget `β`. -/
theorem capacityG (hB : Budget b S β) : b.Grain S fun i => capacity (β i) := by
  have hD := blocksG hB
  have hB' := hB.lift (fun i => blocks (oddL (β i)))
  have j := chopG hD
  have g := (blockSizeG hB' j).mul (blockBitsG hB' j fun d => d.hj)
  exact sumG hD (blocks_small hB) _ g.dry
    ((((hB.grain.small.add (Small.const _ 1)).pow 3).mul (Small.const _ 2)).mono fun i =>
      (capacity_le (β i)).trans (by
        have : (β i + 1) * ((β i + 1) * (2 * β i)) ≤ (β i + 1) * ((β i + 1) * (2 * (β i + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        refine this.trans (le_of_eq ?_); ring))

/-- **Feasibility test.** A word `pv` with `pv ≠ 0` exactly when the budget `β` is feasible
for the query exponent `z`. -/
theorem feasG {z : ι → ℕ} (hB : Budget b S β) (hz : b.Grain S z) :
    ∃ pv : ι → ℕ, b.Grain S pv ∧ ∀ i, (1 ≤ oddL (β i) ∧
      (∀ j < blocks (oddL (β i)), 1 ≤ blockBits (β i) j) ∧
      2 * oddL (β i) + 2 * z i + 2 ≤ capacity (β i)) ↔ pv i ≠ 0 := by
  have hL := oddLG hB
  have hD := blocksG hB
  have f1 := (Grain.wc 0).cmp hL
  have hB' := hB.lift (fun i => blocks (oddL (β i)))
  have j := chopG hD
  have zb := (blockBitsG hB' j fun d => d.hj).cmp (Grain.wc 1)
  have cnt := count_grain hD (blocks_small hB) (fun i j => decide (blockBits (β i) j = 0)) _ zb.dry
    (fun d => by simp only [decide_eq_true_eq]; split_ifs <;> omega)
  have f2 := cnt.cmp (Grain.wc 1)
  have thr := (((Grain.wc 2).mul hL).add ((Grain.wc 2).mul hz)).add (Grain.wc 2)
  have f3 := grain_sub (Grain.wc 1) ((capacityG hB).cmp thr)
  refine ⟨_, (f1.mul f2).mul f3, fun i => ?_⟩
  have e2 : (∀ j < blocks (oddL (β i)), 1 ≤ blockBits (β i) j) ↔
      (List.range (blocks (oddL (β i)))).countP (fun j => decide (blockBits (β i) j = 0)) = 0 := by
    rw [List.countP_eq_zero]
    simp only [List.mem_range, decide_eq_true_eq]
    exact ⟨fun h j hj => by have := h j hj; omega, fun h j hj => by have := h j hj; omega⟩
  rw [e2]
  simp only [mul_ne_zero_iff]
  split_ifs <;> omega

end PolicyGrain

/-! ## Linear bounds on the budget and the label width

These are non-effective: they combine `WidthPlan.eventually_f_pos` with the maximum over
the finitely many small widths. The constants only enter the program as literals. -/

section Linear
open WidthPlan Filter

theorem lin_of_eventually (g : ℕ → ℕ) (c : ℕ) (h : ∀ᶠ k in atTop, g k ≤ c * (k + 1)) :
    ∃ C, ∀ k, g k ≤ C * (k + 1) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨c + ∑ j ∈ range N, g j, fun k => ?_⟩
  rcases Nat.lt_or_ge k N with hk | hk
  · have h1 : g k ≤ ∑ j ∈ range N, g j :=
      single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (mem_range.2 hk)
    have h2 : c + ∑ j ∈ range N, g j ≤ (c + ∑ j ∈ range N, g j) * (k + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  · exact (hN k hk).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

theorem fold_bounds (k : ℕ) (hf : 0 < WidthPlan.f k) :
    WidthPlan.reserve k + WidthPlan.labelBits k < k ∧ 2 * (WidthPlan.m k + WidthPlan.a k) ≤ k := by
  have h1 := f_pos_imp k hf
  have h2 : 2 * (WidthPlan.m k + WidthPlan.a k) ≤ k - (WidthPlan.reserve k + WidthPlan.labelBits k) := by
    unfold WidthPlan.f at hf
    exact (Nat.div_pos_iff.1 hf).2
  exact ⟨h1, by omega⟩

theorem L_le_a (k : ℕ) : Policy.L k ≤ WidthPlan.a k + 1 := by
  unfold WidthPlan.a Shape.auxDim; rw [shape_L]; omega

theorem beta_lin : ∃ C, ∀ k, Policy.beta k < C * (k + 1) := by
  obtain ⟨C, hC⟩ := lin_of_eventually (fun k => Policy.beta k + 1) 7 (by
    filter_upwards [eventually_f_pos] with k hf
    have h1 := (fold_bounds k hf).2
    have h2 := L_le_a k
    have h3 := beta_lt (Policy.beta k)
    change Policy.beta k < 2 * Policy.L k + 4 at h3
    omega)
  exact ⟨C, fun k => by have := hC k; omega⟩

theorem labelBits_lin : ∃ C, ∀ k, WidthPlan.labelBits k ≤ C * (k + 1) :=
  lin_of_eventually WidthPlan.labelBits 1 (by
    filter_upwards [eventually_f_pos] with k hf
    have := (fold_bounds k hf).1
    omega)

end Linear

/-! ## The parameter tuple -/

noncomputable section Params
open Policy (beta L d)

/-- The block of position `p`, as the bounded search the RAM runs (`d k` past the end). -/
def blkN (k p : ℕ) : ℕ :=
  ((List.range (d k)).find? fun i => decide (p < Policy.prefixSize (L k) (d k) i)).getD (d k)

theorem blkN_eq (k : ℕ) (p : Fin (L k)) : blkN k p = WidthPlan.blk k p :=
  find?_getD_eq (WidthPlan.exists_block k p) (d k) (WidthPlan.blk_lt k p)

theorem blkN_lt (k p : ℕ) (hp : p < L k) : blkN k p < d k := by
  rw [blkN_eq k ⟨p, hp⟩]; exact WidthPlan.blk_lt k _

/-- Alphabet bits of position `p` (the tape entry). -/
def rN (k p : ℕ) : ℕ := Policy.blockBits (beta k) (blkN k p)

theorem rN_eq (k : ℕ) (p : Fin (L k)) : rN k p = (WidthPlan.shape k).r p := by
  unfold rN; rw [blkN_eq]; rfl

theorem labelBits_eq (k : ℕ) : WidthPlan.labelBits k = ∑ p ∈ range (L k), rN k p := by
  unfold WidthPlan.labelBits Shape.labelBits
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun p _ => (rN_eq k p).symm

theorem a_eq (k : ℕ) :
    WidthPlan.a k = ∑ p ∈ range (L k), (2 ^ rN k p - 1) + (L k - 1) := by
  unfold WidthPlan.a Shape.auxDim Shape.outTotal
  rw [← Fin.sum_univ_eq_sum_range (fun p => 2 ^ rN k p - 1)]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by rw [rN_eq k p]

theorem rN_le (k p : ℕ) : rN k p ≤ 2 * beta k := bitsAt_le _ _

abbrev Scal1 : Ty := p w (p w w)
abbrev Tapes : Ty := p (Ty.a w) (p (Ty.a w) (p (Ty.a w) (p (Ty.a w) (Ty.a w))))
abbrev Scal2 : Ty :=
  p w (p w (p w (p w (p w (p w (p w (p w (p w (p w (p w (p w (p w (p w w)))))))))))))
/-- The output type: `(β, L, d)`, five tapes, fifteen words. -/
abbrev Out : Ty := p Scal1 (p Tapes Scal2)

open WidthPlan in
/-- **The encoded parameters of width `k`.**
* `(beta k, L k, d k)`;
* tapes of length `d k`: `blockSize`, `prefixSize`, `blockBits` per block;
  tapes of length `L k`: `blk` and `r` per position;
* `(u, z, m, t, labelBits, a, W, R, reserve, slots, f, low, tail, groups, e)`. -/
def params (k : ℕ) : Out.T :=
  ((beta k, L k, d k),
    (Tape.tab (d k) (Policy.blockSize (L k) (d k)), Tape.tab (d k) (Policy.prefixSize (L k) (d k)),
      Tape.tab (d k) (Policy.bits k), Tape.tab (L k) (blkN k), Tape.tab (L k) (rN k)),
    (Policy.u k, Policy.z k, WidthPlan.m k, t k, labelBits k, WidthPlan.a k, W k, R k, reserve k,
      slots k, WidthPlan.f k, low k, tail k, groups k, e k))

/-- The bench: input word `k`, word bound `2^k`. -/
abbrev env : Bench false ℕ := ⟨fun k => 2 ^ k, w, id⟩

theorem pow_lin (C : ℕ) : Small (fun k : ℕ => 2 ^ k) fun k => 2 ^ (C * (k + 1)) :=
  ⟨2 * C, fun k => by
    show 2 ^ (C * (k + 1)) ≤ (2 ^ k + 2) ^ (2 * C)
    rw [mul_comm C, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by rw [pow_succ]; nlinarith [Nat.one_le_two_pow (n := k)]) _⟩

theorem u_le (k : ℕ) : Policy.u k ≤ k := by
  have := Nat.log_lt_of_lt_pow (b := 2) (by omega) (Nat.lt_two_pow_self (n := k + 1))
  unfold Policy.u; omega

theorem two_pow_z_le (k : ℕ) : 2 ^ Policy.z k ≤ k + 1 :=
  (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)).trans
    (Nat.pow_log_le_self 2 (by omega))

open Bench in
theorem dry : env.Dry id Out params := by
  have hw : Small env.size id := (Small.self _).mono fun i => Nat.lt_two_pow_self.le
  have hk : env.Grain id id := ⟨PolyCan.id, hw⟩
  have hk1 := hk.add (Grain.wc 1)
  -- the query count
  have hu : env.Grain id Policy.u :=
    logG 2 le_rfl hk1 hk (Small.self id) (Small.self _) fun k => Nat.lt_two_pow_self
  have hz : env.Grain id Policy.z := hu.div (Grain.wc 3)
  have hzS : Small id Policy.z := (Small.self id).mono fun k => (Nat.div_le_self _ _).trans (u_le k)
  have hzP : Small env.size fun k => 2 ^ Policy.z k :=
    (hw.add (Small.const _ 1)).mono two_pow_z_le
  have hm : env.Grain id WidthPlan.m := (Grain.twoPow hz hzS hzP).add (Grain.wc 1)
  have hmle : ∀ k, WidthPlan.m k ≤ k + 2 := fun k => by
    have := two_pow_z_le k; unfold WidthPlan.m Policy.m; omega
  have ht : env.Grain id WidthPlan.t := (hm.add (Grain.wc 1)).div (Grain.wc 2)
  have h2t := (Grain.wc 2).mul ht
  have h2tle : ∀ k, 2 * WidthPlan.t k ≤ k + 3 := fun k => by
    have := hmle k; unfold WidthPlan.t; omega
  have h2tS : Small id fun k => 2 * WidthPlan.t k :=
    ((Small.self id).add (Small.const _ 3)).mono h2tle
  have htS : Small id WidthPlan.t := h2tS.mono fun k => by omega
  have h2tP : Small env.size fun k => 2 ^ (2 * WidthPlan.t k) :=
    (pow_lin 3).mono fun k => Nat.pow_le_pow_right (by norm_num) (by have := h2tle k; omega)
  have hR : env.Grain id WidthPlan.R := chooseG h2t ht htS h2tP
  have hres : env.Grain id WidthPlan.reserve :=
    clogG hR h2t h2tS h2tP fun k => Nat.choose_le_two_pow _ _
  have hresle : ∀ k, WidthPlan.reserve k ≤ 2 * WidthPlan.t k := fun k =>
    (Nat.clog_le_iff_le_pow (by norm_num)).2 (Nat.choose_le_two_pow _ _)
  have hslots : env.Grain id WidthPlan.slots := Grain.twoPow hres (h2tS.mono hresle)
    (h2tP.mono fun k => Nat.pow_le_pow_right (by norm_num) (hresle k))
  -- the budget search
  obtain ⟨C0, hC0⟩ := beta_lin
  have hnb : env.Grain id fun k => C0 * (k + 1) := (Grain.wc C0).mul hk1
  have hnbS : Small id fun k => C0 * (k + 1) := (Small.const id C0).mul ((Small.self id).add (Small.const _ 1))
  have hnbP := pow_lin C0
  have hBs : Budget (env.scan fun k => C0 * (k + 1)) (fun e => id e.i) During.j :=
    ⟨chopG hnb, (hnbS.reindex During.i).mono fun e => e.hj.le,
      (hnbP.reindex During.i).mono fun e => Nat.pow_le_pow_right (by norm_num) e.hj.le⟩
  obtain ⟨pv, hpv, hiff⟩ := feasG hBs (grain_lift (n := fun k => C0 * (k + 1)) hz)
  have hbeta : env.Grain id beta :=
    (findD_grain hnb hnbS (fun k j => decide (Policy.Feasible k j)) pv hpv.dry
      (fun e => by rw [decide_eq_true_iff]; exact hiff e)).congr fun k =>
      find?_getD_eq (Policy.feasible_exists k) _ (hC0 k)
  have hB : Budget env id beta :=
    ⟨hbeta, hnbS.mono fun k => (hC0 k).le,
      hnbP.mono fun k => Nat.pow_le_pow_right (by norm_num) (hC0 k).le⟩
  have hL : env.Grain id L := oddLG hB
  have hLS : Small id L := oddL_small hB
  have hd : env.Grain id d := blocksG hB
  have hdS : Small id d := blocks_small hB
  -- tapes over blocks
  have hBd := hB.lift d
  have jd := chopG hd
  have T1 := arrayG (t := w) hd hdS (fun k i => Policy.blockSize (L k) (d k) i) (blockSizeG hBd jd).dry
  have T2 := arrayG (t := w) hd hdS (fun k i => Policy.prefixSize (L k) (d k) i) (prefixG hBd jd).dry
  have T3 := arrayG (t := w) hd hdS (fun k i => Policy.bits k i) (blockBitsG hBd jd fun e => e.hj).dry
  -- tapes over positions
  have hBL := hB.lift L
  have jL := chopG hL
  have hdL : (env.scan L).Grain (fun e => id e.i) fun e => d e.i := grain_lift hd
  have hdLS : Small (fun e : During L => id e.i) fun e => d e.i := hdS.reindex During.i
  have hBLd := hBL.lift fun e => d e.i
  have pv' := (grain_lift (n := fun e : During L => d e.i) jL).cmp (prefixG hBLd (chopG hdL))
  have hblk : (env.scan L).Grain (fun e => id e.i) fun e => blkN e.i e.j :=
    findD_grain hdL hdLS (fun e i => decide (e.j < Policy.prefixSize (L e.i) (d e.i) i)) _ pv'.dry
      (fun f => by simp only [Policy.L, Policy.d]; split_ifs with h <;> simp [h])
  have T4 := arrayG (t := w) hL hLS blkN hblk.dry
  have hr : (env.scan L).Grain (fun e => id e.i) fun e => rN e.i e.j :=
    blockBitsG hBL hblk fun e => blkN_lt e.i e.j e.hj
  have T5 := arrayG (t := w) hL hLS rN hr.dry
  -- label width and auxiliary dimension
  have hlb : env.Grain id WidthPlan.labelBits :=
    (sumG hL hLS rN hr.dry ((hB.grain.small.mul ((Small.const _ 2).mul hB.grain.small)).mono
      fun k => by
        refine (sum_le_sum fun p _ => rN_le k p).trans ?_
        rw [sum_const, card_range, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (oddL_le _))).congr fun k => (labelBits_eq k).symm
  have hrS : Small (fun e : During L => id e.i) fun e => rN e.i e.j :=
    ((Small.const _ 2).mul (hB.small.reindex During.i)).mono fun e => rN_le _ _
  have h2r := Grain.twoPow hr hrS ((hBL.powc 2).mono fun e =>
    Nat.pow_le_pow_right (by norm_num) (rN_le _ _))
  have ha : env.Grain id WidthPlan.a :=
    ((sumG hL hLS (fun k p => 2 ^ rN k p - 1) (grain_sub h2r (Grain.wc 1)).dry
      ((hB.grain.small.mul (hB.powc 2)).mono fun k => by
        refine (sum_le_sum fun p _ => (Nat.sub_le _ _).trans
          (Nat.pow_le_pow_right (by norm_num) (rN_le k p))).trans ?_
        rw [sum_const, card_range, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (oddL_le _))).add (grain_sub hL (Grain.wc 1))).congr
      fun k => (a_eq k).symm
  obtain ⟨C1, hC1⟩ := labelBits_lin
  have hW : env.Grain id WidthPlan.W := Grain.twoPow hlb
    (((Small.const id C1).mul ((Small.self id).add (Small.const _ 1))).mono hC1)
    ((pow_lin C1).mono fun k => Nat.pow_le_pow_right (by norm_num) (hC1 k))
  -- the fold
  have hma := hm.add ha
  have hf : env.Grain id WidthPlan.f := (grain_sub hk (hres.add hlb)).div ((Grain.wc 2).mul hma)
  have hlow : env.Grain id WidthPlan.low := ((Grain.wc 2).mul hma).mul hf
  have htail : env.Grain id WidthPlan.tail := grain_sub hk hlow
  have hgS : Small id fun k => WidthPlan.tail k - (WidthPlan.reserve k + WidthPlan.labelBits k) :=
    (Small.self id).mono fun k => (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have hgroups : env.Grain id WidthPlan.groups := Grain.twoPow (grain_sub htail (hres.add hlb)) hgS
    ((Small.self _).mono fun k => Nat.pow_le_pow_right (by norm_num)
      ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
  have he : env.Grain id WidthPlan.e := hma.mul hf
  exact (hbeta.dry.pair (hL.dry.pair hd.dry)).pair ((T1.pair (T2.pair (T3.pair (T4.pair T5)))).pair
    (hu.dry.pair (hz.dry.pair (hm.dry.pair (ht.dry.pair (hlb.dry.pair (ha.dry.pair (hW.dry.pair (hR.dry.pair (hres.dry.pair (hslots.dry.pair (hf.dry.pair (hlow.dry.pair (htail.dry.pair (hgroups.dry.pair (he.dry))))))))))))))))

/-! ## The program and the read-back lemmas -/

/-- **One fixed RAM program computes the whole parameter tuple from the width `k`**, with
work polynomial in `k` and words polynomial in `2^k`. -/
theorem program : ∃ (prog : Prog false w Out) (C D : ℕ), ∀ k : ℕ,
    (run prog k).OK (params k) (C * ((k + 2) ^ D + 1)) ((2 ^ k + 2) ^ D) := by
  obtain ⟨e, he⟩ := dry
  obtain ⟨prog, C, d', h⟩ := he.unfold_bound
  refine ⟨prog, C, e + d', fun k => (h k).mono ?_ ?_⟩
  · exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) (by omega)) _)
  · exact Nat.pow_le_pow_right (by omega) (by omega)

/-- The parameter program. -/
def plan : Prog false w Out := program.choose
def workConst : ℕ := program.choose_spec.choose
def degree : ℕ := program.choose_spec.choose_spec.choose

theorem plan_ok (k : ℕ) :
    (run plan k).OK (params k) (workConst * ((k + 2) ^ degree + 1)) ((2 ^ k + 2) ^ degree) :=
  program.choose_spec.choose_spec.choose_spec k

/-- The same program as a `Can` over the width bench (work measure `k`, word bound `2^k`),
for composition with later planner stages. -/
theorem params_can : ∃ D, Can false (fun k : ℕ => 2 ^ k) w Out (fun k => k) params
    fun k => (k + 2) ^ D := dry

@[simp] theorem params_beta (k : ℕ) : (params k).1.1 = beta k := rfl
@[simp] theorem params_L (k : ℕ) : (params k).1.2.1 = L k := rfl
@[simp] theorem params_d (k : ℕ) : (params k).1.2.2 = d k := rfl
theorem params_sizes (k : ℕ) : (params k).2.1.1 = Tape.tab (d k) (Policy.blockSize (L k) (d k)) := rfl
theorem params_prefix (k : ℕ) : (params k).2.1.2.1 = Tape.tab (d k) (Policy.prefixSize (L k) (d k)) := rfl
theorem params_bits (k : ℕ) : (params k).2.1.2.2.1 = Tape.tab (d k) (Policy.bits k) := rfl
theorem params_blk (k : ℕ) : (params k).2.1.2.2.2.1 = Tape.tab (L k) (blkN k) := rfl
theorem params_r (k : ℕ) : (params k).2.1.2.2.2.2 = Tape.tab (L k) (rN k) := rfl
@[simp] theorem params_u (k : ℕ) : (params k).2.2.1 = Policy.u k := rfl
@[simp] theorem params_z (k : ℕ) : (params k).2.2.2.1 = Policy.z k := rfl
@[simp] theorem params_m (k : ℕ) : (params k).2.2.2.2.1 = WidthPlan.m k := rfl
@[simp] theorem params_t (k : ℕ) : (params k).2.2.2.2.2.1 = WidthPlan.t k := rfl
@[simp] theorem params_labelBits (k : ℕ) : (params k).2.2.2.2.2.2.1 = WidthPlan.labelBits k := rfl
@[simp] theorem params_a (k : ℕ) : (params k).2.2.2.2.2.2.2.1 = WidthPlan.a k := rfl
@[simp] theorem params_W (k : ℕ) : (params k).2.2.2.2.2.2.2.2.1 = WidthPlan.W k := rfl
@[simp] theorem params_R (k : ℕ) : (params k).2.2.2.2.2.2.2.2.2.1 = WidthPlan.R k := rfl
@[simp] theorem params_reserve (k : ℕ) : (params k).2.2.2.2.2.2.2.2.2.2.1 = WidthPlan.reserve k := rfl
@[simp] theorem params_slots (k : ℕ) : (params k).2.2.2.2.2.2.2.2.2.2.2.1 = WidthPlan.slots k := rfl
@[simp] theorem params_f (k : ℕ) : (params k).2.2.2.2.2.2.2.2.2.2.2.2.1 = WidthPlan.f k := rfl
@[simp] theorem params_low (k : ℕ) : (params k).2.2.2.2.2.2.2.2.2.2.2.2.2.1 = WidthPlan.low k := rfl
@[simp] theorem params_tail (k : ℕ) : (params k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = WidthPlan.tail k := rfl
@[simp] theorem params_groups (k : ℕ) : (params k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = WidthPlan.groups k := rfl
@[simp] theorem params_e (k : ℕ) : (params k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 = WidthPlan.e k := rfl

@[simp] theorem sizes_len (k : ℕ) : (params k).2.1.1.len = d k := rfl
@[simp] theorem prefix_len (k : ℕ) : (params k).2.1.2.1.len = d k := rfl
@[simp] theorem bits_len (k : ℕ) : (params k).2.1.2.2.1.len = d k := rfl
@[simp] theorem blk_len (k : ℕ) : (params k).2.1.2.2.2.1.len = L k := rfl
@[simp] theorem r_len (k : ℕ) : (params k).2.1.2.2.2.2.len = L k := rfl

theorem sizes_look (k i : ℕ) (hi : i < d k) :
    (params k).2.1.1.look i 0 = Policy.blockSize (L k) (d k) i := by
  simp only [params_sizes, Tape.look_tab, hi, ↓reduceIte]

theorem prefix_look (k i : ℕ) (hi : i < d k) :
    (params k).2.1.2.1.look i 0 = Policy.prefixSize (L k) (d k) i := by
  simp only [params_prefix, Tape.look_tab, hi, ↓reduceIte]

theorem bits_look (k i : ℕ) (hi : i < d k) :
    (params k).2.1.2.2.1.look i 0 = Policy.blockBits (beta k) i := by
  simp only [params_bits, Tape.look_tab, hi, ↓reduceIte]; rfl

theorem blk_look (k : ℕ) (p : Fin (L k)) :
    (params k).2.1.2.2.2.1.look p 0 = WidthPlan.blk k p := by
  simp only [params_blk, Tape.look_tab, p.2, ↓reduceIte, blkN_eq]

theorem r_look (k : ℕ) (p : Fin (L k)) :
    (params k).2.1.2.2.2.2.look p 0 = (WidthPlan.shape k).r p := by
  simp only [params_r, Tape.look_tab, p.2, ↓reduceIte, rN_eq]

end Params

end Multiscale.PlanCanParams


