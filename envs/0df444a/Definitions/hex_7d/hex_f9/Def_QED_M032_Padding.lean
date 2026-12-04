-- Prove2me | Definitions.hex_7d.hex_f9.Def_QED_M032_Padding
-- name    : QED_M032_Padding
-- status  : Definition
-- author  : @nirsi_math
-- created : 2026-12-03T19:16:53.612521+00:00
-- url     : https://prove2.me/theorems/7df974ba-9204-5199-aeac-3ca6248da584
-- title:
--   QED-M032: padded thin-product instances and sequential composition
-- statement:
--   **The padded form of a thin-product instance and a calling convention for sequential composition.**
--
--   The pruned five-term recursion of Theorem 5.1 works on an inner dimension that is a power of four, so the first step of the algorithm pads $D$ to $4^m$ with $4^{m-1}<D\le 4^m$.  This definition records that padding step and the interface used to compose two word-RAM programs.
--
--   * `PadInst ε K` is a thin-product instance whose inner dimension is a power of four, `D = 4^m`, with dimension bound $1\le D\le 4N^\varepsilon$ (the bound produced by padding) and requested pairs satisfying $|W|\le 2N^2/\sqrt D$ (again the padded form of $|W|\le N^2/\sqrt D$).  Its matrices obey $|X_{ik}|,|Y_{kj}|\le N^K$.
--   * `PadInst.enc`, `PadInst.prod` and `PadProd` are the encoding, the entry formula $(XY)_{ij}=\sum_k X_{ik}Y_{kj}$ and the word problem, laid out exactly as for `ThinInst` and `ThinProd`.
--   * `padDim D = 4^{\mathrm{padLevel}(D)}` and `padInst x` pad $X$ by zero columns and $Y$ by zero rows up to `padDim x.D`.
--   * `padInst_prod` proves that padding does not change any requested entry: $(\mathrm{padInst}\,x).\mathrm{prod}\,i\,j = x.\mathrm{prod}\,i\,j$.
--   * `padDim_ge`, `padDim_le_four_mul` and `padLevel_padDim` give $D\le\mathrm{padDim}\,D\le 4D$ and show that padding preserves the pad level.  Consequently `leafOps`, `encodingOps` and `setupOps` are invariant under $D\mapsto\mathrm{padDim}\,D$; this is what makes the operation profile of the padded instance equal to that of the original one.
--   * `ReadyInput wc w inp s` is the calling convention for starting a program on an input already placed in memory: the program counter is $0$, register $0$ holds $|inp|$, cells $0,\dots,|inp|-1$ contain the input words, every input word fits in $w$ bits, and $w$ is admissible for the register bound `wc`.  All other registers and memory cells are arbitrary, so the program must initialize its own state.
--   * `WFProgNoHalt` says that every jump target is internal and that no instruction is `halt`, so a well-formed program falls through its end into a continuation.
--   * `RunsThrough prog w s t out` says that the program reaches its end after exactly $t$ steps, for the first time, and leaves `out` in cells $0,\dots,R_0-1$.
--
--   The file contains no axioms: the padding lemmas and the entry invariance are proved.
-- source:
--   Tomar, Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?, Version 4, 27 October 2026, hexagon:2611.00388v1, Section 5, proof of Theorem 5.1, pp. 14-16: the padding of the inner dimension to a power of four and the sequential composition of the padding pass with the pruned five-term recursion.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Definitions.hex_43.hex_df.Def_QED_M032_Offline
import Definitions.hex_a4.hex_9f.Def_QED_M032_OfflineConstruction
import Definitions.hex_2d.hex_ce.Def_QED_M032_Linker
import Definitions.hex_5c.hex_f2.Def_QED_M032_Recursion

/-!
# QED-M032: the padded form of a thin-product instance

The pruned five-term recursion of Theorem 5.1 of Tomar, *Which Fine-Grained Lower Bounds Survive
the Refutation of 3SUM and APSP?* (Version 4, 27 October 2026, hexagon:2611.00388v1), Section 5,
works on an inner dimension that is a power of four.  The paper pads `D` to `4^m` with
`4^(m-1) < D ≤ 4^m` and then writes `D = 4^m`; the padding is the first step of the algorithm and
is independent of the recursion itself.

This file records

* `PadInst`, the type of a thin-product instance whose inner dimension is a power of four, with the
  weaker bound `D ≤ 4 N^ε` that padding produces;
* `PadProd`, its word problem, with the same encoding and correctness as `ThinProd`;
* `padInst`, the padding map `D ↦ padDim D` that inserts zero columns and rows;
* `padInst_prod`, the fact that padding with zeros does not change any requested entry;
* the invariance of the operation profile under `D ↦ padDim D` (all three phase counts depend on
  `D` only through `padLevel D`, which is unchanged by padding);
* `ReadyInput`, the calling convention used to place a program after another one: the input occupies
  the first `|inp|` cells, the program counter is `0`, register `0` holds the length, registers
  `2, …, R-1` are zero, and the cells beyond the input are arbitrary.
-/

namespace OpenProblems.QEDM032

noncomputable section

/-- A thin-product instance whose inner dimension is a power of four.  The bound on `D` is the one
produced by padding, `D ≤ 4 N^ε`, rather than the original `D ≤ N^ε`. -/
structure PadInst (ε : ℝ) (K : ℕ) where
  N : ℕ
  D : ℕ
  X : ℕ → ℕ → ℤ
  Y : ℕ → ℕ → ℤ
  pairs : List (ℕ × ℕ)
  hD : 1 ≤ D ∧ (D : ℝ) ≤ 4 * (N : ℝ) ^ ε
  hD4 : ∃ m : ℕ, D = 4 ^ m
  hX : ∀ i k : ℕ, i < N → k < D → |X i k| ≤ (N : ℤ) ^ K
  hY : ∀ k j : ℕ, k < D → j < N → |Y k j| ≤ (N : ℤ) ^ K
  hP : (∀ p ∈ pairs, p.1 < N ∧ p.2 < N) ∧
    (pairs.length : ℝ) ≤ 2 * (N : ℝ) ^ 2 / Real.sqrt D

/-- Encoding of a padded instance: the same layout as `ThinInst.enc`. -/
def PadInst.enc {ε : ℝ} {K : ℕ} (x : PadInst ε K) : List ℕ :=
  [x.N, x.D, x.pairs.length] ++
    (List.range (x.N * x.D)).map (fun t => wrInt (x.X (t / x.D) (t % x.D))) ++
    (List.range (x.D * x.N)).map (fun t => wrInt (x.Y (t / x.N) (t % x.N))) ++
    wrPairs x.pairs

/-- The entry `(XY)_{ij}` of a padded instance. -/
def PadInst.prod {ε : ℝ} {K : ℕ} (x : PadInst ε K) (i j : ℕ) : ℤ :=
  ∑ k ∈ Finset.range x.D, x.X i k * x.Y k j

/-- The thin-product problem on padded instances. -/
def PadProd (ε : ℝ) (K : ℕ) : WRProblem where
  Inst := PadInst ε K
  enc := fun (x : PadInst ε K) => x.enc
  Correct := fun (x : PadInst ε K) (out : List ℕ) =>
    out = x.pairs.map (fun p => wrInt (x.prod p.1 p.2))

/-! ## Padding -/

/-- `padDim D = 4^(padLevel D)` is at least `D` and at most `4 D`. -/
theorem padDim_pos (D : ℕ) : 1 ≤ padDim D := by
  unfold padDim
  have : 0 < 4 ^ padLevel D := pow_pos (by norm_num) _
  omega

theorem padDim_ge (D : ℕ) : D ≤ padDim D := by
  unfold padDim padLevel
  by_cases h : D ≤ 1
  · rw [if_pos h]
    have : (1 : ℕ) ≤ 4 ^ 1 := by norm_num
    omega
  · rw [if_neg h]
    have hlt : D - 1 < 4 ^ (Nat.log 4 (D - 1) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (D - 1)
    omega

theorem padDim_le_four_mul (D : ℕ) (hD : 1 ≤ D) : padDim D ≤ 4 * D := by
  unfold padDim padLevel
  by_cases h : D ≤ 1
  · rw [if_pos h]
    omega
  · rw [if_neg h]
    have hle : 4 ^ Nat.log 4 (D - 1) ≤ D - 1 := Nat.pow_log_le_self 4 (by omega)
    have hpow : 4 ^ (Nat.log 4 (D - 1) + 1) = 4 * 4 ^ Nat.log 4 (D - 1) := by
      rw [pow_succ']
    omega

theorem log_four_pow_sub_one (m : ℕ) (hm : 1 ≤ m) : Nat.log 4 (4 ^ m - 1) = m - 1 := by
  have h : 4 ^ (m - 1) * 4 = 4 ^ m := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  have hpow : 0 < 4 ^ (m - 1) := pow_pos (by norm_num) _
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · omega
  · have hpos : 0 < 4 ^ m := pow_pos (by norm_num) m
    omega

/-- Padding does not change the pad level. -/
theorem padLevel_padDim (D : ℕ) (hD : 1 ≤ D) : padLevel (padDim D) = padLevel D := by
  unfold padDim padLevel
  by_cases h : D ≤ 1
  · have hD1 : D = 1 := by omega
    subst hD1
    norm_num [padLevel]
  · rw [if_neg h]
    have hm : 1 ≤ Nat.log 4 (D - 1) + 1 := by omega
    have hgt : 1 < 4 ^ (Nat.log 4 (D - 1) + 1) := by
      have hpos : 0 < 4 ^ (Nat.log 4 (D - 1) + 1) := pow_pos (by norm_num) _
      have h4 : 4 ≤ 4 ^ (Nat.log 4 (D - 1) + 1) := by
        calc 4 = 4 ^ 1 := by norm_num
          _ ≤ 4 ^ (Nat.log 4 (D - 1) + 1) :=
              Nat.pow_le_pow_right (by norm_num) hm
      omega
    rw [if_neg (by omega), log_four_pow_sub_one _ hm]
    omega

/-- Pad the inner dimension of a thin instance to a power of four by inserting zero columns of
`X` and zero rows of `Y`. -/
def padInst {ε : ℝ} {K : ℕ} (x : ThinInst ε K) : PadInst ε K where
  N := x.N
  D := padDim x.D
  X := fun i k => if k < x.D then x.X i k else 0
  Y := fun k j => if k < x.D then x.Y k j else 0
  pairs := x.pairs
  hD := by
    refine ⟨padDim_pos x.D, ?_⟩
    have hx : (x.D : ℝ) ≤ (x.N : ℝ) ^ ε := x.hD.2
    have hcast : ((padDim x.D : ℕ) : ℝ) ≤ 4 * (x.D : ℝ) := by
      exact_mod_cast padDim_le_four_mul x.D x.hD.1
    nlinarith [hcast, hx]
  hD4 := ⟨padLevel x.D, rfl⟩
  hX := by
    intro i k hi hk
    by_cases hkx : k < x.D
    · simp only [if_pos hkx]
      exact x.hX i k hi hkx
    · simp only [if_neg hkx, abs_zero]
      exact pow_nonneg (by positivity) K
  hY := by
    intro k j hk hj
    by_cases hkx : k < x.D
    · simp only [if_pos hkx]
      exact x.hY k j hkx hj
    · simp only [if_neg hkx, abs_zero]
      exact pow_nonneg (by positivity) K
  hP := by
    refine ⟨x.hP.1, ?_⟩
    have hDpos : (0 : ℝ) < (x.D : ℝ) := by exact_mod_cast x.hD.1
    have hle : (x.D : ℝ) ≤ (padDim x.D : ℝ) := by exact_mod_cast padDim_ge x.D
    have hsqrt : Real.sqrt (x.D : ℝ) ≤ Real.sqrt (padDim x.D : ℝ) := Real.sqrt_le_sqrt hle
    have hsqrtpos : 0 < Real.sqrt (x.D : ℝ) := Real.sqrt_pos.mpr hDpos
    have hsqrt2 : Real.sqrt (padDim x.D : ℝ) ≤ 2 * Real.sqrt (x.D : ℝ) := by
      have hle2 : (padDim x.D : ℝ) ≤ 4 * (x.D : ℝ) := by
        exact_mod_cast padDim_le_four_mul x.D x.hD.1
      calc Real.sqrt (padDim x.D : ℝ) ≤ Real.sqrt (4 * (x.D : ℝ)) := Real.sqrt_le_sqrt hle2
        _ = 2 * Real.sqrt (x.D : ℝ) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
              Real.sqrt_sq (by norm_num)]
    have hdiv : (x.N : ℝ) ^ 2 / Real.sqrt (x.D : ℝ) ≤
        2 * (x.N : ℝ) ^ 2 / Real.sqrt (padDim x.D : ℝ) := by
      rw [div_le_iff₀ hsqrtpos]
      rw [div_mul_eq_mul_div]
      have hpos' : (0 : ℝ) < (padDim x.D : ℝ) := by exact_mod_cast padDim_pos x.D
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hpos')]
      nlinarith [hsqrt2, hsqrtpos, sq_nonneg (x.N : ℝ)]
    exact le_trans x.hP.2 hdiv

/-- Padding with zero columns and rows does not change a requested entry. -/
theorem padInst_prod {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (i j : ℕ) :
    (padInst x).prod i j = x.prod i j := by
  simp only [PadInst.prod, ThinInst.prod, padInst]
  have hsub : Finset.range x.D ⊆ Finset.range (padDim x.D) := by
    intro k hk
    simp only [Finset.mem_range] at hk ⊢
    exact lt_of_lt_of_le hk (padDim_ge x.D)
  have hzero : ∀ k ∈ Finset.range (padDim x.D), k ∉ Finset.range x.D →
      (if k < x.D then x.X i k else 0) * (if k < x.D then x.Y k j else 0) = 0 := by
    intro k hk hk'
    simp only [Finset.mem_range] at hk hk'
    rw [if_neg hk', zero_mul]
  rw [← Finset.sum_subset hsub hzero]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_range] at hk
  rw [if_pos hk, if_pos hk]

/-! ## The operation profile is invariant under padding -/

theorem leafOps_padDim (c y : ℝ) (N D : ℕ) (hD : 1 ≤ D) :
    leafOps c y N (padDim D) = leafOps c y N D := by
  simp [leafOps, levelCount, padLevel_padDim D hD]

theorem encodingOps_padDim (c : ℝ) (N D : ℕ) (hD : 1 ≤ D) :
    encodingOps c N (padDim D) = encodingOps c N D := by
  simp [encodingOps, levelCount, blockCount, goodSetCount, blockSize, padLevel_padDim D hD]

theorem setupOps_padDim (c : ℝ) (N D pairs : ℕ) (hD : 1 ≤ D) :
    setupOps c N (padDim D) pairs = setupOps c N D pairs := by
  simp [setupOps, levelCount, blockSize, padLevel_padDim D hD]

/-! ## A calling convention for sequential composition -/

/-- Run from an arbitrary configuration (deterministic, all-zero tape). -/
def RunsFrom (prog : List WRInstr) (w : ℕ) (s : WRCfg) (t : ℕ) (out : List ℕ) : Prop :=
  WRHalted prog ((wrStep prog w (fun _ => 0))^[t] s) ∧
    wrOutput ((wrStep prog w (fun _ => 0))^[t] s) = out

/-- A program is well formed up to its exit: every jump target lies inside it and no instruction is
`halt`, so the program falls through into a continuation. -/
def WFProgNoHalt (prog : List WRInstr) : Prop :=
  (∀ (i : ℕ) (ins : WRInstr) (t : ℕ),
      prog[i]? = some ins → wrJumpTarget ins = some t → t < prog.length) ∧
    (∀ (i : ℕ) (ins : WRInstr), prog[i]? = some ins → ins ≠ .halt)

/-- The program reaches its end (falls through) after exactly `t` steps, for the first time, and
leaves `out` in `M[0..R0-1]`. -/
def RunsThrough (prog : List WRInstr) (w : ℕ) (s : WRCfg) (t : ℕ) (out : List ℕ) : Prop :=
  ((wrStep prog w (fun _ => 0))^[t] s).pc = prog.length ∧
    (∀ j, j < t → ((wrStep prog w (fun _ => 0))^[j] s).pc < prog.length) ∧
    wrOutput ((wrStep prog w (fun _ => 0))^[t] s) = out

/-- A configuration from which a program may start on the input `inp`: the input occupies the first
`|inp|` cells and fits in `w` bits, the program counter is `0`, and register `0` holds the length.
The registers and the cells beyond the input are arbitrary, so a program started this way must
initialize its own registers and scratch space. -/
def ReadyInput (wc w : ℕ) (inp : List ℕ) (s : WRCfg) : Prop :=
  (wc + 1) * (Nat.log 2 (inp.length + 1) + 1) ≤ w ∧
    s.pc = 0 ∧ s.reg 0 = inp.length ∧
    (∀ a < inp.length, s.mem a = inp.getD a 0) ∧
    (∀ a < inp.length, s.mem a < 2 ^ w)

/-- The initial configuration of a program satisfies the calling convention whenever the word size
is admissible for the input. -/
theorem readyInput_init {wc w : ℕ} {inp : List ℕ} (h : WROK wc inp w) :
    ReadyInput wc w inp (wrInit w inp) := by
  obtain ⟨hw, hfit⟩ := h
  refine ⟨hw, rfl, rfl, ?_, ?_⟩
  · intro a ha
    simp [wrInit]
  · intro a ha
    rw [wrInit]
    simp only
    rw [List.getD_eq_getElem _ _ ha]
    exact hfit _ (List.getElem_mem ha)

end

end OpenProblems.QEDM032


