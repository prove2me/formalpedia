-- Prove2me | Definitions.hex_f8.hex_2c.Def_TFIMPhaseDiagram_Classical_M11L_MB2
-- name    : TFIMPhaseDiagram_Classical_M11L_MB2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T00:43:28.051418+00:00
-- url     : https://prove2.me/theorems/f82c495d-67e9-5a98-b3c2-6e5a4793bdd4
-- title:
--   Theorem 11 program verification, module MB2
-- statement:
--   Library module `MB2` of the machine-checked verification of the real-RAM program behind Theorem 11 (computational phase diagram of the transverse-field Ising model): the Proposition 15 cycle sampler, the main program, Hoare-style step-exact specifications of its blocks and loops, the law of the block-Glauber chain it runs, and the probabilistic accuracy analysis. The module consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   A computational phase diagram for the transverse field Ising model, Theorem 11 (proof, pp. 10-11), Propositions 8, 15, 16 and Theorem 12

import Definitions.hex_0b.hex_1e.Def_TFIMPhaseDiagram_Classical_M11L_G_MB0x

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

lemma ltz_eq (x : ℝ) : (0:ℝ) - ((⌊x / (x * x + 1)⌋ : ℤ) : ℝ) = if x < 0 then 1 else 0 := by
  have hd : 0 < x * x + 1 := by nlinarith
  split_ifs with h
  · have h1 : x / (x * x + 1) < 0 := div_neg_of_neg_of_pos h hd
    have h2 : -1 ≤ x / (x * x + 1) := by
      rw [le_div_iff₀ hd]; nlinarith [sq_nonneg (x + 1)]
    have : ⌊x / (x * x + 1)⌋ = -1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [this]; norm_num
  · push_neg at h
    have h1 : 0 ≤ x / (x * x + 1) := div_nonneg h hd.le
    have h2 : x / (x * x + 1) < 1 := by
      rw [div_lt_one hd]; nlinarith [sq_nonneg (x - 1)]
    have : ⌊x / (x * x + 1)⌋ = 0 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [this]; norm_num

lemma abs_eq' (x : ℝ) : x - (x * (if x < 0 then 1 else 0) + x * (if x < 0 then 1 else 0)) = |x| := by
  split_ifs with h
  · rw [abs_of_neg h]; ring
  · push_neg at h; rw [abs_of_nonneg h]; ring

lemma max_eq' (a b : ℝ) : (a + b + |a - b|) / 2 = max a b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring

def rmax (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => max (rmax f i) (f i)

section Data
variable (n : ℕ) (inpf : ℕ → ℝ)

def Jf (i j : ℕ) : ℝ := inpf (3 + i * n + j)
def hf (i : ℕ) : ℝ := inpf (3 + n * n + i)
def ef (i : ℕ) : ℝ := inpf (3 + n * n + n + i)
def cf (i : ℕ) : ℝ := inpf (QB0 n + 1 + i)
def tg : ℝ := inpf (QB0 n)

def rsv (i : ℕ) (j : ℕ) : ℝ := ∑ k ∈ Finset.range j, |Jf n inpf i k|
def tcv (i : ℕ) : ℝ := rsv n inpf i n - |Jf n inpf i i| + |hf n inpf i|
def negv (i : ℕ) : ℝ := if ef n inpf i < 0 then 1 else 0
def yv (i : ℕ) : ℝ := (0 - cf n inpf i * (cf n inpf i - 1) * (cf n inpf i - 3)) / 2 * ind2 (tg n inpf)
def zv (i : ℕ) : ℝ := ((0 - cf n inpf i * (cf n inpf i - 1) * (cf n inpf i - 3)) / 2 +
  cf n inpf i * (cf n inpf i - 1) * (cf n inpf i - 2) / 6) * ind2 (tg n inpf)
def flv (i : ℕ) : ℝ := cf n inpf i * (3 - cf n inpf i) / 2 * ind2 (tg n inpf) +
  tg n inpf * (2 - tg n inpf) * cf n inpf i

def reim : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | i + 1 => ((reim i).1 - ((reim i).1 + (reim i).2) * yv n inpf i,
              (reim i).2 + ((reim i).1 - (reim i).2) * yv n inpf i)

def sigv : ℕ → ℝ
  | 0 => 1
  | i + 1 => sigv i * (1 - (flv n inpf i * negv n inpf i + flv n inpf i * negv n inpf i))

end Data

structure Core (n : ℕ) (inpf : ℕ → ℝ) (len : ℕ) (x : Regs) : Prop where
  n2 : x.2 2 = 1
  n3 : x.2 3 = 0
  n79 : x.2 79 = 2
  n80 : x.2 80 = 3
  n81 : x.2 81 = 4
  n82 : x.2 82 = 60
  n26 : x.2 26 = n
  n69 : x.2 69 = n * n
  n33 : x.2 33 = QB n
  n63 : x.2 63 = T2 n
  n29 : x.2 29 = INB n
  n28 : x.2 28 = len
  n30 : x.2 30 = JB n
  n31 : x.2 31 = HBS n
  n32 : x.2 32 = EBS n
  n35 : x.2 35 = AE n
  n36 : x.2 36 = FLF n
  n37 : x.2 37 = FL0 n
  n38 : x.2 38 = ZF n
  n39 : x.2 39 = HM n
  n40 : x.2 40 = XB n
  n70 : x.2 70 = 100
  n71 : x.2 71 = 100 + n
  copy : ∀ a < T2 n, x.1 (INB n + a) = inpf a
  r10 : x.1 10 = inpf 1
  r11 : x.1 11 = inpf 2
  r49 : x.1 49 = tg n inpf
  r50 : x.1 50 = ind0 (tg n inpf)
  r51 : x.1 51 = ind2 (tg n inpf)

structure STV (n : ℕ) (inpf : ℕ → ℝ) (i : ℕ) (x : Regs) : Prop where
  n66 : x.2 66 = JB n + i * n
  n60 : x.2 60 = i
  rowj : ∀ k < i, x.2 (100 + n + k) = JB n + k * n
  r34 : x.1 34 = rmax (fun k => rsv n inpf k n) i
  r35 : x.1 35 = rmax (fun k => |hf n inpf k|) i
  r36 : x.1 36 = rmax (fun k => |ef n inpf k|) i
  r37 : x.1 37 = ∑ k ∈ Finset.range i, |ef n inpf k|
  r38 : x.1 38 = rmax (tcv n inpf) i
  r25 : x.1 25 = (reim n inpf i).1
  r26 : x.1 26 = (reim n inpf i).2
  r27 : x.1 27 = sigv n inpf i
  ae : ∀ k < i, x.1 (AE n + k) = |ef n inpf k|
  flf : ∀ k < i, x.1 (FLF n + k) = flv n inpf k
  zf : ∀ k < i, x.1 (ZF n + k) = zv n inpf k
  fl0 : ∀ k < i, x.1 (FL0 n + k) = 0

def STInv (n : ℕ) (inpf : ℕ → ℝ) (len : ℕ) (i : ℕ) (x : Regs) : Prop := Core n inpf len x ∧ STV n inpf i x

lemma STInv.of_pre {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (x : Regs)
    (h : PreST n inpf (inpf 1) (inpf 2) (inpf (QB0 n)) len x) : STInv n inpf len 0 x := by
  obtain ⟨k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40,
    k70, k71, k66, k60, copy, r10, r11, r49, r50, r51, r34, r35, r36, r37, r38, r26, r25, r27⟩ := h
  exact ⟨⟨k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40,
    k70, k71, copy, r10, r11, r49, r50, r51⟩, ⟨by simpa using k66, k60, fun k hk => absurd hk (Nat.not_lt_zero _),
    r34, r35, r36, by simpa using r37, r38, r25, r26, r27,
    fun k hk => absurd hk (Nat.not_lt_zero _), fun k hk => absurd hk (Nat.not_lt_zero _),
    fun k hk => absurd hk (Nat.not_lt_zero _), fun k hk => absurd hk (Nat.not_lt_zero _)⟩⟩

structure STM (n : ℕ) (inpf : ℕ → ℝ) (i : ℕ) (x : Regs) : Prop where
  n66 : x.2 66 = JB n + i * n
  n60 : x.2 60 = i
  rowj : ∀ k < i + 1, x.2 (100 + n + k) = JB n + k * n
  r34 : x.1 34 = rmax (fun k => rsv n inpf k n) i
  r35 : x.1 35 = rmax (fun k => |hf n inpf k|) (i + 1)
  r36 : x.1 36 = rmax (fun k => |ef n inpf k|) (i + 1)
  r37 : x.1 37 = ∑ k ∈ Finset.range (i + 1), |ef n inpf k|
  r38 : x.1 38 = rmax (tcv n inpf) i
  r25 : x.1 25 = (reim n inpf i).1
  r26 : x.1 26 = (reim n inpf i).2
  r27 : x.1 27 = sigv n inpf i
  r52 : x.1 52 = negv n inpf i
  r53 : x.1 53 = |hf n inpf i|
  ae : ∀ k < i + 1, x.1 (AE n + k) = |ef n inpf k|
  flf : ∀ k < i, x.1 (FLF n + k) = flv n inpf k
  zf : ∀ k < i, x.1 (ZF n + k) = zv n inpf k
  fl0 : ∀ k < i, x.1 (FL0 n + k) = 0

def RSInv (n : ℕ) (inpf : ℕ → ℝ) (len : ℕ) (i j : ℕ) (x : Regs) : Prop :=
  Core n inpf len x ∧ STM n inpf i x ∧ x.2 61 = j ∧ x.1 54 = rsv n inpf i j

lemma lay (n : ℕ) : T2 n = QB0 n + 1 + n ∧ QB0 n = 3 + n * n + 2 * n ∧ INB n = T2 n + 60 ∧ JB n = INB n + 3 ∧
    HBS n = JB n + n * n ∧ EBS n = HBS n + n ∧ QB n = EBS n + n ∧ AE n = QB n + 1 + n ∧ FLF n = AE n + n ∧
    FL0 n = FLF n + n ∧ ZF n = FL0 n + n ∧ HM n = ZF n + n ∧ XB n = HM n + n :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma spec_stA {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (ω : Tape) (t i : ℕ) (hi : i < n) :
    Spec prog ω t 549 (STInv n inpf len i) 79 628 (RSInv n inpf len i 0) := by
  have hP : prog = pre57 ++ ((b_STb0c0 ++ b_STb0c1) ++ suf59) := by
    rw [split_STb0c0, suf58, List.append_assoc]
  have hstr : ∀ ins ∈ b_STb0c0 ++ b_STb0c1, straight ins := by
    intro ins hins; rcases List.mem_append.1 hins with h | h
    · exact str_STb0c0 ins h
    · exact str_STb0c1 ins h
  refine blk hP hstr prelen_STb0c0 (by rw [List.length_append, len_STb0c0, len_STb0c1]) _ _ _ ?_
  rintro R N ⟨⟨k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40,
    k70, k71, copy, r10, r11, r49, r50, r51⟩, ⟨k66, k60, rowj, r34, r35, r36, r37, r38, r25, r26, r27, ae, flf, zf, fl0⟩⟩
  dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hE : R (EBS n + i) = ef n inpf i := by
    rw [show EBS n + i = INB n + (3 + n * n + n + i) by omega, copy _ (by omega)]; rfl
  have hH : R (HBS n + i) = hf n inpf i := by
    rw [show HBS n + i = INB n + (3 + n * n + i) by omega, copy _ (by omega)]; rfl
  simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | omega) only [b_STb0c0, b_STb0c1, List.cons_append, List.nil_append, runList, stepI,
    Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31,
    k32, k35, k36, k37, k38, k39, k40, k70, k71, k66, k60, hE, hH, r36, r37, r35, ltz_eq, abs_eq', max_eq']
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals dsimp only
  all_goals try (simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82,
    k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, k66, k60, r10, r11, r49, r50,
    r51, r34, r38, r25, r26, r27, rmax, negv, Finset.sum_range_succ]; done)
  all_goals try (simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | omega) only [Function.update_self, Function.update_of_ne, rsv, Finset.sum_range_zero]; done)
  · intro a ha; simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | omega) only [Function.update_of_ne]; exact copy a ha
  · intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | omega) only [Function.update_of_ne, k71, k60]; exact rowj k hk
    · simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | omega) only [Function.update_of_ne, Function.update_self, k71, k60, k66]
  · intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | omega) only [Function.update_of_ne, k35, k60]; exact ae k hk
    · simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | omega) only [Function.update_of_ne, Function.update_self, k35, k60]
  · intro k hk; simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | omega) only [Function.update_of_ne]; exact flf k hk
  · intro k hk; simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | omega) only [Function.update_of_ne]; exact zf k hk
  · intro k hk; simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | omega) only [Function.update_of_ne]; exact fl0 k hk

end TFIMPhaseDiagram.Classical.M11


