-- Prove2me | Definitions.hex_ff.hex_57.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_D
-- name    : SubsetSumPartialMatch_SubsetSum_ENUMLib_D
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T22:22:33.93223+00:00
-- url     : https://prove2.me/theorems/ff57a1be-8790-536f-81be-2c92948ec14b
-- title:
--   ENUM library D: the digit-decoding loop on the log-cost RAM
-- statement:
--   Supporting library for the enumeration step of Lemma 2.7 (p. 13): a RAM loop that reads the first $\ell$ base-$b$ digits $d_j$ of a code $c$ ($b\in\{2,3\}$), writes the vector entries $v_j=d_j-3\lfloor d_j/2\rfloor\in\{-1,0,1\}$ into a memory frame, and accumulates the key $\sum_j v_j z_{s+j}$ and the number of nonzero digits, with cost $O(\ell)$ micro-operations.
-- source:
--   Subset Sum via Partial Match, proof of Lemma 2.7 (enumeration of the surviving records by meet in the middle, p. 13) and the abort rule of p. 14

import Definitions.hex_f1.hex_75.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_B
import Definitions.hex_7a.hex_a5.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_C

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

/-! ## The digit loop: decode `len` base-`b` digits of `c` into a vector, its key and its weight -/

def dlBody : List Op := [.mod 70 64 60, .div 64 64 60, .div 71 70 12, .mul 71 71 13,
  .sub 71 70 71, .add 72 63 62, .rd 73 76 72, .mul 74 71 73, .add 68 68 74, .add 74 70 11,
  .div 74 74 12, .mul 74 74 65, .add 69 69 74, .add 75 66 72, .wr 67 75 71]

def dlS : Stm := Stm.forS 62 61 11 (.ops dlBody)

def dlScr : List ℕ := [61, 62, 64, 68, 69, 70, 71, 72, 73, 74, 75]

theorem abs_sum_range_le (f : ℕ → ℤ) (M : ℤ) (hf : ∀ j, |f j| ≤ M) (m : ℕ) :
    |∑ j ∈ Finset.range m, f j| ≤ m * M := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]; push_cast
    have := abs_add_le (∑ j ∈ Finset.range m, f j) (f m); linarith [hf m]

theorem abs_val_mul_le (d : ℕ) (hd : d < 3) (z : ℤ) (M : ℕ) (hz : |z| ≤ M) :
    |((d : ℤ) - d / 2 * 3) * z| ≤ M := by
  rw [abs_mul]
  have hv : |(d : ℤ) - d / 2 * 3| ≤ 1 := by interval_cases d <;> norm_num
  nlinarith [abs_nonneg ((d : ℤ) - d / 2 * 3), abs_nonneg z]

theorem natAbs_le_of_abs {x : ℤ} {V : ℕ} (h : |x| ≤ V) : x.natAbs ≤ V := by
  have := Int.natAbs_le_iff_sq_le.mpr (show x ^ 2 ≤ (V : ℤ) ^ 2 by nlinarith [abs_nonneg x, sq_abs x])
  rw [Int.natAbs_natCast] at this; exact this

theorem wlV {Wb : ℕ} {x : ℤ} {V : ℕ} (hVW : wordLen (V : ℤ) ≤ Wb) (h : |x| ≤ V) : wordLen x ≤ Wb :=
  wl_le (natAbs_le_of_abs h) hVW

theorem key_abs_bound (base c k st : ℕ) (f : ℕ → ℤ) (Zmax : ℕ) (hb : 0 < base)
    (hb3 : base ≤ 3) (hZ : ∀ i, |f i| ≤ Zmax) (key0 : ℤ) :
    |key0 + ∑ j ∈ Finset.range k, val (dig base c j) * f (st + j)| ≤ |key0| + k * Zmax := by
  have h1 := abs_sum_range_le (fun j => val (dig base c j) * f (st + j)) Zmax (fun j => by
    rw [abs_mul]
    have := val_abs_le _ (lt_of_lt_of_le (dig_lt base c j hb) hb3)
    nlinarith [abs_nonneg (val (dig base c j)), abs_nonneg (f (st + j)), hZ (st + j)]) k
  have := abs_add_le key0 (∑ j ∈ Finset.range k, val (dig base c j) * f (st + j))
  linarith

theorem nnz_abs_bound (base c k mult : ℕ) (hb : 0 < base) (hb3 : base ≤ 3) (hm : mult ≤ 1) (nnz0 : ℤ) :
    |nnz0 + mult * ∑ j ∈ Finset.range k, (nzd (dig base c j) : ℤ)| ≤ |nnz0| + k := by
  have h1 := abs_sum_range_le (fun j => (mult : ℤ) * (nzd (dig base c j) : ℤ)) 1 (fun j => by
    have := dig_lt base c j hb
    have : nzd (dig base c j) ≤ 1 := by unfold nzd; omega
    rw [abs_of_nonneg (by positivity)]
    have h2 : (mult : ℤ) ≤ 1 := by exact_mod_cast hm
    have h3 : (nzd (dig base c j) : ℤ) ≤ 1 := by exact_mod_cast this
    nlinarith) k
  rw [Finset.mul_sum]
  have := abs_add_le nnz0 (∑ j ∈ Finset.range k, (mult : ℤ) * (nzd (dig base c j) : ℤ))
  push_cast at h1
  linarith

theorem two_le_Wb {V Wb : ℕ} (hVW : wordLen (V : ℤ) ≤ Wb) (hV : 2 ≤ V) : 2 ≤ Wb := by
  have := wlV hVW (show |(2 : ℤ)| ≤ V by norm_num; omega)
  have h2 : wordLen (2 : ℤ) = 3 := by decide
  omega

section DL
variable {K Wb : ℕ} {low : ℕ → ℤ}

set_option maxHeartbeats 2000000 in
theorem dl_run (low : ℕ → ℤ) (x : St) (base cq d st k mult off OF ZT : ℕ) (key nnz : ℤ)
    (hOF1 : OF ≠ 1) (hZT1 : ZT ≠ 1) (r60 : x 1 60 = base) (r63 : x 1 63 = st) (r65 : x 1 65 = mult)
    (r66 : x 1 66 = off) (r67 : x 1 67 = OF) (r76 : x 1 76 = ZT) (r12 : x 1 12 = 2)
    (r13 : x 1 13 = 3) (r62 : x 1 62 = k) (r64 : x 1 64 = cq) (r11 : x 1 11 = 1)
    (r68 : x 1 68 = key) (r69 : x 1 69 = nnz) (hmod : (cq : ℤ) % (base : ℤ) = (d : ℤ)) :
    (runOps low dlBody x) 1 64 = (cq : ℤ) / base ∧
    (runOps low dlBody x) 1 68 = key + val d * x ZT (st + k) ∧
    (runOps low dlBody x) 1 69 = nnz + mult * (nzd d : ℤ) ∧
    (∀ r, r ∉ [64, 68, 69, 70, 71, 72, 73, 74, 75] → (runOps low dlBody x) 1 r = x 1 r) ∧
    (∀ t i, t ≠ 1 → (runOps low dlBody x) t i =
      if t = OF ∧ i = off + st + k then val d else x t i) := by
  have hst : ((st : ℤ) + k).toNat = st + k := by omega
  have hoff : ((off : ℤ) + ((st : ℤ) + k)).toNat = off + st + k := by omega
  have hOF1' : (1 : ℕ) ≠ OF := Ne.symm hOF1
  simp only [dlBody, runOps, Op.sem]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [vupd_apply]
    norm_num [r60, r63, r65, r66, r67, r76, r12, r13, r62, r64, r11, r68, r69, hOF1', hZT1, hmod]
  · simp only [vupd_apply]
    norm_num [r60, r63, r65, r66, r67, r76, r12, r13, r62, r64, r11, r68, r69, hOF1', hZT1, hmod, hst]
    try (unfold val; ring_nf)
    try simp
  · simp only [vupd_apply]
    norm_num [r60, r63, r65, r66, r67, r76, r12, r13, r62, r64, r11, r68, r69, hOF1', hZT1, hmod]
    try (unfold nzd; push_cast; ring)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [vupd_apply]
    simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1,
      hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2, r67, hOF1, hOF1']
  · intro t i ht
    simp only [vupd_apply, ht, false_and, if_false, true_and, r67, r66, r63, r62, Int.toNat_natCast,
      r60, r64, r12, r13, hmod, Nat.reduceEqDiff, ↓reduceIte, and_true, and_false]
    rw [hoff]
    by_cases h : t = OF ∧ i = off + st + k
    · rw [if_pos h, if_pos h]; unfold val; push_cast; ring
    · rw [if_neg h, if_neg h]

end DL

end VM
end SubsetSumPartialMatch.SubsetSum


