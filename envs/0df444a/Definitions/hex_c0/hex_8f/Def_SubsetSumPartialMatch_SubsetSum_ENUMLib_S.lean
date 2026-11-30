-- Prove2me | Definitions.hex_c0.hex_8f.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_S
-- name    : SubsetSumPartialMatch_SubsetSum_ENUMLib_S
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T07:22:32.972612+00:00
-- url     : https://prove2.me/theorems/c08f8af7-4f56-4f6d-9702-01864ada0428
-- title:
--   ENUM library S: the collection pass, part 1 (operations of the bucket header and entry steps)
-- statement:
--   Supporting library for the enumeration step of Lemma 2.7 (p. 13) of the source, on the logarithmic-cost RAM. The micro-operation blocks of the collection pass over virtual buckets: the bucket header (decode the second element, choose the bucket by parity, read its size) and the entry step (read the next first-list index and test survival), with their effects and well-formedness.
-- source:
--   Subset Sum via Partial Match, proof of Lemma 2.7 (enumeration of the surviving records by meet in the middle, p. 13) and the abort rule of p. 14

import Definitions.hex_b2.hex_5d.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_H
set_option maxHeartbeats 1000000

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

def hdrA : List Op := [.div 80 2 12, .mod 3 2 12, .add 2 2 11, .sub 81 81 11, .add 97 44 44,
  .add 67 19 44, .add 91 58 44, .add 92 59 44, .add 93 84 44, .add 94 85 44, .add 95 86 44,
  .add 96 87 44, .add 90 80 44]

def hdrB : List Op := [.mul 17 68 21, .add 17 17 22, .mod 17 17 23, .div 25 17 26, .mul 27 69 35,
  .sub 27 34 27, .mul 27 27 36, .sub 29 36 25, .mod 29 29 36, .add 29 27 29, .sub 31 37 25,
  .mod 31 31 36, .add 31 27 31, .sub 31 31 29, .mul 31 31 3, .add 18 29 31, .rd 83 30 18,
  .sub 40 11 3, .mul 4 3 38, .add 40 40 4, .mul 83 83 40, .add 82 44 44]

def hdrS : Stm := .seq (.ops hdrA) (.seq hdS (.ops hdrB))

def entOps : List Op := [.mul 40 18 32, .add 40 40 82, .rd 89 33 40, .rd 20 24 89, .add 20 20 17,
  .mod 20 20 23, .sub 20 26 20, .add 82 82 11, .sub 83 83 11]

def entS : Stm := .seq (.ops entOps) (.ite 20 emitS (.ops []))

def colBody : Stm := .seq (.ite 83 entS hdrS) (.ops [.add 79 83 81])

def colS : Stm := .loop 79 colBody

def hdrScr : List ℕ := [2, 3, 4, 17, 18, 25, 27, 29, 31, 40, 80, 81, 82, 83, 60, 61, 62, 63, 64, 65,
  66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 88, 90, 91, 92, 93, 94, 95, 96, 97]

def entScr : List ℕ := [20, 40, 82, 83, 89, 42, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72,
  73, 74, 75, 77, 78, 88, 90, 91, 92, 93, 94, 95, 96, 97]

def colScr : List ℕ := [2, 3, 4, 17, 18, 20, 25, 27, 29, 31, 40, 79, 80, 81, 82, 83, 89, 42, 60, 61,
  62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 88, 90, 91, 92, 93, 94, 95, 96, 97]

section COL
variable {K Wb : ℕ} {low : ℕ → ℤ}

theorem hdrA_run (x : St) (h11 : x 1 11 = 1) (h12 : x 1 12 = 2) (h44 : x 1 44 = 0) :
    (runOps low hdrA x) 1 80 = x 1 2 / 2 ∧ (runOps low hdrA x) 1 3 = x 1 2 % 2 ∧
    (runOps low hdrA x) 1 2 = x 1 2 + 1 ∧ (runOps low hdrA x) 1 81 = x 1 81 - 1 ∧
    (runOps low hdrA x) 1 97 = 0 ∧ (runOps low hdrA x) 1 67 = x 1 19 ∧
    (runOps low hdrA x) 1 91 = x 1 58 ∧ (runOps low hdrA x) 1 92 = x 1 59 ∧
    (runOps low hdrA x) 1 93 = x 1 84 ∧ (runOps low hdrA x) 1 94 = x 1 85 ∧
    (runOps low hdrA x) 1 95 = x 1 86 ∧ (runOps low hdrA x) 1 96 = x 1 87 ∧
    (runOps low hdrA x) 1 90 = x 1 2 / 2 ∧
    (∀ r, r ∉ [80, 3, 2, 81, 97, 67, 91, 92, 93, 94, 95, 96, 90] → (runOps low hdrA x) 1 r = x 1 r) ∧
    (∀ t i, t ≠ 1 → (runOps low hdrA x) t i = x t i) := by
  simp only [hdrA, runOps, Op.sem]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, fun t i ht => ?_⟩
  all_goals try (simp [vupd_apply, h11, h12, h44]; done)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [vupd_apply, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
      hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.1,
      hr.2.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.2.2]
  · simp [vupd_apply, ht]

theorem hdrB_run (x : St) (CF : ℕ) (h30 : x 1 30 = CF) (hC1 : CF ≠ 1) (h11 : x 1 11 = 1)
    (h44 : x 1 44 = 0) (Xv : ℕ)
    (hX : (x 1 68 * x 1 21 + x 1 22) % x 1 23 = Xv) (Av Bv : ℕ)
    (hA : (x 1 34 - x 1 69 * x 1 35) * x 1 36 + (x 1 36 - (Xv : ℤ) / x 1 26) % x 1 36 = Av)
    (hB : (x 1 34 - x 1 69 * x 1 35) * x 1 36 + (x 1 37 - (Xv : ℤ) / x 1 26) % x 1 36 = Bv)
    (s : ℕ) (hs : x 1 3 = s) (bk : ℕ) (hbk : (Av : ℤ) + ((Bv : ℤ) - Av) * s = bk) :
    (∀ r, r ∉ [17, 25, 27, 29, 31, 18, 83, 40, 4, 82] → (runOps low hdrB x) 1 r = x 1 r) ∧
    (∀ t i, t ≠ 1 → (runOps low hdrB x) t i = x t i) ∧
    (runOps low hdrB x) 1 17 = Xv ∧ (runOps low hdrB x) 1 18 = bk ∧
    (runOps low hdrB x) 1 83 = x CF bk * (1 - s + s * x 1 38) ∧ (runOps low hdrB x) 1 82 = 0 := by
  have a2 : (1 : ℕ) ≠ CF := Ne.symm hC1
  simp only [hdrB, runOps, Op.sem]
  refine ⟨fun r hr => ?_, fun t i ht => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [vupd_apply, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
      hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2]
  · simp [vupd_apply, ht]
  all_goals
    simp only [vupd_apply, h30, hC1, a2, Nat.reduceEqDiff, ↓reduceIte, true_and, and_true,
      false_and, and_false, Int.toNat_natCast, hX, h11, h44, hs]
    try simp only [hA, hB, Int.toNat_natCast]
    try simp only [hbk, Int.toNat_natCast]
    try ring

theorem hdrB_ok (x : St) (CF : ℕ) (h30 : x 1 30 = CF) (hC1 : CF ≠ 1) (hCK : CF < K)
    (h11 : x 1 11 = 1) (h44 : x 1 44 = 0) (Xv : ℕ)
    (hX : (x 1 68 * x 1 21 + x 1 22) % x 1 23 = Xv) (Av Bv : ℕ)
    (hA : (x 1 34 - x 1 69 * x 1 35) * x 1 36 + (x 1 36 - (Xv : ℤ) / x 1 26) % x 1 36 = Av)
    (hB : (x 1 34 - x 1 69 * x 1 35) * x 1 36 + (x 1 37 - (Xv : ℤ) / x 1 26) % x 1 36 = Bv)
    (s : ℕ) (hs : x 1 3 = s) (hs1 : s ≤ 1) (bk : ℕ) (hbk : (Av : ℤ) + ((Bv : ℤ) - Av) * s = bk)
    (tw : ℕ) (h38 : x 1 38 = tw) (htw : tw ≤ 1) (Cb : ℕ) (hCb : x CF bk = Cb)
    (V : ℕ) (hb : ∀ v : ℤ, |v| ≤ V → wordLen v ≤ Wb)
    (v1 : |x 1 68| ≤ V) (v2 : |x 1 21| ≤ V) (v3 : |x 1 68 * x 1 21| ≤ V) (v4 : |x 1 22| ≤ V)
    (v5 : |x 1 68 * x 1 21 + x 1 22| ≤ V) (v6 : |x 1 23| ≤ V) (v7 : Xv ≤ V) (v8 : |x 1 26| ≤ V)
    (v9 : |x 1 69| ≤ V) (v10 : |x 1 35| ≤ V) (v11 : |x 1 69 * x 1 35| ≤ V) (v12 : |x 1 34| ≤ V)
    (v13 : |x 1 34 - x 1 69 * x 1 35| ≤ V) (v14 : |x 1 36| ≤ V)
    (v15 : |(x 1 34 - x 1 69 * x 1 35) * x 1 36| ≤ V) (v16 : |(Xv : ℤ) / x 1 26| ≤ V)
    (v17 : |x 1 36 - (Xv : ℤ) / x 1 26| ≤ V) (v18 : |(x 1 36 - (Xv : ℤ) / x 1 26) % x 1 36| ≤ V)
    (v19 : Av ≤ V) (v20 : |x 1 37| ≤ V) (v21 : |x 1 37 - (Xv : ℤ) / x 1 26| ≤ V)
    (v22 : |(x 1 37 - (Xv : ℤ) / x 1 26) % x 1 36| ≤ V) (v23 : Bv ≤ V) (v24 : CF ≤ V)
    (v25 : Av + Bv ≤ V) (v26 : Cb ≤ V) (v27 : 2 ≤ V) :
    okOps K Wb low hdrB x := by
  have a2 : (1 : ℕ) ≠ CF := Ne.symm hC1
  have hsb : (s : ℤ) = 0 ∨ (s : ℤ) = 1 := by omega
  have htb : (tw : ℤ) = 0 ∨ (tw : ℤ) = 1 := by omega
  have e1 : |((Bv : ℤ) - Av) * s| ≤ V := by
    rcases hsb with h | h <;> rw [h] <;> simp <;> rw [abs_le] <;> constructor <;> omega
  have e2 : |(s : ℤ) * tw| ≤ V := by
    rcases hsb with h | h <;> rcases htb with h' | h' <;> rw [h, h'] <;> simp <;> omega
  have e3 : |(1 : ℤ) - s + s * tw| ≤ V := by
    rcases hsb with h | h <;> rcases htb with h' | h' <;> rw [h, h'] <;> simp <;> omega
  have e4 : |(Cb : ℤ) * (1 - s + s * tw)| ≤ V := by
    rcases hsb with h | h <;> rcases htb with h' | h' <;> rw [h, h'] <;> simp <;> omega
  have e5 : |(bk : ℤ)| ≤ V := by
    rw [abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity), ← hbk]
    rcases hsb with h | h <;> rw [h] <;> push_cast <;> omega
  simp only [hdrB, okOps, Op.ok, Op.sem, vupd_apply]
  simp only [h30, hC1, a2, Nat.reduceEqDiff, ↓reduceIte, and_true, false_and, true_and, and_false,
    Int.toNat_natCast, hX, h11, h44, hs, h38]
  try simp only [hA, hB, Int.toNat_natCast, ↓reduceIte]
  try simp only [hbk, Int.toNat_natCast, hCb]
  repeat' apply And.intro
  all_goals first
    | omega
    | (apply hb; assumption)
    | (apply hb; simpa using v27)
    | (apply hb; rw [abs_le]; constructor <;> push_cast <;> omega)
    | (apply hb; exact e5)
    | (apply hb; simpa using e1)
    | (apply hb; simpa using e2)
    | (apply hb; simpa using e3)
    | (apply hb; simpa [mul_comm] using e4)
    | (apply hb; rw [show (1 : ℤ) - s + s * tw = 1 - s + s * tw from rfl]; simpa using e3)

theorem entOps_run (x : St) (X1F GF : ℕ) (h24 : x 1 24 = X1F) (h33 : x 1 33 = GF)
    (hX1 : X1F ≠ 1) (hG1 : GF ≠ 1) (b j N1 k1 : ℕ) (h18 : x 1 18 = b) (h82 : x 1 82 = j)
    (h32 : x 1 32 = N1) (hk1 : x GF (b * N1 + j) = k1) :
    (∀ r, r ∉ [40, 89, 20, 82, 83] → (runOps low entOps x) 1 r = x 1 r) ∧
    (∀ t i, t ≠ 1 → (runOps low entOps x) t i = x t i) ∧
    (runOps low entOps x) 1 89 = k1 ∧
    (runOps low entOps x) 1 20 = x 1 26 - (x X1F k1 + x 1 17) % x 1 23 ∧
    (runOps low entOps x) 1 82 = x 1 82 + x 1 11 ∧ (runOps low entOps x) 1 83 = x 1 83 - x 1 11 := by
  have a1 : (1 : ℕ) ≠ X1F := Ne.symm hX1
  have a3 : (1 : ℕ) ≠ GF := Ne.symm hG1
  have hk' : x GF ((((b * N1 + j : ℕ) : ℤ)).toNat) = k1 := by rw [Int.toNat_natCast]; exact hk1
  simp only [entOps, runOps, Op.sem]
  refine ⟨fun r hr => ?_, fun t i ht => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [vupd_apply, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2]
  · simp [vupd_apply, ht]
  all_goals
    simp only [vupd_apply, h24, h33, a1, a3, hX1, hG1, Nat.reduceEqDiff, ↓reduceIte, true_and,
      and_true, false_and, and_false, Int.toNat_natCast, h18, h82, h32]
    try simp only [show (b : ℤ) * N1 + j = ((b * N1 + j : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast,
      hk1, h24, a1, ↓reduceIte]

end COL
end VM
end SubsetSumPartialMatch.SubsetSum


