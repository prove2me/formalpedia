-- Prove2me | Definitions.hex_ed.hex_c3.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_W
-- name    : SubsetSumPartialMatch_SubsetSum_ENUMLib_W
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T08:36:19.313861+00:00
-- url     : https://prove2.me/theorems/edc391fa-7ec1-5afd-a559-710645843745
-- title:
--   ENUM library W: one side of the meet in the middle
-- statement:
--   Supporting library for the enumeration step of Lemma 2.7 (p. 13) of the source, on the logarithmic-cost RAM. The generic side pass: bucket insertion, counting, the cap test with abort, and collection, with its specification and cost.
-- source:
--   Subset Sum via Partial Match, proof of Lemma 2.7 (enumeration of the surviving records by meet in the middle, p. 13) and the abort rule of p. 14

import Definitions.hex_5e.hex_9c.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_J
import Definitions.hex_49.hex_1e.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_Q
import Definitions.hex_67.hex_47.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_S4
set_option maxHeartbeats 1000000

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

def sideL1 (pb : ℕ) : List (ℕ × ℕ) :=
  [(91, pb), (93, pb + 1), (94, pb + 2), (95, pb + 3), (96, pb + 4), (21, pb + 5), (22, pb + 6),
    (32, pb + 7), (16, pb + 7), (23, 0), (26, 1), (28, 2)]

def sideS1 (TC1 X1F CF GF SF ZT : ℕ) : List (ℕ × ℤ) :=
  [(67, SF), (76, ZT), (92, TC1), (97, 0), (24, X1F), (30, CF), (33, GF), (90, 0)]

def sideL2 (pb : ℕ) : List (ℕ × ℕ) :=
  [(91, pb + 8), (93, pb + 9), (94, pb + 10), (95, pb + 11), (96, pb + 12), (21, pb + 5),
    (22, pb + 13), (16, pb + 14), (34, pb + 16), (36, 2), (37, 3), (38, 4), (1, pb + 17), (23, 0),
    (26, 1)]

def sideS2 (TC2 CF SF ZT gm : ℕ) : List (ℕ × ℤ) :=
  [(67, SF), (76, ZT), (92, TC2), (97, 0), (30, CF), (39, 0), (90, 0), (35, gm)]

def sideL3 (pb : ℕ) : List (ℕ × ℕ) :=
  [(52, pb), (54, pb + 1), (55, pb + 2), (56, pb + 3), (57, pb + 4), (58, pb + 8), (84, pb + 9),
    (85, pb + 10), (86, pb + 11), (87, pb + 12), (21, pb + 5), (22, pb + 13), (23, 0), (26, 1),
    (32, pb + 7), (34, pb + 16), (36, 2), (37, 3), (38, 4), (47, 5), (81, pb + 15), (79, pb + 15)]

def sideS3 (TC1 TC2 X1F CF GF RF SF ZT gm : ℕ) : List (ℕ × ℤ) :=
  [(53, TC1), (59, TC2), (42, 0), (50, RF), (19, SF), (24, X1F), (30, CF), (33, GF), (35, gm),
    (2, 0), (83, 0), (76, ZT)]

def sideS (pb TC1 TC2 X1F CF GF RF SF ZT gm : ℕ) : Stm :=
  .seq (.ops (setOps (sideS1 TC1 X1F CF GF SF ZT) ++ ldOps (sideL1 pb))) (.seq insS
    (.seq (.ops (setOps (sideS2 TC2 CF SF ZT gm) ++ ldOps (sideL2 pb))) (.seq cntS
      (.seq (.ops [.sub 40 39 1]) (.ite 40 (.ops [.set 0 1])
        (.seq (.ops (setOps (sideS3 TC1 TC2 X1F CF GF RF SF ZT gm) ++ ldOps (sideL3 pb)))
          (.seq colS (.ops (stOps [(42, pb + 18)])))))))))

theorem sum_range_two (f : ℕ → ℕ) (N : ℕ) :
    ∑ u ∈ Finset.range (2 * N), f u = ∑ k ∈ Finset.range N, (f (2 * k) + f (2 * k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]; ring

theorem cost_col (U n l1 d1 l2 d2 : ℝ) (M : ℕ) (hU : 0 ≤ U) (h1 : l1 ≤ n) (h2 : d1 ≤ n)
    (h3 : l2 ≤ n) (h4 : d2 ≤ n) (h5 : 0 ≤ l1) (h6 : 0 ≤ d1) (h7 : 0 ≤ l2) (h8 : 0 ≤ d2) :
    ((M : ℝ) + 1) *
        ((U + ((9 * U + (U + (9 * U + ((12 * U + ((l1 + 1) *
        (15 * U + 3 * U) + (6 * U + (d1 + 1) * (15 * U + 3 * U)))) +
        (7 * U + ((12 * U + ((l2 + 1) * (15 * U + 3 * U) +
        (6 * U + (d2 + 1) * (15 * U + 3 * U)))) + 1 * U)))))) +
        (13 * U + ((12 * U + ((l2 + 1) * (15 * U + 3 * U) +
        (6 * U + (d2 + 1) * (15 * U + 3 * U)))) + 22 * U))) +
        1 * U) + U) ≤ ((M : ℝ) + 1) * ((108 * n + 250) * U) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have e1 := mul_le_mul_of_nonneg_left h1 hU
  have e2 := mul_le_mul_of_nonneg_left h2 hU
  have e3 := mul_le_mul_of_nonneg_left h3 hU
  have e4 := mul_le_mul_of_nonneg_left h4 hU
  linear_combination 18 * e1 + 18 * e2 + 36 * e3 + 36 * e4 + 23 * hU

def scnt (N1 N2 tw : ℕ) (Bf Af Bbf : ℕ → ℕ) : ℕ :=
  ∑ k ∈ Finset.range N2, ((blist Bf N1 (Af k)).length + (blist Bf N1 (Bbf k)).length * tw)

def sideCost (K Wb n N1 N2 S cap : ℕ) : ℝ :=
  ((N1 + 3 * N2 + (if S ≤ cap then S else 0) + 4 : ℕ) : ℝ) * ((108 * n + 250) * U K Wb) +
    200 * U K Wb

section SIDE

variable {K Wb : ℕ} {low : ℕ → ℤ}

theorem Sem.budget {a b : Stm} {σ : St} {R₁ R : St → Prop} {c₁ c : ℝ}
    (ha : Sem K Wb low a σ R₁ c₁) (hb : ∀ σ₁, R₁ σ₁ → Sem K Wb low b σ₁ R (c - c₁)) :
    Sem K Wb low (.seq a b) σ R c := by
  have := Sem.seq' ha hb; simpa using this

theorem cost_pass (U n l d : ℝ) (N : ℕ) (a : ℝ) (hU : 0 ≤ U) (hl : l ≤ n) (hd : d ≤ n)
    (hl0 : 0 ≤ l) (hd0 : 0 ≤ d) (ha : a ≤ 18) :
    ((N : ℝ) + 1) * ((12 * U + ((l + 1) * (15 * U + 3 * U) + (6 * U + (d + 1) * (15 * U + 3 * U))) +
      a * U) + 3 * U) ≤ ((N : ℝ) + 1) * ((108 * n + 250) * U) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have e1 := mul_le_mul_of_nonneg_left hl hU
  have e2 := mul_le_mul_of_nonneg_left hd hU
  have e3 := mul_nonneg hU (hl0.trans hl)
  have e4 := mul_le_mul_of_nonneg_right ha hU
  linear_combination 18 * e1 + 18 * e2 + 72 * e3 + e4 + 175 * hU

theorem sd_ne1 {x : ℕ} (h : 2 ≤ x) : x ≠ 1 := by omega

theorem sd_q1 (TC1 X1F CF GF SF ZT pb r : ℕ) (hr : r ∈ [0, 11, 12, 13, 44, 99]) :
    r ≠ 98 ∧ r ∉ (sideS1 TC1 X1F CF GF SF ZT).map Prod.fst ∧ r ∉ (sideL1 pb).map Prod.fst := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨by omega, ?_, ?_⟩ <;> simp [sideS1, sideL1] <;> omega

theorem sd_q2 (TC2 CF SF ZT gm pb r : ℕ) (hr : r ∈ [0, 11, 12, 13, 44, 99]) :
    r ≠ 98 ∧ r ∉ (sideS2 TC2 CF SF ZT gm).map Prod.fst ∧ r ∉ (sideL2 pb).map Prod.fst := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨by omega, ?_, ?_⟩ <;> simp [sideS2, sideL2] <;> omega

theorem sd_q3 (TC1 TC2 X1F CF GF RF SF ZT gm pb r : ℕ) (hr : r ∈ [0, 11, 12, 13, 44, 99]) :
    r ≠ 98 ∧ r ∉ (sideS3 TC1 TC2 X1F CF GF RF SF ZT gm).map Prod.fst ∧
      r ∉ (sideL3 pb).map Prod.fst := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨by omega, ?_, ?_⟩ <;> simp [sideS3, sideL3] <;> omega

theorem sd_qins (r : ℕ) (hr : r ∈ [0, 11, 12, 13, 44, 99]) : r ∉ insScr := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; simp [insScr]; omega

theorem sd_qcnt (r : ℕ) (hr : r ∈ [0, 11, 12, 13, 44, 99]) : r ∉ cntScr := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; simp [cntScr]; omega

theorem sd_qcol (r : ℕ) (hr : r ∈ [0, 11, 12, 13, 44, 99]) : r ∉ colScr := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; simp [colScr]; omega

theorem sd_q40 (r : ℕ) (hr : r ∈ [0, 11, 12, 13, 44, 99]) : r ≠ 40 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega

theorem sd_r5 (r : ℕ) (hr : r ∈ [11, 12, 13, 44, 99]) :
    r ≠ 98 ∧ r ≠ 0 ∧ r ∈ [0, 11, 12, 13, 44, 99] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; omega

theorem sd_two (k : ℕ) : 2 * k % 2 = 0 ∧ (2 * k + 1) % 2 = 1 ∧ 2 * k / 2 = k ∧ (2 * k + 1) / 2 = k := by
  omega

theorem sd_vb (l1 d1 l2 d2 N1 N2 n cap RF SF ZT TC1 TC2 Zmax X1F CF GF P t1 c1 t2 c2 PF pb gm V : ℕ)
    (hV : 3 ^ l1 + 2 ^ d1 + 3 ^ l2 + 2 ^ d2 + N1 + N2 + n + cap * n + RF + SF + ZT + TC1 + TC2 +
      Zmax + 4 + 2 * (n * Zmax) + 2 * n + X1F + CF + GF + P + t1 + l1 + c1 + d1 + t2 + l2 + c2 +
      d2 + PF + pb + 20 + gm ≤ V) :
    (3 ^ l1 + 2 ^ d1 + N1 + n + SF + ZT + TC1 + Zmax + 4 + 2 * (n * Zmax) + 2 * n + X1F + CF +
      GF + P + d1 + l1 + c1 + t1 ≤ V) ∧
    (3 ^ l2 + 2 ^ d2 + N2 + n + SF + ZT + TC2 + Zmax + 4 + 2 * (n * Zmax) + 2 * n + CF +
      d2 + l2 + c2 + t2 ≤ V) ∧
    (3 ^ l2 + 2 ^ d2 + N2 + n + SF + ZT + TC2 + Zmax + 4 + 2 * (n * Zmax) + 2 * n + CF +
      t2 + l2 + c2 + d2 ≤ V) ∧
    PF ≤ V ∧ TC1 + X1F + CF + GF + SF + ZT + pb + 7 ≤ V ∧ TC2 + CF + SF + ZT + gm + pb + 17 ≤ V ∧
    TC1 + TC2 + X1F + CF + GF + RF + SF + ZT + gm + pb + 16 ≤ V := by
  generalize 3 ^ l1 = A1 at *; generalize 2 ^ d1 = A2 at *
  generalize 3 ^ l2 = A3 at *; generalize 2 ^ d2 = A4 at *
  omega

theorem sd_vb2 (l1 d1 l2 d2 N1 N2 n cap RF SF ZT TC1 TC2 Zmax X1F CF GF P t1 c1 t2 c2 PF pb gm V S : ℕ)
    (hV : 3 ^ l1 + 2 ^ d1 + 3 ^ l2 + 2 ^ d2 + N1 + N2 + n + cap * n + RF + SF + ZT + TC1 + TC2 +
      Zmax + 4 + 2 * (n * Zmax) + 2 * n + X1F + CF + GF + P + t1 + l1 + c1 + d1 + t2 + l2 + c2 +
      d2 + PF + pb + 20 + gm ≤ V) (hSn : S * n ≤ cap * n) (hcn : cap ≤ cap * n) (hle : S ≤ cap) :
    (3 ^ l1 + 2 ^ d1 + N1 + n + S * n + RF + ZT + TC1 + Zmax + 4 + 2 * (n * Zmax) + 2 * n ≤ V) ∧
    (3 ^ l2 + 2 ^ d2 + N2 + n + S * n + RF + ZT + TC2 + Zmax + 4 + 2 * (n * Zmax) + 2 * n ≤ V) ∧
    (S + 1 + t1 + l1 + c1 + d1 + t2 + l2 + c2 + d2 ≤ V) := by
  generalize 3 ^ l1 = A1 at *; generalize 2 ^ d1 = A2 at *
  generalize 3 ^ l2 = A3 at *; generalize 2 ^ d2 = A4 at *
  generalize S * n = B1 at *; generalize cap * n = B2 at *
  omega

theorem scnt_eq_sum (N1 N2 tw : ℕ) (Bf Af Bbf : ℕ → ℕ) :
    scnt N1 N2 tw Bf Af Bbf = ∑ u ∈ Finset.range (2 * N2),
      (blist Bf N1 (if u % 2 = 0 then Af (u / 2) else Bbf (u / 2))).length *
        (if u % 2 = 0 then 1 else tw) := by
  rw [sum_range_two, scnt]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨e0, e1, d0, d1⟩ := sd_two k
  simp only [e0, e1, d0, d1, if_true, mul_one, show (1 : ℕ) = 0 ↔ False by decide, if_false]

theorem sd_sl (S : List (ℕ × ℤ)) (l : List (ℕ × ℕ)) (PF V : ℕ) (σ0 x : St) (c : ℝ)
    (hPF : PF ≠ 1) (hPFK : PF < K) (hVW : wordLen (V : ℤ) ≤ Wb) (hPV : PF ≤ V)
    (h99 : x 1 99 = PF) (hS : ∀ p ∈ S, p.1 < 98) (hr : ∀ p ∈ l, p.1 < 98)
    (hnd : (S.map Prod.fst ++ l.map Prod.fst).Nodup) (hSb : ∀ p ∈ S, |p.2| ≤ V)
    (hb : ∀ p ∈ l, p.2 ≤ V) (hPFV : ∀ i, |σ0 PF i| ≤ V) (hxPF : ∀ i, x PF i = σ0 PF i)
    (hc : ((S.length + 2 * l.length : ℕ) : ℝ) * U K Wb ≤ c) :
    Sem K Wb low (.ops (setOps S ++ ldOps l)) x (fun y => (∀ p ∈ S, y 1 p.1 = p.2) ∧
      (∀ p ∈ l, y 1 p.1 = σ0 PF p.2) ∧
      (∀ r, r ≠ 98 → r ∉ S.map Prod.fst → r ∉ l.map Prod.fst → y 1 r = x 1 r) ∧
      (∀ t i, t ≠ 1 → y t i = x t i)) c :=
  Sem_sl PF V S l x _ c hPF hPFK hVW hPV h99 hS hr hnd hSb
    (fun p hp => ⟨hb p hp, by rw [hxPF]; exact hPFV _⟩) hc
    (fun y a b d e => ⟨a, fun p hp => by rw [b p hp, hxPF], d, e⟩)

theorem sd_step1 (TC1 X1F CF GF SF ZT PF V pb : ℕ) (σ : St)
    (hPF1 : PF ≠ 1) (kPF : PF < K) (hVW : wordLen (V : ℤ) ≤ Wb) (hPV : PF ≤ V)
    (h99 : σ 1 99 = PF) (hb : TC1 + X1F + CF + GF + SF + ZT + pb + 7 ≤ V)
    (hPFV : ∀ i, |σ PF i| ≤ V) :
    Sem K Wb low (.ops (setOps (sideS1 TC1 X1F CF GF SF ZT) ++ ldOps (sideL1 pb))) σ
      (fun y => (∀ p ∈ sideS1 TC1 X1F CF GF SF ZT, y 1 p.1 = p.2) ∧
        (∀ p ∈ sideL1 pb, y 1 p.1 = σ PF p.2) ∧
        (∀ r, r ≠ 98 → r ∉ (sideS1 TC1 X1F CF GF SF ZT).map Prod.fst →
          r ∉ (sideL1 pb).map Prod.fst → y 1 r = σ 1 r) ∧ (∀ t i, t ≠ 1 → y t i = σ t i))
      ((((8 + 2 * 12 : ℕ) : ℝ)) * U K Wb) :=
  sd_sl _ _ PF V σ σ _ hPF1 kPF hVW hPV h99 (by simp [sideS1]) (by simp [sideL1])
    (by simp only [sideS1, sideL1, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append]; decide)
    (by simp only [sideS1, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, Nat.abs_cast, abs_zero]; omega)
    (by simp only [sideL1, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true]; omega) hPFV (fun _ => rfl) (le_of_eq (by simp [sideS1, sideL1]))

theorem sd_step3 (TC2 CF SF ZT gm PF V pb : ℕ) (σ x : St)
    (hPF1 : PF ≠ 1) (kPF : PF < K) (hVW : wordLen (V : ℤ) ≤ Wb) (hPV : PF ≤ V)
    (h99 : x 1 99 = PF) (hb : TC2 + CF + SF + ZT + gm + pb + 17 ≤ V)
    (hPFV : ∀ i, |σ PF i| ≤ V) (hxPF : ∀ i, x PF i = σ PF i) :
    Sem K Wb low (.ops (setOps (sideS2 TC2 CF SF ZT gm) ++ ldOps (sideL2 pb))) x
      (fun y => (∀ p ∈ sideS2 TC2 CF SF ZT gm, y 1 p.1 = p.2) ∧
        (∀ p ∈ sideL2 pb, y 1 p.1 = σ PF p.2) ∧
        (∀ r, r ≠ 98 → r ∉ (sideS2 TC2 CF SF ZT gm).map Prod.fst →
          r ∉ (sideL2 pb).map Prod.fst → y 1 r = x 1 r) ∧ (∀ t i, t ≠ 1 → y t i = x t i))
      ((((8 + 2 * 15 : ℕ) : ℝ)) * U K Wb) :=
  sd_sl _ _ PF V σ x _ hPF1 kPF hVW hPV h99 (by simp [sideS2]) (by simp [sideL2])
    (by simp only [sideS2, sideL2, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append]; decide)
    (by simp only [sideS2, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, Nat.abs_cast, abs_zero]; omega)
    (by simp only [sideL2, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true]; omega) hPFV hxPF (le_of_eq (by simp [sideS2, sideL2]))

theorem sd_step6 (TC1 TC2 X1F CF GF RF SF ZT gm PF V pb : ℕ) (σ x : St)
    (hPF1 : PF ≠ 1) (kPF : PF < K) (hVW : wordLen (V : ℤ) ≤ Wb) (hPV : PF ≤ V)
    (h99 : x 1 99 = PF) (hb : TC1 + TC2 + X1F + CF + GF + RF + SF + ZT + gm + pb + 16 ≤ V)
    (hPFV : ∀ i, |σ PF i| ≤ V) (hxPF : ∀ i, x PF i = σ PF i) :
    Sem K Wb low (.ops (setOps (sideS3 TC1 TC2 X1F CF GF RF SF ZT gm) ++ ldOps (sideL3 pb))) x
      (fun y => (∀ p ∈ sideS3 TC1 TC2 X1F CF GF RF SF ZT gm, y 1 p.1 = p.2) ∧
        (∀ p ∈ sideL3 pb, y 1 p.1 = σ PF p.2) ∧
        (∀ r, r ≠ 98 → r ∉ (sideS3 TC1 TC2 X1F CF GF RF SF ZT gm).map Prod.fst →
          r ∉ (sideL3 pb).map Prod.fst → y 1 r = x 1 r) ∧ (∀ t i, t ≠ 1 → y t i = x t i))
      ((((12 + 2 * 22 : ℕ) : ℝ)) * U K Wb) :=
  sd_sl _ _ PF V σ x _ hPF1 kPF hVW hPV h99 (by simp [sideS3]) (by simp [sideL3])
    (by simp only [sideS3, sideL3, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append]; decide)
    (by simp only [sideS3, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, Nat.abs_cast, abs_zero]; omega)
    (by simp only [sideL3, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true]; omega) hPFV hxPF (le_of_eq (by simp [sideS3, sideL3]))

theorem sd_collect (n t1 l1 c1 d1 t2 l2 c2 d2 TC1 TC2 RF SF ZT V Zmax X1F CF GF N1 N2 p q gw gm P
      P2m1 tw cap PF pb S : ℕ) (Zf : ℕ → ℤ) (tcf1 tcf2 X1f X2f Bf Af Bbf : ℕ → ℕ)
    (E : ℕ → ℕ → ℕ → ℤ) (sα c01 c02 : ℤ) (σ x5 : St) (c : ℝ)
    (hdis1 : t1 + l1 ≤ c1 ∨ c1 + d1 ≤ t1) (hn11 : t1 + l1 ≤ n) (hn12 : c1 + d1 ≤ n)
    (hdis2 : t2 + l2 ≤ c2 ∨ c2 + d2 ≤ t2) (hn21 : t2 + l2 ≤ n) (hn22 : c2 + d2 ≤ n)
    (hdj : ∀ j, (t1 ≤ j ∧ j < t1 + l1 ∨ c1 ≤ j ∧ j < c1 + d1) →
      ¬ (t2 ≤ j ∧ j < t2 + l2 ∨ c2 ≤ j ∧ j < c2 + d2))
    (hE : ∀ k1 k2 j, E k1 k2 j = hv t1 l1 c1 d1 (tcf1 k1) (k1 % 2 ^ d1) j +
      hv t2 l2 c2 d2 (tcf2 k2) (k2 % 2 ^ d2) j) (hn0 : 0 < n) (htw : tw ≤ 1) (hp : 0 < p)
    (hX1F : 2 ≤ X1F) (hCF : 2 ≤ CF) (hGF : 2 ≤ GF) (hRF : 2 ≤ RF) (hSF : 2 ≤ SF) (hZT : 2 ≤ ZT)
    (hTC1 : 2 ≤ TC1) (hTC2 : 2 ≤ TC2)
    (kX1F : X1F < K) (kCF : CF < K) (kGF : GF < K) (kRF : RF < K) (kSF : SF < K) (kZT : ZT < K)
    (kPF : PF < K) (kTC1 : TC1 < K) (kTC2 : TC2 < K)
    (a3 : X1F ≠ RF) (a4 : X1F ≠ SF) (a6 : X1F ≠ PF) (b5 : CF ≠ PF) (c4' : GF ≠ PF) (a5 : X1F ≠ ZT) (a7 : X1F ≠ TC1) (a9 : X1F ≠ TC2)
    (b2 : CF ≠ RF) (b3 : CF ≠ SF) (b4 : CF ≠ ZT) (b6 : CF ≠ TC1) (b9 : CF ≠ TC2)
    (c1' : GF ≠ RF) (c2' : GF ≠ SF) (c3' : GF ≠ ZT) (c5' : GF ≠ TC1) (c9 : GF ≠ TC2)
    (d1' : RF ≠ SF) (d2' : RF ≠ ZT) (d3' : RF ≠ PF) (d4' : RF ≠ TC1) (d9 : RF ≠ TC2)
    (e1 : SF ≠ ZT) (e2 : SF ≠ PF) (e3 : SF ≠ TC1) (e9 : SF ≠ TC2)
    (hPF1 : PF ≠ 1)
    (hZf : ∀ j, σ ZT j = Zf j) (hZ : ∀ j, |Zf j| ≤ Zmax)
    (htc1 : ∀ k < N1, σ TC1 (k / 2 ^ d1) = tcf1 k ∧ tcf1 k < 3 ^ l1)
    (htc2 : ∀ k < N2, σ TC2 (k / 2 ^ d2) = tcf2 k ∧ tcf2 k < 3 ^ l2)
    (hR0 : ∀ i, σ RF i = 0)
    (hX1 : ∀ k < N1, (hkey Zf t1 l1 c1 d1 (tcf1 k) (k % 2 ^ d1) * sα + c01) % (p : ℤ) = X1f k)
    (hX2 : ∀ k < N2, (hkey Zf t2 l2 c2 d2 (tcf2 k) (k % 2 ^ d2) * sα + c02) % (p : ℤ) = X2f k)
    (hA : ∀ k < N2, ((gw : ℤ) - (tnz l2 (tcf2 k) : ℤ) * gm) * P + ((P : ℤ) - (X2f k : ℤ) / q) % P
      = Af k)
    (hB : ∀ k < N2, ((gw : ℤ) - (tnz l2 (tcf2 k) : ℤ) * gm) * P +
      ((P2m1 : ℤ) - (X2f k : ℤ) / q) % P = Bbf k)
    (hKV2 : ∀ k < N2, |hkey Zf t2 l2 c2 d2 (tcf2 k) (k % 2 ^ d2)| + |sα| +
      |hkey Zf t2 l2 c2 d2 (tcf2 k) (k % 2 ^ d2) * sα| + |c02| + p + q + tnz l2 (tcf2 k) + gm +
      tnz l2 (tcf2 k) * gm + gw + |(gw : ℤ) - (tnz l2 (tcf2 k) : ℤ) * gm| + P +
      |((gw : ℤ) - (tnz l2 (tcf2 k) : ℤ) * gm) * P| + P2m1 + Af k + Bbf k + X2f k + N1 +
      2 * N2 + 2 + tw ≤ V)
    (hBN : ∀ k < N2, (Af k + Bbf k + 2) * N1 + Af k + Bbf k + 2 * p + q + 2 + X1F + GF ≤ V)
    (hcapV : cap ≤ V) (hN2V : N1 + 2 * N2 + 2 ≤ V)
    (hVW : wordLen (V : ℤ) ≤ Wb)
    (hV : 3 ^ l1 + 2 ^ d1 + 3 ^ l2 + 2 ^ d2 + N1 + N2 + n + cap * n + RF + SF + ZT + TC1 + TC2 +
      Zmax + 4 + 2 * (n * Zmax) + 2 * n + X1F + CF + GF + P + t1 + l1 + c1 + d1 + t2 + l2 + c2 +
      d2 + PF + pb + 20 + gm ≤ V)
    (hPFV : ∀ i, |σ PF i| ≤ V)
    (hP0 : σ PF pb = ((2 ^ d1 : ℕ) : ℤ)) (hP1 : σ PF (pb + 1) = t1) (hP2 : σ PF (pb + 2) = l1)
    (hP3 : σ PF (pb + 3) = c1) (hP4 : σ PF (pb + 4) = d1) (hP5 : σ PF (pb + 5) = sα)
    (hP7 : σ PF (pb + 7) = N1) (hP8 : σ PF (pb + 8) = ((2 ^ d2 : ℕ) : ℤ))
    (hP9 : σ PF (pb + 9) = t2) (hP10 : σ PF (pb + 10) = l2) (hP11 : σ PF (pb + 11) = c2)
    (hP12 : σ PF (pb + 12) = d2) (hP13 : σ PF (pb + 13) = c02)
    (hP15 : σ PF (pb + 15) = ((2 * N2 : ℕ) : ℤ)) (hP16 : σ PF (pb + 16) = gw)
    (hG0 : σ PF 0 = p) (hG1 : σ PF 1 = q) (hG2 : σ PF 2 = P)
    (hG3 : σ PF 3 = P2m1) (hG4 : σ PF 4 = tw) (hG5 : σ PF 5 = n)
    (h11 : σ 1 11 = 1) (h12 : σ 1 12 = 2) (h13 : σ 1 13 = 3) (h44 : σ 1 44 = 0)
    (h99 : σ 1 99 = PF)
    (hSdef : scnt N1 N2 tw Bf Af Bbf = S) (hle : S ≤ cap)
    (q5 : ∀ r, r ∈ [0, 11, 12, 13, 44, 99] → x5 1 r = σ 1 r)
    (f5 : ∀ t i, t ≠ 1 → t ≠ X1F → t ≠ CF → t ≠ GF → t ≠ SF → x5 t i = σ t i)
    (hX1x : ∀ k < N1, x5 X1F k = X1f k) (hCx : ∀ b, x5 CF b = (blist Bf N1 b).length)
    (hGx : ∀ b j, j < (blist Bf N1 b).length → x5 GF (b * N1 + j) = (blist Bf N1 b).getD j 0)
    (hc : (((2 * N2 + S : ℕ) : ℝ) + 1) * ((108 * (n : ℝ) + 250) * U K Wb) +
      (((12 + 2 * 22 : ℕ) : ℝ)) * U K Wb + 2 * U K Wb ≤ c) :
    Sem K Wb low (.seq (.ops (setOps (sideS3 TC1 TC2 X1F CF GF RF SF ZT gm) ++ ldOps (sideL3 pb)))
          (.seq colS (.ops (stOps [(42, pb + 18)])))) x5 (fun y =>
      (y 1 0 = if cap < S then 1 else σ 1 0) ∧
      (S ≤ cap →
        (∀ i, y RF i = recF n E (pairs N1 N2 Bf Af Bbf (decide (tw = 1))
          (fun k1 k2 => decide ((X1f k1 + X2f k2) % p < q))) i) ∧
        y PF (pb + 18) = (pairs N1 N2 Bf Af Bbf (decide (tw = 1))
          (fun k1 k2 => decide ((X1f k1 + X2f k2) % p < q))).length) ∧
      (∀ t i, t ≠ 1 → t ≠ X1F → t ≠ CF → t ≠ GF → t ≠ RF → t ≠ SF → t ≠ PF → y t i = σ t i) ∧
      (∀ i, i ≠ pb + 18 → y PF i = σ PF i) ∧ |y PF (pb + 18)| ≤ V ∧
      (∀ r ∈ [11, 12, 13, 44, 99], y 1 r = σ 1 r)) c := by
  have hU := U_nonneg (K := K) Wb
  have nX1F := sd_ne1 hX1F
  have nCF := sd_ne1 hCF
  have nGF := sd_ne1 hGF
  have nRF := sd_ne1 hRF
  have nZT := sd_ne1 hZT
  have nTC1 := sd_ne1 hTC1
  have nTC2 := sd_ne1 hTC2
  obtain ⟨-, -, vColh, hPV, -, -, v6⟩ := sd_vb l1 d1 l2 d2 N1 N2 n cap RF SF ZT TC1 TC2 Zmax X1F
    CF GF P t1 c1 t2 c2 PF pb gm V hV
  have hPFx5 : ∀ i, x5 PF i = σ PF i := fun i =>
    f5 PF i hPF1 a6.symm b5.symm c4'.symm e2.symm
  have hl1n : l1 ≤ n := le_trans (Nat.le_add_left _ _) hn11
  have hd1n : d1 ≤ n := le_trans (Nat.le_add_left _ _) hn12
  have hl2n : l2 ≤ n := le_trans (Nat.le_add_left _ _) hn21
  have hd2n : d2 ≤ n := le_trans (Nat.le_add_left _ _) hn22
  have hSn : S * n ≤ cap * n := Nat.mul_le_mul_right _ hle
  have hcn : cap ≤ cap * n := Nat.le_mul_of_pos_right _ hn0
  obtain ⟨vC1, vC2, vC3⟩ := sd_vb2 l1 d1 l2 d2 N1 N2 n cap RF SF ZT TC1 TC2 Zmax X1F CF GF P t1 c1
    t2 c2 PF pb gm V S hV hSn hcn hle
  refine Sem.budget (sd_step6 TC1 TC2 X1F CF GF RF SF ZT gm PF V pb σ x5 hPF1 kPF hVW hPV
    (by rw [q5 99 (by simp), h99]) v6 hPFV hPFx5) ?_
  rintro x6 ⟨hS6, hL6, hr6, hf6⟩
  have q6 : ∀ r, r ∈ [0, 11, 12, 13, 44, 99] → x6 1 r = σ 1 r := fun r hr => by
    obtain ⟨u1, u2, u3⟩ := sd_q3 TC1 TC2 X1F CF GF RF SF ZT gm pb r hr
    rw [← q5 r hr]; exact hr6 r u1 u2 u3
  have f6 : ∀ t i, t ≠ 1 → t ≠ X1F → t ≠ CF → t ≠ GF → t ≠ SF → x6 t i = σ t i :=
    fun t i h1 h2 h3 h4 h5 => by rw [hf6 t i h1, f5 t i h1 h2 h3 h4 h5]
  set bk : ℕ → ℕ := fun u => if u % 2 = 0 then Af (u / 2) else Bbf (u / 2) with hbk
  set cntv : ℕ → ℕ := fun u => (blist Bf N1 (bk u)).length * (if u % 2 = 0 then 1 else tw)
    with hcntv
  set surv : ℕ → ℕ → Bool := fun k1 k2 => decide ((X1f k1 + X2f k2) % p < q) with hsurv
  have hSsum : S = ∑ u ∈ Finset.range (2 * N2), cntv u := by rw [← hSdef, scnt_eq_sum]
  have hsum1 : ∑ u ∈ Finset.range (2 * N2), (1 + cntv u) = 2 * N2 + S := by
    rw [Finset.sum_add_distrib, hSsum]; simp
  have hX1p : ∀ k < N1, X1f k < p := fun k hk => by
    have h1 := hX1 k hk
    have h2 := Int.emod_lt_of_pos (hkey Zf t1 l1 c1 d1 (tcf1 k) (k % 2 ^ d1) * sα + c01)
      (by exact_mod_cast hp : (0 : ℤ) < p)
    rw [h1] at h2; exact_mod_cast h2
  refine Sem.budget (c₁ := (((2 * N2 + S : ℕ) : ℝ) + 1) * ((108 * (n : ℝ) + 250) * U K Wb))
    (Sem.cost_mono (Sem_col (K := K) (Wb := Wb) (low := low) n t1 l1 c1 d1 t2 l2 c2 d2
    TC1 TC2 RF SF ZT V Zmax X1F CF GF N1 N2 p q gw gm P P2m1 tw S Zf tcf1 tcf2 X1f X2f Bf Af Bbf bk
    cntv surv E sα c02 x6 hdis1 hn11 hn12 hdis2 hn21 hn22 hdj hE hn0 (fun u => rfl) (fun u => rfl)
    (fun _ _ => rfl) htw hSsum hRF kRF hSF kSF hZT kZT hTC1 kTC1 hTC2 kTC2 hX1F kX1F hGF kGF hCF kCF
    d2' d9 d1' b2.symm a3.symm c1'.symm d4' e1 b3.symm e9 a4.symm c2'.symm e3
    (fun j => by rw [f6 ZT j nZT a5.symm b4.symm c3'.symm e1.symm, hZf]) hZ
    (fun k hk => by rw [hf6 X1F k nX1F, hX1x k hk]) hX1p hp
    (fun k hk => by rw [f6 TC1 _ nTC1 a7.symm b6.symm c5'.symm e3.symm]; exact htc1 k hk)
    (fun k hk => by rw [f6 TC2 _ nTC2 a9.symm b9.symm c9.symm e9.symm]; exact htc2 k hk)
    (fun b => by rw [hf6 CF b nCF, hCx])
    (fun b j hj => by rw [hf6 GF _ nGF, hGx b j hj])
    (fun i => by rw [f6 RF i nRF a3.symm b2.symm c1'.symm d1', hR0])
    hX2 hA hB
    (fun k hk => by
      have h := hKV2 k hk
      have a : (0 : ℤ) ≤ tw := by positivity
      linarith only [h, a]) hBN hN2V hVW vColh vC1 vC2 vC3
    (by rw [q6 11 (by simp), h11]) (by rw [q6 12 (by simp), h12]) (by rw [q6 13 (by simp), h13])
    (by rw [q6 44 (by simp), h44]) (hS6 (76, ZT) (by simp [sideS3]))
    (by rw [hL6 (52, pb) (by simp [sideL3]), hP0]) (hS6 (53, TC1) (by simp [sideS3]))
    (by rw [hL6 (54, pb + 1) (by simp [sideL3]), hP1]) (by rw [hL6 (55, pb + 2) (by simp [sideL3]), hP2])
    (by rw [hL6 (56, pb + 3) (by simp [sideL3]), hP3]) (by rw [hL6 (57, pb + 4) (by simp [sideL3]), hP4])
    (by rw [hL6 (58, pb + 8) (by simp [sideL3]), hP8]) (hS6 (59, TC2) (by simp [sideS3]))
    (by rw [hL6 (84, pb + 9) (by simp [sideL3]), hP9]) (by rw [hL6 (85, pb + 10) (by simp [sideL3]), hP10])
    (by rw [hL6 (86, pb + 11) (by simp [sideL3]), hP11])
    (by rw [hL6 (87, pb + 12) (by simp [sideL3]), hP12])
    (hS6 (42, 0) (by simp [sideS3])) (by rw [hL6 (47, 5) (by simp [sideL3]), hG5])
    (hS6 (50, RF) (by simp [sideS3])) (hS6 (19, SF) (by simp [sideS3]))
    (by rw [hL6 (21, pb + 5) (by simp [sideL3]), hP5]) (by rw [hL6 (22, pb + 13) (by simp [sideL3]), hP13])
    (by rw [hL6 (23, 0) (by simp [sideL3]), hG0]) (hS6 (24, X1F) (by simp [sideS3]))
    (by rw [hL6 (26, 1) (by simp [sideL3]), hG1]) (hS6 (30, CF) (by simp [sideS3]))
    (by rw [hL6 (32, pb + 7) (by simp [sideL3]), hP7]) (hS6 (33, GF) (by simp [sideS3]))
    (by rw [hL6 (34, pb + 16) (by simp [sideL3]), hP16]) (hS6 (35, gm) (by simp [sideS3]))
    (by rw [hL6 (36, 2) (by simp [sideL3]), hG2]) (by rw [hL6 (37, 3) (by simp [sideL3]), hG3])
    (by rw [hL6 (38, 4) (by simp [sideL3]), hG4]) (hS6 (2, 0) (by simp [sideS3]))
    (by rw [hL6 (81, pb + 15) (by simp [sideL3]), hP15]) (hS6 (83, 0) (by simp [sideS3]))
    (by rw [hL6 (79, pb + 15) (by simp [sideL3]), hP15]))
    (by
      rw [hsum1]
      exact cost_col _ n l1 d1 l2 d2 (2 * N2 + S) hU (by exact_mod_cast hl1n)
        (by exact_mod_cast hd1n) (by exact_mod_cast hl2n)
        (by exact_mod_cast hd2n) (by positivity) (by positivity) (by positivity)
        (by positivity))) ?_
  rintro x7 ⟨y42, yRF, yfr, yreg⟩
  have hfl : (List.range (2 * N2)).flatMap (fun u => part N1 Bf bk surv u (cntv u)) =
      pairs N1 N2 Bf Af Bbf (decide (tw = 1)) surv := col_pairs N1 N2 Bf Af Bbf tw htw surv
  have hlen : ((List.range (2 * N2)).flatMap (fun u => part N1 Bf bk surv u (cntv u))).length ≤ S := by
    rw [List.length_flatMap, hSsum]
    exact sum_map_range_le _ _ (fun u => part_length_le _ _ _ _ _ _) _
  have q7 : ∀ r, r ∈ [0, 11, 12, 13, 44, 99] → x7 1 r = σ 1 r := fun r hr => by
    rw [yreg r (sd_qcol r hr), q6 r hr]
  refine Sem_st PF V [(42, pb + 18)] x7 _ _ hPF1 kPF hVW hPV (by rw [q7 99 (by simp), h99])
    (by simp) (by simp) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨by omega, ?_⟩
    rw [y42, abs_of_nonneg (by positivity)]
    exact_mod_cast hlen.trans (hle.trans hcapV)
  · simp only [List.length_singleton, Nat.cast_one]
    linarith only [hc]
  · intro y s1 s2 s3 s4
    have s1' : y PF (pb + 18) = x7 1 42 := s1 (42, pb + 18) (by simp)
    refine ⟨?_, fun _ => ⟨fun i => ?_, by rw [s1', y42, hfl]⟩, fun t i h1 h2 h3 h4 h5 h6 h7 => ?_,
      fun i hi => ?_, ?_, fun r hr => ?_⟩
    · rw [s4 0 (by norm_num), q7 0 (by simp), if_neg (not_lt.mpr hle)]
    · rw [s3 RF i nRF d3', yRF i, hfl]
    · rw [s3 t i h1 h7, yfr t i h1 h5 h6, f6 t i h1 h2 h3 h4 h6]
    · rw [s2 i (by simpa using hi), yfr PF i hPF1 d3'.symm e2.symm, hf6 PF i hPF1, hPFx5]
    · rw [s1', y42, abs_of_nonneg (by positivity)]
      exact_mod_cast hlen.trans (hle.trans hcapV)
    · obtain ⟨u1, -, u3⟩ := sd_r5 r hr
      rw [s4 r u1, q7 r u3]

set_option maxHeartbeats 0 in
theorem Sem_side (n t1 l1 c1 d1 t2 l2 c2 d2 TC1 TC2 RF SF ZT V Zmax X1F CF GF N1 N2 p q gw gm P
      P2m1 tw cap PF pb : ℕ) (Zf : ℕ → ℤ) (tcf1 tcf2 X1f X2f Bf Af Bbf : ℕ → ℕ)
    (E : ℕ → ℕ → ℕ → ℤ) (sα c01 c02 : ℤ) (σ : St)
    (hdis1 : t1 + l1 ≤ c1 ∨ c1 + d1 ≤ t1) (hn11 : t1 + l1 ≤ n) (hn12 : c1 + d1 ≤ n)
    (hdis2 : t2 + l2 ≤ c2 ∨ c2 + d2 ≤ t2) (hn21 : t2 + l2 ≤ n) (hn22 : c2 + d2 ≤ n)
    (hdj : ∀ j, (t1 ≤ j ∧ j < t1 + l1 ∨ c1 ≤ j ∧ j < c1 + d1) →
      ¬ (t2 ≤ j ∧ j < t2 + l2 ∨ c2 ≤ j ∧ j < c2 + d2))
    (hE : ∀ k1 k2 j, E k1 k2 j = hv t1 l1 c1 d1 (tcf1 k1) (k1 % 2 ^ d1) j +
      hv t2 l2 c2 d2 (tcf2 k2) (k2 % 2 ^ d2) j) (hn0 : 0 < n) (htw : tw ≤ 1) (hp : 0 < p)
    (hfr : [X1F, CF, GF, RF, SF, ZT, PF, TC1].Nodup ∧ [X1F, CF, GF, RF, SF, ZT, PF, TC2].Nodup)
    (hfr2 : 2 ≤ X1F ∧ 2 ≤ CF ∧ 2 ≤ GF ∧ 2 ≤ RF ∧ 2 ≤ SF ∧ 2 ≤ ZT ∧ 2 ≤ PF ∧ 2 ≤ TC1 ∧ 2 ≤ TC2)
    (hfrK : X1F < K ∧ CF < K ∧ GF < K ∧ RF < K ∧ SF < K ∧ ZT < K ∧ PF < K ∧ TC1 < K ∧ TC2 < K)
    (hZf : ∀ j, σ ZT j = Zf j) (hZ : ∀ j, |Zf j| ≤ Zmax)
    (htc1 : ∀ k < N1, σ TC1 (k / 2 ^ d1) = tcf1 k ∧ tcf1 k < 3 ^ l1)
    (htc2 : ∀ k < N2, σ TC2 (k / 2 ^ d2) = tcf2 k ∧ tcf2 k < 3 ^ l2)
    (hC0 : ∀ b, σ CF b = 0) (hR0 : ∀ i, σ RF i = 0)
    (hX1 : ∀ k < N1, (hkey Zf t1 l1 c1 d1 (tcf1 k) (k % 2 ^ d1) * sα + c01) % (p : ℤ) = X1f k)
    (hBf : ∀ k < N1, (X1f k : ℤ) / (q : ℤ) + (tnz l1 (tcf1 k) : ℤ) * P = Bf k)
    (hX2 : ∀ k < N2, (hkey Zf t2 l2 c2 d2 (tcf2 k) (k % 2 ^ d2) * sα + c02) % (p : ℤ) = X2f k)
    (hA : ∀ k < N2, ((gw : ℤ) - (tnz l2 (tcf2 k) : ℤ) * gm) * P + ((P : ℤ) - (X2f k : ℤ) / q) % P
      = Af k)
    (hB : ∀ k < N2, ((gw : ℤ) - (tnz l2 (tcf2 k) : ℤ) * gm) * P +
      ((P2m1 : ℤ) - (X2f k : ℤ) / q) % P = Bbf k)
    (hKV1 : ∀ k < N1, |hkey Zf t1 l1 c1 d1 (tcf1 k) (k % 2 ^ d1)| + |sα| +
      |hkey Zf t1 l1 c1 d1 (tcf1 k) (k % 2 ^ d1) * sα| + |c01| + p + q +
      tnz l1 (tcf1 k) * P + tnz l1 (tcf1 k) + P + Bf k * N1 + N1 + X1f k ≤ V)
    (hKV2 : ∀ k < N2, |hkey Zf t2 l2 c2 d2 (tcf2 k) (k % 2 ^ d2)| + |sα| +
      |hkey Zf t2 l2 c2 d2 (tcf2 k) (k % 2 ^ d2) * sα| + |c02| + p + q + tnz l2 (tcf2 k) + gm +
      tnz l2 (tcf2 k) * gm + gw + |(gw : ℤ) - (tnz l2 (tcf2 k) : ℤ) * gm| + P +
      |((gw : ℤ) - (tnz l2 (tcf2 k) : ℤ) * gm) * P| + P2m1 + Af k + Bbf k + X2f k + N1 +
      2 * N2 + 2 + tw ≤ V)
    (hBN : ∀ k < N2, (Af k + Bbf k + 2) * N1 + Af k + Bbf k + 2 * p + q + 2 + X1F + GF ≤ V)
    (hcV : (N2 + 1) * (N1 + N1 * tw) + cap ≤ V) (hN2V : N1 + 2 * N2 + 2 ≤ V)
    (hVW : wordLen (V : ℤ) ≤ Wb)
    (hV : 3 ^ l1 + 2 ^ d1 + 3 ^ l2 + 2 ^ d2 + N1 + N2 + n + cap * n + RF + SF + ZT + TC1 + TC2 +
      Zmax + 4 + 2 * (n * Zmax) + 2 * n + X1F + CF + GF + P + t1 + l1 + c1 + d1 + t2 + l2 + c2 +
      d2 + PF + pb + 20 + gm ≤ V)
    (hPFV : ∀ i, |σ PF i| ≤ V)
    (hP0 : σ PF pb = ((2 ^ d1 : ℕ) : ℤ)) (hP1 : σ PF (pb + 1) = t1) (hP2 : σ PF (pb + 2) = l1)
    (hP3 : σ PF (pb + 3) = c1) (hP4 : σ PF (pb + 4) = d1) (hP5 : σ PF (pb + 5) = sα)
    (hP6 : σ PF (pb + 6) = c01) (hP7 : σ PF (pb + 7) = N1) (hP8 : σ PF (pb + 8) = ((2 ^ d2 : ℕ) : ℤ))
    (hP9 : σ PF (pb + 9) = t2) (hP10 : σ PF (pb + 10) = l2) (hP11 : σ PF (pb + 11) = c2)
    (hP12 : σ PF (pb + 12) = d2) (hP13 : σ PF (pb + 13) = c02) (hP14 : σ PF (pb + 14) = N2)
    (hP15 : σ PF (pb + 15) = ((2 * N2 : ℕ) : ℤ)) (hP16 : σ PF (pb + 16) = gw)
    (hP17 : σ PF (pb + 17) = cap) (hG0 : σ PF 0 = p) (hG1 : σ PF 1 = q) (hG2 : σ PF 2 = P)
    (hG3 : σ PF 3 = P2m1) (hG4 : σ PF 4 = tw) (hG5 : σ PF 5 = n) (hpb : 6 ≤ pb)
    (h11 : σ 1 11 = 1) (h12 : σ 1 12 = 2) (h13 : σ 1 13 = 3) (h44 : σ 1 44 = 0)
    (h99 : σ 1 99 = PF) :
    Sem K Wb low (sideS pb TC1 TC2 X1F CF GF RF SF ZT gm) σ (fun y =>
      (y 1 0 = if cap < scnt N1 N2 tw Bf Af Bbf then 1 else σ 1 0) ∧
      (scnt N1 N2 tw Bf Af Bbf ≤ cap →
        (∀ i, y RF i = recF n E (pairs N1 N2 Bf Af Bbf (decide (tw = 1))
          (fun k1 k2 => decide ((X1f k1 + X2f k2) % p < q))) i) ∧
        y PF (pb + 18) = (pairs N1 N2 Bf Af Bbf (decide (tw = 1))
          (fun k1 k2 => decide ((X1f k1 + X2f k2) % p < q))).length) ∧
      (∀ t i, t ≠ 1 → t ≠ X1F → t ≠ CF → t ≠ GF → t ≠ RF → t ≠ SF → t ≠ PF → y t i = σ t i) ∧
      (∀ i, i ≠ pb + 18 → y PF i = σ PF i) ∧ |y PF (pb + 18)| ≤ V ∧
      (∀ r ∈ [11, 12, 13, 44, 99], y 1 r = σ 1 r))
      (sideCost K Wb n N1 N2 (scnt N1 N2 tw Bf Af Bbf) cap) := by
  have hU := U_nonneg (K := K) Wb
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false,
    List.nodup_nil, and_true] at hfr
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, ⟨b1, b2, b3, b4, b5, b6⟩, ⟨c1', c2', c3', c4', c5'⟩,
    ⟨d1', d2', d3', d4'⟩, ⟨e1, e2, e3⟩, ⟨f1, f2⟩, g1⟩ := hfr.1
  obtain ⟨⟨-, -, -, -, -, -, a9⟩, ⟨-, -, -, -, -, b9⟩, ⟨-, -, -, -, c9⟩, ⟨-, -, -, d9⟩, ⟨-, -, e9⟩,
    ⟨-, f9⟩, g9⟩ := hfr.2
  obtain ⟨hX1F, hCF, hGF, hRF, hSF, hZT, hPF, hTC1, hTC2⟩ := hfr2
  obtain ⟨kX1F, kCF, kGF, kRF, kSF, kZT, kPF, kTC1, kTC2⟩ := hfrK
  have hPF1 : PF ≠ 1 := sd_ne1 hPF
  have nX1F := sd_ne1 hX1F
  have nCF := sd_ne1 hCF
  have nGF := sd_ne1 hGF
  have nSF := sd_ne1 hSF
  have nZT := sd_ne1 hZT
  have nTC1 := sd_ne1 hTC1
  have nTC2 := sd_ne1 hTC2
  obtain ⟨vIns, vCnt, -, hPV, v1, v3, -⟩ := sd_vb l1 d1 l2 d2 N1 N2 n cap RF SF ZT TC1 TC2 Zmax X1F
    CF GF P t1 c1 t2 c2 PF pb gm V hV
  have hl1n : l1 ≤ n := le_trans (Nat.le_add_left _ _) hn11
  have hd1n : d1 ≤ n := le_trans (Nat.le_add_left _ _) hn12
  have hl2n : l2 ≤ n := le_trans (Nat.le_add_left _ _) hn21
  have hd2n : d2 ≤ n := le_trans (Nat.le_add_left _ _) hn22
  generalize hSdef : scnt N1 N2 tw Bf Af Bbf = S
  have hSle : S ≤ N2 * (N1 + N1 * tw) := by
    rw [← hSdef, scnt]
    calc _ ≤ ∑ _k ∈ Finset.range N2, (N1 + N1 * tw) :=
          Finset.sum_le_sum fun k _ => Nat.add_le_add (blist_length_le _ _ _)
            (Nat.mul_le_mul_right _ (blist_length_le _ _ _))
      _ = _ := by simp
  have hCpos : 0 ≤ (108 * (n : ℝ) + 250) * U K Wb := by positivity
  have hcV' : (N2 + 1) * (N1 + N1 * tw) ≤ V := le_trans (Nat.le_add_right _ _) hcV
  have hSV : S ≤ V := le_trans (le_trans hSle (Nat.mul_le_mul_right _ (Nat.le_succ _))) hcV'
  have hcapV : cap ≤ V := le_trans (Nat.le_add_left _ _) hcV

  refine Sem.budget (sd_step1 TC1 X1F CF GF SF ZT PF V pb σ hPF1 kPF hVW hPV h99 v1 hPFV) ?_
  rintro x1 ⟨hS1, hL1, hr1, hf1⟩
  have q1 : ∀ r, r ∈ [0, 11, 12, 13, 44, 99] → x1 1 r = σ 1 r := fun r hr => by
    obtain ⟨u1, u2, u3⟩ := sd_q1 TC1 X1F CF GF SF ZT pb r hr
    exact hr1 r u1 u2 u3

  refine Sem.budget (c₁ := ((N1 : ℝ) + 1) * ((108 * (n : ℝ) + 250) * U K Wb))
    (Sem.cost_mono (Sem_ins (K := K) (Wb := Wb) (low := low) n t1 l1 c1 d1 N1 TC1 SF ZT V Zmax X1F CF GF
    p q P Zf tcf1 X1f Bf sα c01 x1 hdis1 hn11 hn12 hSF kSF hZT kZT hTC1 kTC1 hX1F kX1F hCF kCF hGF
    kGF e1 e3 (Ne.symm a4) (Ne.symm b3) (Ne.symm c2') (Ne.symm a5) (Ne.symm b4) (Ne.symm c3') (Ne.symm a7) (Ne.symm b6) (Ne.symm c5') a1 a2
    (Ne.symm b1)
    (fun j => by rw [hf1 ZT j nZT, hZf]) hZ
    (fun k hk => by rw [hf1 TC1 _ nTC1]; exact htc1 k hk)
    (fun b => by rw [hf1 CF b nCF, hC0]) hX1 hBf hKV1 hVW vIns
    (by rw [q1 11 (by simp), h11]) (by rw [q1 12 (by simp), h12]) (by rw [q1 13 (by simp), h13])
    (by rw [q1 44 (by simp), h44])
    (hS1 (67, SF) (by simp [sideS1])) (hS1 (76, ZT) (by simp [sideS1]))
    (by rw [hL1 (91, pb) (by simp [sideL1]), hP0]) (hS1 (92, TC1) (by simp [sideS1]))
    (by rw [hL1 (93, pb + 1) (by simp [sideL1]), hP1]) (by rw [hL1 (94, pb + 2) (by simp [sideL1]), hP2])
    (by rw [hL1 (95, pb + 3) (by simp [sideL1]), hP3]) (by rw [hL1 (96, pb + 4) (by simp [sideL1]), hP4])
    (hS1 (97, 0) (by simp [sideS1])) (by rw [hL1 (21, pb + 5) (by simp [sideL1]), hP5])
    (by rw [hL1 (22, pb + 6) (by simp [sideL1]), hP6]) (by rw [hL1 (23, 0) (by simp [sideL1]), hG0])
    (hS1 (24, X1F) (by simp [sideS1])) (by rw [hL1 (26, 1) (by simp [sideL1]), hG1])
    (by rw [hL1 (28, 2) (by simp [sideL1]), hG2]) (hS1 (30, CF) (by simp [sideS1]))
    (by rw [hL1 (32, pb + 7) (by simp [sideL1]), hP7]) (hS1 (33, GF) (by simp [sideS1]))
    (hS1 (90, 0) (by simp [sideS1])) (by rw [hL1 (16, pb + 7) (by simp [sideL1]), hP7]))
    (cost_pass _ n l1 d1 N1 13 hU (by exact_mod_cast hl1n)
      (by exact_mod_cast hd1n) (by positivity) (by positivity) (by norm_num))) ?_
  rintro x2 ⟨i1, i2, i3, i4, i5⟩
  have q2 : ∀ r, r ∈ [0, 11, 12, 13, 44, 99] → x2 1 r = σ 1 r := fun r hr => by
    rw [i5 r (sd_qins r hr), q1 r hr]
  have f2 : ∀ t i, t ≠ 1 → t ≠ X1F → t ≠ CF → t ≠ GF → t ≠ SF → x2 t i = σ t i :=
    fun t i h1 h2 h3 h4 h5 => by rw [i4 t i h1 h2 h3 h4 h5, hf1 t i h1]
  have hPFx2 : ∀ i, x2 PF i = σ PF i := fun i => f2 PF i hPF1 (Ne.symm a6) (Ne.symm b5) (Ne.symm c4') (Ne.symm e2)

  refine Sem.budget (sd_step3 TC2 CF SF ZT gm PF V pb σ x2 hPF1 kPF hVW hPV
    (by rw [q2 99 (by simp), h99]) v3 hPFV hPFx2) ?_
  rintro x3 ⟨hS3, hL3, hr3, hf3⟩
  have q3 : ∀ r, r ∈ [0, 11, 12, 13, 44, 99] → x3 1 r = σ 1 r := fun r hr => by
    obtain ⟨u1, u2, u3⟩ := sd_q2 TC2 CF SF ZT gm pb r hr
    rw [← q2 r hr]; exact hr3 r u1 u2 u3

  refine Sem.budget (c₁ := ((N2 : ℝ) + 1) * ((108 * (n : ℝ) + 250) * U K Wb))
    (Sem.cost_mono (Sem_cnt (K := K) (Wb := Wb) (low := low) n t2 l2 c2 d2 N1 N2 TC2 SF ZT V Zmax CF p q
    gw gm P P2m1 tw Zf tcf2 X2f Af Bbf Bf sα c02 x3 hdis2 hn21 hn22 hSF kSF hZT kZT hTC2 kTC2 hCF kCF
    e1 e9 (Ne.symm b3)
    (fun j => by rw [hf3 ZT j nZT, f2 ZT j nZT (Ne.symm a5) (Ne.symm b4) (Ne.symm c3') (Ne.symm e1), hZf]) hZ
    (fun k hk => by
      rw [hf3 TC2 _ nTC2, f2 TC2 _ nTC2 (Ne.symm a9) (Ne.symm b9) (Ne.symm c9) (Ne.symm e9)]
      exact htc2 k hk)
    (fun b => by rw [hf3 CF b nCF, i2]) hX2 hA hB
    (fun k hk => by
      have h := hKV2 k hk
      have a : (0 : ℤ) ≤ N1 := by positivity
      have b : (0 : ℤ) ≤ N2 := by positivity
      linarith only [h, a, b]) hcV' hVW vCnt
    (by rw [q3 11 (by simp), h11]) (by rw [q3 12 (by simp), h12]) (by rw [q3 13 (by simp), h13])
    (by rw [q3 44 (by simp), h44])
    (hS3 (67, SF) (by simp [sideS2])) (hS3 (76, ZT) (by simp [sideS2]))
    (by rw [hL3 (91, pb + 8) (by simp [sideL2]), hP8]) (hS3 (92, TC2) (by simp [sideS2]))
    (by rw [hL3 (93, pb + 9) (by simp [sideL2]), hP9]) (by rw [hL3 (94, pb + 10) (by simp [sideL2]), hP10])
    (by rw [hL3 (95, pb + 11) (by simp [sideL2]), hP11])
    (by rw [hL3 (96, pb + 12) (by simp [sideL2]), hP12])
    (hS3 (97, 0) (by simp [sideS2])) (by rw [hL3 (21, pb + 5) (by simp [sideL2]), hP5])
    (by rw [hL3 (22, pb + 13) (by simp [sideL2]), hP13]) (by rw [hL3 (23, 0) (by simp [sideL2]), hG0])
    (by rw [hL3 (26, 1) (by simp [sideL2]), hG1]) (hS3 (30, CF) (by simp [sideS2]))
    (by rw [hL3 (34, pb + 16) (by simp [sideL2]), hP16]) (hS3 (35, gm) (by simp [sideS2]))
    (by rw [hL3 (36, 2) (by simp [sideL2]), hG2]) (by rw [hL3 (37, 3) (by simp [sideL2]), hG3])
    (by rw [hL3 (38, 4) (by simp [sideL2]), hG4]) (hS3 (39, 0) (by simp [sideS2]))
    (hS3 (90, 0) (by simp [sideS2])) (by rw [hL3 (16, pb + 14) (by simp [sideL2]), hP14]))
    (cost_pass _ n l2 d2 N2 18 hU (by exact_mod_cast hl2n)
      (by exact_mod_cast hd2n) (by positivity) (by positivity) (by norm_num))) ?_
  rintro x4 ⟨k39, k2, k3⟩
  have q4 : ∀ r, r ∈ [0, 11, 12, 13, 44, 99] → x4 1 r = σ 1 r := fun r hr => by
    rw [k3 r (sd_qcnt r hr), q3 r hr]
  have x4cap : x4 1 1 = cap := by
    rw [k3 1 (by simp [cntScr]), hL3 (1, pb + 17) (by simp [sideL2]), hP17]
  have f4 : ∀ t i, t ≠ 1 → t ≠ X1F → t ≠ CF → t ≠ GF → t ≠ SF → x4 t i = σ t i :=
    fun t i h1 h2 h3 h4 h5 => by rw [k2 t i h1 h5, hf3 t i h1, f2 t i h1 h2 h3 h4 h5]
  have k39' : x4 1 39 = (S : ℤ) := by rw [k39, ← hSdef]; rfl

  refine Sem.budget (c₁ := 1 * U K Wb) (R₁ := fun y => y = runOps low [.sub 40 39 1] x4)
    ⟨by simp [Op.regs], ⟨⟨wlV hVW (by rw [k39', abs_of_nonneg (by positivity)]; exact_mod_cast hSV),
      wlV hVW (by rw [x4cap, abs_of_nonneg (by positivity)]; exact_mod_cast hcapV)⟩, trivial⟩, rfl,
      by norm_num⟩ ?_
  rintro x5 rfl
  have v40 : runOps low [.sub 40 39 1] x4 1 40 = (S : ℤ) - cap := by
    simp [runOps, Op.sem, vupd_apply, k39, x4cap, ← hSdef, scnt]
  have v5r : ∀ r, r ≠ 40 → runOps low [.sub 40 39 1] x4 1 r = x4 1 r := fun r hr => by
    simp [runOps, Op.sem, vupd_apply, hr]
  have v5f : ∀ t i, t ≠ 1 → runOps low [.sub 40 39 1] x4 t i = x4 t i := fun t i ht => by
    simp [runOps, Op.sem, vupd_apply, ht]
  have q5 : ∀ r, r ∈ [0, 11, 12, 13, 44, 99] → runOps low [.sub 40 39 1] x4 1 r = σ 1 r :=
    fun r hr => by rw [v5r r (sd_q40 r hr), q4 r hr]
  have f5 : ∀ t i, t ≠ 1 → t ≠ X1F → t ≠ CF → t ≠ GF → t ≠ SF →
      runOps low [.sub 40 39 1] x4 t i = σ t i :=
    fun t i h1 h2 h3 h4 h5 => by rw [v5f t i h1, f4 t i h1 h2 h3 h4 h5]
  have hPFx5 : ∀ i, runOps low [.sub 40 39 1] x4 PF i = σ PF i := fun i =>
    f5 PF i hPF1 (Ne.symm a6) (Ne.symm b5) (Ne.symm c4') (Ne.symm e2)
  have hsC : sideCost K Wb n N1 N2 S cap = ((N1 + 3 * N2 + (if S ≤ cap then S else 0) + 4 : ℕ) : ℝ) *
      ((108 * (n : ℝ) + 250) * U K Wb) + 200 * U K Wb := rfl
  rw [hsC]
  have hwl : wordLen (runOps low [.sub 40 39 1] x4 1 40) ≤ Wb := by
    refine wlV hVW ?_
    rw [v40, abs_le]
    have a : (S : ℤ) ≤ V := by exact_mod_cast hSV
    have b : (cap : ℤ) ≤ V := by exact_mod_cast hcapV
    have c : (0 : ℤ) ≤ S := by positivity
    have d : (0 : ℤ) ≤ cap := by positivity
    constructor <;> linarith only [a, b, c, d]
  refine ⟨by norm_num, hwl, fun hpos => ?_, fun hneg => ?_⟩
  ·
    have hlt : cap < S := by
      rw [v40] at hpos
      have : (cap : ℤ) < S := by linarith only [hpos]
      exact_mod_cast this
    rw [if_neg (not_le.mpr hlt)]
    generalize runOps low [.sub 40 39 1] x4 = x5 at f5 hPFx5 q5 ⊢
    have h1V : (1 : ℕ) ≤ V := le_trans (Nat.le_add_left 1 _) (le_trans (Nat.le_add_left _ _) hN2V)
    refine ⟨by simp [Op.regs], ⟨wlV hVW (by norm_num; exact_mod_cast h1V), trivial⟩,
      ⟨?_, fun h => absurd h (not_le.mpr hlt), fun t i h1 h2 h3 h4 h5 h6 h7 => ?_, fun i _ => ?_, ?_,
        fun r hr => ?_⟩, ?_⟩
    · simp [runOps, Op.sem, vupd_apply, hlt]
    · simp only [runOps, Op.sem, vupd_apply, h1, false_and, if_false]; exact f5 t i h1 h2 h3 h4 h6
    · simp only [runOps, Op.sem, vupd_apply, hPF1, false_and, if_false]; exact hPFx5 i
    · simp only [runOps, Op.sem, vupd_apply, hPF1, false_and, if_false]; rw [hPFx5]; exact hPFV _
    · obtain ⟨-, hr0, u3⟩ := sd_r5 r hr
      simp only [runOps, Op.sem, vupd_apply, hr0, true_and, and_false, if_false]
      exact q5 r u3
    · have e : ((N1 + 3 * N2 + 0 + 4 : ℕ) : ℝ) * ((108 * (n : ℝ) + 250) * U K Wb) =
          ((N1 : ℝ) + 1) * ((108 * (n : ℝ) + 250) * U K Wb) +
          ((N2 : ℝ) + 1) * ((108 * (n : ℝ) + 250) * U K Wb) +
          (2 * N2 + 2 : ℝ) * ((108 * (n : ℝ) + 250) * U K Wb) := by push_cast; ring
      have h3 : 0 ≤ (2 * N2 + 2 : ℝ) * ((108 * (n : ℝ) + 250) * U K Wb) := by positivity
      simp only [List.length_singleton, Nat.cast_one]
      rw [e]; push_cast; linarith only [hU, hCpos, h3]
  ·
    have hle : S ≤ cap := by
      rw [v40] at hneg
      have : (S : ℤ) ≤ cap := by linarith only [hneg]
      exact_mod_cast this
    rw [if_pos hle]
    refine sd_collect n t1 l1 c1 d1 t2 l2 c2 d2 TC1 TC2 RF SF ZT V Zmax X1F CF GF N1 N2 p q gw gm P
      P2m1 tw cap PF pb S Zf tcf1 tcf2 X1f X2f Bf Af Bbf E sα c01 c02 σ
      (runOps low [.sub 40 39 1] x4) _ hdis1 hn11 hn12 hdis2 hn21 hn22 hdj hE hn0 htw hp
      hX1F hCF hGF hRF hSF hZT hTC1 hTC2 kX1F kCF kGF kRF kSF kZT kPF kTC1 kTC2
      a3 a4 a6 b5 c4' a5 a7 a9 b2 b3 b4 b6 b9 c1' c2' c3' c5' c9 d1' d2' d3' d4' d9 e1 e2 e3 e9
      hPF1 hZf hZ htc1 htc2 hR0 hX1 hX2 hA hB hKV2 hBN hcapV hN2V hVW hV hPFV
      hP0 hP1 hP2 hP3 hP4 hP5 hP7 hP8 hP9 hP10 hP11 hP12 hP13 hP15 hP16 hG0 hG1 hG2 hG3 hG4 hG5
      h11 h12 h13 h44 h99 hSdef hle q5 f5
      (fun k hk => by rw [v5f X1F k nX1F, k2 X1F k nX1F a4, hf3 X1F k nX1F, i1, if_pos hk])
      (fun b => by rw [v5f CF b nCF, k2 CF b nCF b3, hf3 CF b nCF, i2])
      (fun b j hj => by rw [v5f GF _ nGF, k2 GF _ nGF c2', hf3 GF _ nGF, i3 b j hj]) ?_
    have e : ((N1 + 3 * N2 + S + 4 : ℕ) : ℝ) * ((108 * (n : ℝ) + 250) * U K Wb) =
        ((N1 : ℝ) + 1) * ((108 * (n : ℝ) + 250) * U K Wb) +
        ((N2 : ℝ) + 1) * ((108 * (n : ℝ) + 250) * U K Wb) +
        (((2 * N2 + S : ℕ) : ℝ) + 1) * ((108 * (n : ℝ) + 250) * U K Wb) +
        ((108 * (n : ℝ) + 250) * U K Wb) := by push_cast; ring
    rw [e]; push_cast; linarith only [hU, hCpos]

end SIDE
end VM
end SubsetSumPartialMatch.SubsetSum


