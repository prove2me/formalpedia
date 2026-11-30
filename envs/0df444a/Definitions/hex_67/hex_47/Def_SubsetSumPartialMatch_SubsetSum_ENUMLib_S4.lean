-- Prove2me | Definitions.hex_67.hex_47.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_S4
-- name    : SubsetSumPartialMatch_SubsetSum_ENUMLib_S4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T08:12:22.859326+00:00
-- url     : https://prove2.me/theorems/6747a322-d2e1-5f77-bcb3-7fcc3566d2c9
-- title:
--   ENUM library S4: the collection pass, part 4 (the whole pass)
-- statement:
--   Supporting library for the enumeration step of Lemma 2.7 (p. 13) of the source, on the logarithmic-cost RAM. The collection pass as one loop over the $2N_2$ virtual buckets and their entries: its output frame holds exactly the records of the surviving scanned pairs, and its cost is linear in $2N_2$ plus the scan count.
-- source:
--   Subset Sum via Partial Match, proof of Lemma 2.7 (enumeration of the surviving records by meet in the middle, p. 13) and the abort rule of p. 14

import Definitions.hex_96.hex_24.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_S2
import Definitions.hex_81.hex_dc.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_S3
set_option maxHeartbeats 1000000
namespace SubsetSumPartialMatch.SubsetSum
namespace VM
section COL
variable {K Wb : ℕ} {low : ℕ → ℤ}
theorem part_length_le (N1 : ℕ) (Bf bk : ℕ → ℕ) (surv : ℕ → ℕ → Bool) (u j : ℕ) :
    (part N1 Bf bk surv u j).length ≤ j := by
  unfold part
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (List.length_take_le _ _)

theorem sum_map_range_le (g f : ℕ → ℕ) (h : ∀ u, g u ≤ f u) (d : ℕ) :
    ((List.range d).map g).sum ≤ ∑ u ∈ Finset.range d, f u := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact Nat.add_le_add ih (h d)

theorem Em_length_le (N1 : ℕ) (Bf bk cntv : ℕ → ℕ) (surv : ℕ → ℕ → Bool) (c j : ℕ)
    (hc : 0 < c) (hj : j ≤ cntv (c - 1)) :
    (Em N1 Bf bk cntv surv c j).length ≤ ∑ u ∈ Finset.range c, cntv u := by
  unfold Em
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hj ⊢
  rw [List.length_append, List.length_flatMap, Finset.sum_range_succ]
  have h1 := part_length_le N1 Bf bk surv d j
  have h2 := sum_map_range_le (fun u => (part N1 Bf bk surv u (cntv u)).length) cntv
    (fun u => part_length_le N1 Bf bk surv u (cntv u)) d
  omega

theorem sum_Ico_split (f : ℕ → ℕ) (c M : ℕ) (h : c < M) :
    ∑ u ∈ Finset.Ico c M, f u = f c + ∑ u ∈ Finset.Ico (c + 1) M, f u := by
  rw [Finset.sum_eq_sum_Ico_succ_bot h]

set_option maxHeartbeats 40000000 in
theorem Sem_col (n t1 l1 c1 d1 t2 l2 c2 d2 TC1 TC2 RF SF ZT V Zmax X1F CF GF N1 N2 p q gw gm P
      P2m1 tw S : ℕ) (Zf : ℕ → ℤ) (tcf1 tcf2 X1f X2f Bf Af Bbf bk cntv : ℕ → ℕ)
    (surv : ℕ → ℕ → Bool) (E : ℕ → ℕ → ℕ → ℤ) (sα c0 : ℤ) (σ : St)
    (hdis1 : t1 + l1 ≤ c1 ∨ c1 + d1 ≤ t1) (hn11 : t1 + l1 ≤ n) (hn12 : c1 + d1 ≤ n)
    (hdis2 : t2 + l2 ≤ c2 ∨ c2 + d2 ≤ t2) (hn21 : t2 + l2 ≤ n) (hn22 : c2 + d2 ≤ n)
    (hdj : ∀ j, (t1 ≤ j ∧ j < t1 + l1 ∨ c1 ≤ j ∧ j < c1 + d1) →
      ¬ (t2 ≤ j ∧ j < t2 + l2 ∨ c2 ≤ j ∧ j < c2 + d2))
    (hE : ∀ k1 k2 j, E k1 k2 j = hv t1 l1 c1 d1 (tcf1 k1) (k1 % 2 ^ d1) j +
      hv t2 l2 c2 d2 (tcf2 k2) (k2 % 2 ^ d2) j) (hn0 : 0 < n)
    (hbk : ∀ u, bk u = if u % 2 = 0 then Af (u / 2) else Bbf (u / 2))
    (hcnt : ∀ u, cntv u = (blist Bf N1 (bk u)).length * (if u % 2 = 0 then 1 else tw))
    (hsurv : ∀ k1 k2, surv k1 k2 = decide ((X1f k1 + X2f k2) % p < q)) (htw : tw ≤ 1)
    (hS : S = ∑ u ∈ Finset.range (2 * N2), cntv u)
    (hRF : 2 ≤ RF) (hRFK : RF < K) (hSF : 2 ≤ SF) (hSFK : SF < K) (hZT : 2 ≤ ZT) (hZTK : ZT < K)
    (hT1 : 2 ≤ TC1) (hT1K : TC1 < K) (hT2 : 2 ≤ TC2) (hT2K : TC2 < K) (hX1 : 2 ≤ X1F)
    (hX1K : X1F < K) (hG : 2 ≤ GF) (hGK : GF < K) (hCF : 2 ≤ CF) (hCFK : CF < K)
    (dRZ : RF ≠ ZT) (dR2 : RF ≠ TC2) (dRS : RF ≠ SF) (dRC : RF ≠ CF) (dRX : RF ≠ X1F)
    (dRG : RF ≠ GF) (dRT1 : RF ≠ TC1) (dSZ : SF ≠ ZT) (dSC : SF ≠ CF) (dST2 : SF ≠ TC2)
    (dSX : SF ≠ X1F) (dSG : SF ≠ GF) (dST1 : SF ≠ TC1)
    (hZf : ∀ j, σ ZT j = Zf j) (hZ : ∀ j, |Zf j| ≤ Zmax)
    (hX1f : ∀ k < N1, σ X1F k = X1f k) (hX1p : ∀ k < N1, X1f k < p) (hp : 0 < p)
    (htc1 : ∀ k < N1, σ TC1 (k / 2 ^ d1) = tcf1 k ∧ tcf1 k < 3 ^ l1)
    (htc2 : ∀ k < N2, σ TC2 (k / 2 ^ d2) = tcf2 k ∧ tcf2 k < 3 ^ l2)
    (hC : ∀ b, σ CF b = (blist Bf N1 b).length)
    (hGv : ∀ b j, j < (blist Bf N1 b).length → σ GF (b * N1 + j) = (blist Bf N1 b).getD j 0)
    (hR0 : ∀ i, σ RF i = 0)
    (hX : ∀ k < N2, (hkey Zf t2 l2 c2 d2 (tcf2 k) (k % 2 ^ d2) * sα + c0) % (p : ℤ) = X2f k)
    (hA : ∀ k < N2, ((gw : ℤ) - (tnz l2 (tcf2 k) : ℤ) * gm) * P + ((P : ℤ) - (X2f k : ℤ) / q) % P
      = Af k)
    (hB : ∀ k < N2, ((gw : ℤ) - (tnz l2 (tcf2 k) : ℤ) * gm) * P +
      ((P2m1 : ℤ) - (X2f k : ℤ) / q) % P = Bbf k)
    (hKV : ∀ k < N2, |hkey Zf t2 l2 c2 d2 (tcf2 k) (k % 2 ^ d2)| + |sα| +
      |hkey Zf t2 l2 c2 d2 (tcf2 k) (k % 2 ^ d2) * sα| + |c0| + p + q + tnz l2 (tcf2 k) + gm +
      tnz l2 (tcf2 k) * gm + gw + |(gw : ℤ) - (tnz l2 (tcf2 k) : ℤ) * gm| + P +
      |((gw : ℤ) - (tnz l2 (tcf2 k) : ℤ) * gm) * P| + P2m1 + Af k + Bbf k + X2f k + N1 +
      2 * N2 + 2 ≤ V)
    (hBN : ∀ k < N2, (Af k + Bbf k + 2) * N1 + Af k + Bbf k + 2 * p + q + 2 + X1F + GF ≤ V)
    (hN2V : N1 + 2 * N2 + 2 ≤ V)
    (hVW : wordLen (V : ℤ) ≤ Wb)
    (hVh : 3 ^ l2 + 2 ^ d2 + N2 + n + SF + ZT + TC2 + Zmax + 4 + 2 * (n * Zmax) + 2 * n + CF +
      t2 + l2 + c2 + d2 ≤ V)
    (hV1 : 3 ^ l1 + 2 ^ d1 + N1 + n + S * n + RF + ZT + TC1 + Zmax + 4 + 2 * (n * Zmax) +
      2 * n ≤ V)
    (hV2 : 3 ^ l2 + 2 ^ d2 + N2 + n + S * n + RF + ZT + TC2 + Zmax + 4 + 2 * (n * Zmax) +
      2 * n ≤ V)
    (hV3 : S + 1 + t1 + l1 + c1 + d1 + t2 + l2 + c2 + d2 ≤ V)
    (h11 : σ 1 11 = 1) (h12 : σ 1 12 = 2) (h13 : σ 1 13 = 3) (h44 : σ 1 44 = 0) (h76 : σ 1 76 = ZT)
    (h52 : σ 1 52 = ((2 ^ d1 : ℕ) : ℤ)) (h53 : σ 1 53 = TC1) (h54 : σ 1 54 = t1) (h55 : σ 1 55 = l1)
    (h56 : σ 1 56 = c1) (h57 : σ 1 57 = d1) (h58 : σ 1 58 = ((2 ^ d2 : ℕ) : ℤ))
    (h59 : σ 1 59 = TC2) (h84 : σ 1 84 = t2) (h85 : σ 1 85 = l2) (h86 : σ 1 86 = c2)
    (h87 : σ 1 87 = d2) (h42 : σ 1 42 = 0) (h47 : σ 1 47 = n) (h50 : σ 1 50 = RF)
    (h19 : σ 1 19 = SF) (h21 : σ 1 21 = sα) (h22 : σ 1 22 = c0) (h23 : σ 1 23 = p)
    (h24 : σ 1 24 = X1F) (h26 : σ 1 26 = q) (h30 : σ 1 30 = CF) (h32 : σ 1 32 = N1)
    (h33 : σ 1 33 = GF) (h34 : σ 1 34 = gw) (h35 : σ 1 35 = gm) (h36 : σ 1 36 = P)
    (h37 : σ 1 37 = P2m1) (h38 : σ 1 38 = tw) (h2 : σ 1 2 = 0) (h81 : σ 1 81 = ((2 * N2 : ℕ) : ℤ))
    (h83 : σ 1 83 = 0) (h79 : σ 1 79 = ((2 * N2 : ℕ) : ℤ)) :
    Sem K Wb low colS σ (fun y =>
      y 1 42 = ((List.range (2 * N2)).flatMap (fun u => part N1 Bf bk surv u (cntv u))).length ∧
      (∀ i, y RF i = recF n E ((List.range (2 * N2)).flatMap
        (fun u => part N1 Bf bk surv u (cntv u))) i) ∧
      (∀ t i, t ≠ 1 → t ≠ RF → t ≠ SF → y t i = σ t i) ∧
      (∀ r, r ∉ colScr → y 1 r = σ 1 r))
      ((((∑ u ∈ Finset.range (2 * N2), (1 + cntv u) : ℕ) : ℝ) + 1) *
        ((U K Wb + ((9 * U K Wb + (U K Wb + (9 * U K Wb + ((12 * U K Wb + (((l1 : ℝ) + 1) *
        (15 * U K Wb + 3 * U K Wb) + (6 * U K Wb + ((d1 : ℝ) + 1) * (15 * U K Wb + 3 * U K Wb)))) +
        (7 * U K Wb + ((12 * U K Wb + (((l2 : ℝ) + 1) * (15 * U K Wb + 3 * U K Wb) +
        (6 * U K Wb + ((d2 : ℝ) + 1) * (15 * U K Wb + 3 * U K Wb)))) + 1 * U K Wb)))))) +
        (13 * U K Wb + ((12 * U K Wb + (((l2 : ℝ) + 1) * (15 * U K Wb + 3 * U K Wb) +
        (6 * U K Wb + ((d2 : ℝ) + 1) * (15 * U K Wb + 3 * U K Wb)))) + 22 * U K Wb))) +
        1 * U K Wb) + U K Wb)) := by
  have hU := U_nonneg (K := K) Wb
  have hb : ∀ v : ℤ, |v| ≤ V → wordLen v ≤ Wb := fun v hv => wlV hVW hv
  set entC : ℝ := 9 * U K Wb + (U K Wb + (9 * U K Wb + ((12 * U K Wb + (((l1 : ℝ) + 1) *
    (15 * U K Wb + 3 * U K Wb) + (6 * U K Wb + ((d1 : ℝ) + 1) * (15 * U K Wb + 3 * U K Wb)))) +
    (7 * U K Wb + ((12 * U K Wb + (((l2 : ℝ) + 1) * (15 * U K Wb + 3 * U K Wb) +
    (6 * U K Wb + ((d2 : ℝ) + 1) * (15 * U K Wb + 3 * U K Wb)))) + 1 * U K Wb))))) with hentC
  set hdrC : ℝ := 13 * U K Wb + ((12 * U K Wb + (((l2 : ℝ) + 1) * (15 * U K Wb + 3 * U K Wb) +
    (6 * U K Wb + ((d2 : ℝ) + 1) * (15 * U K Wb + 3 * U K Wb)))) + 22 * U K Wb) with hhdrC
  have hentC0 : 0 ≤ entC := by rw [hentC]; clear * - hU; positivity
  have hhdrC0 : 0 ≤ hdrC := by rw [hhdrC]; clear * - hU; positivity
  have hcv : ∀ u, cntv u ≤ (blist Bf N1 (bk u)).length := fun u => by
    rw [hcnt]; split_ifs
    · simp
    · exact (Nat.mul_le_mul_left _ htw).trans (by simp)
  have hcvN : ∀ u, cntv u ≤ N1 := fun u => (hcv u).trans (blist_length_le _ _ _)
  have hmemN : ∀ b, ∀ k ∈ blist Bf N1 b, k < N1 := fun b k hk => by
    unfold blist at hk; simp only [List.mem_filter, List.mem_range] at hk; exact hk.1
  set F : List (ℕ × ℕ) := (List.range (2 * N2)).flatMap (fun u => part N1 Bf bk surv u (cntv u))
    with hF
  let I0 : St → Prop := fun x => ∃ c j, c ≤ 2 * N2 ∧ x 1 2 = c ∧
    x 1 81 = ((2 * N2 - c : ℕ) : ℤ) ∧
    (c = 0 → j = 0 ∧ x 1 83 = 0) ∧
    (0 < c → j ≤ cntv (c - 1) ∧ x 1 83 = ((cntv (c - 1) - j : ℕ) : ℤ) ∧ x 1 82 = j ∧
      x 1 80 = (((c - 1) / 2 : ℕ) : ℤ) ∧ x 1 17 = X2f ((c - 1) / 2) ∧ x 1 18 = bk (c - 1)) ∧
    x 1 42 = (Em N1 Bf bk cntv surv c j).length ∧
    (∀ i, x RF i = recF n E (Em N1 Bf bk cntv surv c j) i) ∧
    (∀ t i, t ≠ 1 → t ≠ RF → t ≠ SF → x t i = σ t i) ∧
    (∀ r, r ∉ colScr → x 1 r = σ 1 r)
  let I : St → Prop := fun x => I0 x ∧ x 1 79 = x 1 83 + x 1 81
  let μ : St → ℕ := fun x => (x 1 83).toNat +
    ∑ u ∈ Finset.Ico (x 1 2).toNat (2 * N2), (1 + cntv u)
  set cb : ℝ := (U K Wb + (entC + hdrC)) + 1 * U K Wb with hcb
  refine ⟨by norm_num, I, μ, cb, ⟨⟨0, 0, by omega, by rw [h2]; simp, by rw [h81]; simp,
      fun _ => ⟨rfl, h83⟩, fun h => absurd h (lt_irrefl 0), by rw [h42]; simp [Em, part],
      fun i => by rw [hR0]; simp [Em, part, recF], fun t i _ _ _ => rfl, fun r _ => rfl⟩,
      by rw [h79, h83, h81]; ring⟩,
    by rw [hcb]; linarith only [hU, hentC0, hhdrC0], ?_, ?_, ?_, ?_⟩
  ·
    rintro x ⟨⟨c, j, hc, x2, x81, hc0, hcp, -, -, -, -⟩, x79⟩
    rw [x79]; apply hb
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [(hc0 h).2, x81]; rw [abs_le]; constructor <;> push_cast <;> omega
    · obtain ⟨hj, x83, -⟩ := hcp h
      have := hcvN (c - 1)
      rw [x83, x81]
      have : cntv (c - 1) - j + (2 * N2 - c) ≤ V := by omega
      rw [abs_le]; constructor <;> push_cast <;> omega
  ·
    rintro x ⟨⟨c, j, hc, x2, x81, hc0, hcp, x42, xRF, xfr, xreg⟩, x79⟩ hpos
    have g : ∀ r, r ∉ colScr → x 1 r = σ 1 r := xreg
    have r11 : x 1 11 = 1 := by rw [g 11 (by decide), h11]
    have r12 : x 1 12 = 2 := by rw [g 12 (by decide), h12]
    have r13 : x 1 13 = 3 := by rw [g 13 (by decide), h13]
    have r44 : x 1 44 = 0 := by rw [g 44 (by decide), h44]
    have r76 : x 1 76 = ZT := by rw [g 76 (by decide), h76]
    have r52 : x 1 52 = ((2 ^ d1 : ℕ) : ℤ) := by rw [g 52 (by decide), h52]
    have r53 : x 1 53 = TC1 := by rw [g 53 (by decide), h53]
    have r54 : x 1 54 = t1 := by rw [g 54 (by decide), h54]
    have r55 : x 1 55 = l1 := by rw [g 55 (by decide), h55]
    have r56 : x 1 56 = c1 := by rw [g 56 (by decide), h56]
    have r57 : x 1 57 = d1 := by rw [g 57 (by decide), h57]
    have r58 : x 1 58 = ((2 ^ d2 : ℕ) : ℤ) := by rw [g 58 (by decide), h58]
    have r59 : x 1 59 = TC2 := by rw [g 59 (by decide), h59]
    have r84 : x 1 84 = t2 := by rw [g 84 (by decide), h84]
    have r85 : x 1 85 = l2 := by rw [g 85 (by decide), h85]
    have r86 : x 1 86 = c2 := by rw [g 86 (by decide), h86]
    have r87 : x 1 87 = d2 := by rw [g 87 (by decide), h87]
    have r47 : x 1 47 = n := by rw [g 47 (by decide), h47]
    have r50 : x 1 50 = RF := by rw [g 50 (by decide), h50]
    have r19 : x 1 19 = SF := by rw [g 19 (by decide), h19]
    have r21 : x 1 21 = sα := by rw [g 21 (by decide), h21]
    have r22 : x 1 22 = c0 := by rw [g 22 (by decide), h22]
    have r23 : x 1 23 = p := by rw [g 23 (by decide), h23]
    have r24 : x 1 24 = X1F := by rw [g 24 (by decide), h24]
    have r26 : x 1 26 = q := by rw [g 26 (by decide), h26]
    have r30 : x 1 30 = CF := by rw [g 30 (by decide), h30]
    have r32 : x 1 32 = N1 := by rw [g 32 (by decide), h32]
    have r33 : x 1 33 = GF := by rw [g 33 (by decide), h33]
    have r34 : x 1 34 = gw := by rw [g 34 (by decide), h34]
    have r35 : x 1 35 = gm := by rw [g 35 (by decide), h35]
    have r36 : x 1 36 = P := by rw [g 36 (by decide), h36]
    have r37 : x 1 37 = P2m1 := by rw [g 37 (by decide), h37]
    have r38 : x 1 38 = tw := by rw [g 38 (by decide), h38]
    have fZT : ∀ j, x ZT j = Zf j := fun j => by
      rw [xfr ZT j (by omega) (Ne.symm dRZ) (Ne.symm dSZ), hZf]
    have fTC1 : ∀ i, x TC1 i = σ TC1 i := fun i => xfr TC1 i (by omega) (Ne.symm dRT1) (Ne.symm dST1)
    have fTC2 : ∀ i, x TC2 i = σ TC2 i := fun i => xfr TC2 i (by omega) (Ne.symm dR2) (Ne.symm dST2)
    have fX1 : ∀ i, x X1F i = σ X1F i := fun i => xfr X1F i (by omega) (Ne.symm dRX) (Ne.symm dSX)
    have fG : ∀ i, x GF i = σ GF i := fun i => xfr GF i (by omega) (Ne.symm dRG) (Ne.symm dSG)
    have fC : ∀ i, x CF i = σ CF i := fun i => xfr CF i (by omega) (Ne.symm dRC) (Ne.symm dSC)
    have hSsum : ∀ c' ≤ 2 * N2, ∑ u ∈ Finset.range c', cntv u ≤ S := fun c' h => by
      rw [hS]; exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)
    refine Sem.seq' (c₁ := U K Wb + (entC + hdrC)) (R₁ := fun y => I0 y ∧ μ y < μ x) ?_ ?_
    · refine ⟨by norm_num, ?_, fun h83p => ?_, fun h83n => ?_⟩
      · apply hb
        rcases Nat.eq_zero_or_pos c with h | h
        · rw [(hc0 h).2]; simp
        · obtain ⟨hj, x83, -⟩ := hcp h
          have := hcvN (c - 1)
          rw [x83, abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]
          have : cntv (c - 1) - j ≤ V := by omega
          exact_mod_cast this
      ·
        have hcpos : 0 < c := by
          rcases Nat.eq_zero_or_pos c with h | h
          · rw [(hc0 h).2] at h83p; exact absurd h83p (lt_irrefl 0)
          · exact h
        obtain ⟨hj, x83, x82, x80, x17, x18⟩ := hcp hcpos
        have hjlt : j < cntv (c - 1) := by
          rw [x83] at h83p; have : (0 : ℤ) < ((cntv (c - 1) - j : ℕ) : ℤ) := h83p; omega
        have hjl : j < (blist Bf N1 (bk (c - 1))).length := lt_of_lt_of_le hjlt (hcv _)
        have hk2 : (c - 1) / 2 < N2 := by omega
        have hEl : (Em N1 Bf bk cntv surv c j).length ≤ S :=
          (Em_length_le N1 Bf bk cntv surv c j hcpos hj).trans (hSsum c hc)
        have hEln : (Em N1 Bf bk cntv surv c j).length * n ≤ S * n := Nat.mul_le_mul_right _ hEl
        have hbkle : bk (c - 1) ≤ Af ((c - 1) / 2) + Bbf ((c - 1) / 2) := by
          rw [hbk]; split_ifs <;> omega
        have hbN := Nat.mul_le_mul_right N1 (show bk (c - 1) + 2 ≤ Af ((c - 1) / 2) +
          Bbf ((c - 1) / 2) + 2 by omega)
        have hBN' := hBN _ hk2
        have hcN := hcvN (c - 1)
        have hx2p : X2f ((c - 1) / 2) < p := by
          have := hX _ hk2
          have h0 := Int.emod_lt_of_pos (hkey Zf t2 l2 c2 d2 (tcf2 ((c - 1) / 2))
            ((c - 1) / 2 % 2 ^ d2) * sα + c0) (by omega : (0 : ℤ) < p)
          omega
        have hV4 : bk (c - 1) + bk (c - 1) * N1 + j + 2 * p + q + (cntv (c - 1) - j) + 2 + X1F + GF ≤ V := by
          clear * - hbN hBN' hcN hjlt hbkle; rw [add_mul] at hbN; omega
        have hent := Sem_ent (K := K) (Wb := Wb) (low := low) n t1 l1 c1 d1 t2 l2 c2 d2 TC1 TC2 RF
          ZT V Zmax X1F GF N1 (bk (c - 1)) j ((c - 1) / 2) (cntv (c - 1) - j)
          (X2f ((c - 1) / 2)) p q Zf tcf1 tcf2 X1f (blist Bf N1 (bk (c - 1)))
          (Em N1 Bf bk cntv surv c j) E x hdis1 hn11 hn12 hdis2 hn21 hn22 hdj
          (fun k1 j => hE k1 _ j) hn0 hRF hRFK hZT hZTK hT1 hT1K hT2 hT2K hX1 hX1K hG hGK dRZ dR2
          fZT hZ hjl (hmemN _) (by rw [fG]; exact hGv _ _ hjl)
          (fun k hk => by rw [fX1]; exact hX1f k hk) hX1p
          (fun k hk => by rw [fTC1]; exact htc1 k hk) (by rw [fTC2]; exact (htc2 _ hk2).1)
          (htc2 _ hk2).2 xRF hVW (by clear * - hV1 hEln; omega) (by clear * - hV2 hk2 hEln; omega)
          (by clear * - hV3 hEl; omega) hV4 hx2p
          r11 r12 r13 r44 r76 r52 r53 r54 r55 r56 r57 r58 r59 r84 r85 r86 r87 x80 x42 r47 r50
          x18 x82 x83 r32 r33 r24 x17 r23 r26
        refine Sem.mono _ _ _ _ _ _ hent ?_ (by clear * - hU hentC0 hhdrC0 hentC; linarith only [hU, hentC0, hhdrC0, hentC])
        rintro y ⟨y82, y83, y42, yRF, yfr, yreg⟩
        have hEm : addIf (decide ((X1f ((blist Bf N1 (bk (c - 1))).getD j 0) +
            X2f ((c - 1) / 2)) % p < q)) (Em N1 Bf bk cntv surv c j)
            ((blist Bf N1 (bk (c - 1))).getD j 0, (c - 1) / 2) =
            Em N1 Bf bk cntv surv c (j + 1) := by
          rw [Em_succ N1 Bf bk cntv surv c j hjl, addIf, hsurv]
        have ye : ∀ r, r ∉ entScr → y 1 r = x 1 r := yreg
        refine ⟨⟨c, j + 1, hc, by rw [ye 2 (by decide), x2], by rw [ye 81 (by decide), x81],
          fun h => absurd h (by omega), fun _ => ⟨by omega, ?_, y82, by rw [ye 80 (by decide), x80],
          by rw [ye 17 (by decide), x17], by rw [ye 18 (by decide), x18]⟩, by rw [y42, hEm],
          fun i => by rw [yRF, hEm], fun t i ht h1 h2 => by rw [yfr t i ht h1, xfr t i ht h1 h2],
          fun r hr => ?_⟩, ?_⟩
        · rw [y83]; push_cast [show j + 1 ≤ cntv (c - 1) by omega, hj]; ring
        · have : r ∉ entScr := fun h => hr ((by decide : entScr ⊆ colScr) h)
          rw [ye r this, g r hr]
        · simp only [μ]
          rw [ye 2 (by decide), y83, x83]
          have : ((cntv (c - 1) - j : ℕ) : ℤ) - 1 = ((cntv (c - 1) - j - 1 : ℕ) : ℤ) := by
            clear * - hjlt; omega
          rw [this, Int.toNat_natCast, Int.toNat_natCast]; omega
      ·
        have n83 : 0 ≤ x 1 83 := by
          rcases Nat.eq_zero_or_pos c with h | h
          · rw [(hc0 h).2]
          · rw [(hcp h).2.1]; exact Int.natCast_nonneg _
        have e83 : x 1 83 = 0 := le_antisymm h83n n83
        have hclt : c < 2 * N2 := by
          rw [x79, e83, x81] at hpos; clear * - hpos; omega
        have hk2 : c / 2 < N2 := by omega
        have hEm0 : Em N1 Bf bk cntv surv (c + 1) 0 = Em N1 Bf bk cntv surv c j := by
          rcases Nat.eq_zero_or_pos c with h | h
          · obtain ⟨hj0, -⟩ := hc0 h; subst h hj0; exact Em_zero_hdr _ _ _ _ _
          · obtain ⟨hj, x83, -⟩ := hcp h
            have : j = cntv (c - 1) := by rw [e83] at x83; omega
            rw [this]; exact Em_hdr _ _ _ _ _ c h
        have hCv : (blist Bf N1 (if c % 2 = 0 then Af (c / 2) else Bbf (c / 2))).length ≤ N1 :=
          blist_length_le _ _ _
        have hK := hKV _ hk2
        have hKV' : |hkey Zf t2 l2 c2 d2 (tcf2 (c / 2)) (c / 2 % 2 ^ d2)| + |sα| +
            |hkey Zf t2 l2 c2 d2 (tcf2 (c / 2)) (c / 2 % 2 ^ d2) * sα| + |c0| + p + q +
            tnz l2 (tcf2 (c / 2)) + gm + tnz l2 (tcf2 (c / 2)) * gm + gw +
            |(gw : ℤ) - (tnz l2 (tcf2 (c / 2)) : ℤ) * gm| + P +
            |((gw : ℤ) - (tnz l2 (tcf2 (c / 2)) : ℤ) * gm) * P| + P2m1 + Af (c / 2) +
            Bbf (c / 2) + X2f (c / 2) +
            (blist Bf N1 (if c % 2 = 0 then Af (c / 2) else Bbf (c / 2))).length + c +
            ((2 * N2 - c : ℕ) : ℤ) + 2 ≤ V := by
          have e : ((blist Bf N1 (if c % 2 = 0 then Af (c / 2) else Bbf (c / 2))).length : ℤ) + c +
              ((2 * N2 - c : ℕ) : ℤ) ≤ N1 + 2 * N2 := by
            have : (blist Bf N1 (if c % 2 = 0 then Af (c / 2) else Bbf (c / 2))).length + c +
              (2 * N2 - c) ≤ N1 + 2 * N2 := by omega
            exact_mod_cast this
          clear * - hK e
          linarith only [hK, e]
        have hhd := Sem_hdr (K := K) (Wb := Wb) (low := low) n t2 l2 c2 d2 TC2 SF ZT V Zmax CF p q gw
          gm P P2m1 tw c (2 * N2 - c) Zf (tcf2 (c / 2)) (c / 2 % 2 ^ d2) (X2f (c / 2)) (Af (c / 2))
          (Bbf (c / 2)) sα c0 (fun b => (blist Bf N1 b).length) x hdis2 hn21 hn22 hSF hSFK hZT
          hZTK hT2 hT2K hCF hCFK dSZ dSC fZT hZ (by rw [fTC2]; exact (htc2 _ hk2).1) (htc2 _ hk2).2
          rfl (fun b => by rw [fC, hC]) (hX _ hk2) (hA _ hk2) (hB _ hk2) htw hKV' hVW
          (by linarith only [hVh, hk2])
          r11 r12 r13 r44 r76 x2 x81 r19 r58 r59 r84 r85 r86 r87 r21 r22 r23 r26 r30 r34 r35 r36
          r37 r38
        refine Sem.mono _ _ _ _ _ _ hhd ?_ (by clear * - hU hentC0 hhdrC0 hhdrC; linarith only [hU, hentC0, hhdrC0, hhdrC])
        rintro y ⟨y2, y81, y80, y17, y18, y83, y82, yfr, yreg⟩
        have ye : ∀ r, r ∉ hdrScr → y 1 r = x 1 r := yreg
        have ebk : (if c % 2 = 0 then Af (c / 2) else Bbf (c / 2)) = bk c := (hbk c).symm
        refine ⟨⟨c + 1, 0, by omega, y2, by rw [y81]; push_cast [Nat.sub_sub, hclt.le]; omega,
          fun h => absurd h (by omega), fun _ => ⟨by omega, ?_, y82, by rw [y80]; simp, ?_, ?_⟩,
          by rw [ye 42 (by decide), x42, hEm0], fun i => by rw [yfr RF i (by omega) dRS, xRF, hEm0],
          fun t i ht h1 h2 => by rw [yfr t i ht h2, xfr t i ht h1 h2], fun r hr => ?_⟩, ?_⟩
        · rw [y83, ebk, show c + 1 - 1 = c by omega, Nat.sub_zero, hcnt c]
        · rw [y17]; simp
        · rw [y18, ebk]; simp
        · have : r ∉ hdrScr := fun h => hr ((by decide : hdrScr ⊆ colScr) h)
          rw [ye r this, g r hr]
        · simp only [μ]
          rw [y2, y83, x2, e83, ebk, ← hcnt c, Int.toNat_natCast, Int.toNat_natCast,
            Int.toNat_natCast, sum_Ico_split _ _ _ hclt]
          simp <;> omega
    · intro y ⟨hy, hμ⟩
      obtain ⟨c', j', hc', y2, y81, hc0', hcp', y42, yRF, yfr, yreg⟩ := hy
      have n83 : 0 ≤ y 1 83 ∧ y 1 83 ≤ N1 := by
        rcases Nat.eq_zero_or_pos c' with h | h
        · rw [(hc0' h).2]; simp
        · rw [(hcp' h).2.1]; constructor
          · exact Int.natCast_nonneg _
          · have := hcvN (c' - 1); exact_mod_cast (show cntv (c' - 1) - j' ≤ N1 by omega)
      have hN : N1 + 2 * N2 ≤ V := by omega
      refine ⟨by simp [Op.regs], ⟨⟨hb _ (by clear * - n83 hN; rw [abs_le]; constructor <;> omega),
        hb _ (by clear * - y81 hc' hN; rw [y81, abs_le]; constructor <;> push_cast <;> omega)⟩, trivial⟩,
        ?_, by norm_num⟩
      simp only [runOps, Op.sem]
      refine ⟨⟨⟨c', j', hc', by simp [y2], by simp [y81], fun h => ?_, fun h => ?_, by simp [y42],
        fun i => by rw [vupd_ne_t _ _ _ _ _ _ (by omega), yRF],
        fun t i ht h1 h2 => by rw [vupd_ne_t _ _ _ _ _ _ ht, yfr t i ht h1 h2],
        fun r hr => ?_⟩, by simp⟩, ?_⟩
      · obtain ⟨a, b⟩ := hc0' h; exact ⟨a, by simp [b]⟩
      · obtain ⟨a, b, c3, d, e, f⟩ := hcp' h; exact ⟨a, by simp [b], by simp [c3], by simp [d],
          by simp [e], by simp [f]⟩
      · have : r ≠ 79 := fun h => hr (by subst h; decide)
        rw [vupd_reg_ne _ _ _ _ this, yreg r hr]
      · have e : μ (vupd y 1 79 (y 1 83 + y 1 81)) = μ y := by simp [μ]
        rw [e]; exact hμ
  ·
    rintro x ⟨⟨c, j, hc, x2, x81, hc0, hcp, x42, xRF, xfr, xreg⟩, x79⟩ hle
    have n83 : 0 ≤ x 1 83 := by
      rcases Nat.eq_zero_or_pos c with h | h
      · rw [(hc0 h).2]
      · rw [(hcp h).2.1]; exact Int.natCast_nonneg _
    have n81 : 0 ≤ x 1 81 := by rw [x81]; exact Int.natCast_nonneg _
    have e83 : x 1 83 = 0 := by omega
    have e81 : x 1 81 = 0 := by omega
    have hc2 : c = 2 * N2 := by rw [x81] at e81; clear * - e81 hc; omega
    have hEm : Em N1 Bf bk cntv surv c j = F := by
      rcases Nat.eq_zero_or_pos c with h | h
      · obtain ⟨hj0, -⟩ := hc0 h
        rw [hF, ← hc2, h, hj0]; simp [Em, part]
      · obtain ⟨hj, x83, -⟩ := hcp h
        have : j = cntv (c - 1) := by rw [e83] at x83; omega
        rw [this, Em_last _ _ _ _ _ _ h, hF, hc2]
    refine ⟨by rw [x42, hEm], fun i => by rw [xRF, hEm], xfr, xreg⟩
  ·
    have hμ : μ σ = ∑ u ∈ Finset.range (2 * N2), (1 + cntv u) := by
      simp only [μ, h83, h2, Int.toNat_zero, zero_add, Finset.range_eq_Ico]
    rw [hμ]

end COL

end VM
end SubsetSumPartialMatch.SubsetSum


