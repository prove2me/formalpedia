-- Prove2me | Definitions.hex_1b.hex_ed.Def_CS494X_R2b
-- name    : CS494X_R2b
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:16:45.911819+00:00
-- url     : https://prove2.me/theorems/1bed8319-2fbc-5aa2-8729-2588f0befcc8
-- title:
--   Catalytic sorting machine library, part R2b
-- statement:
--   Part of the machine-checked library behind the fast catalytic sorting algorithm (Corollary 1.3 / Corollary 3.3 of the source).
--
--   The library builds the algorithm on the source's three-index-tape catalytic machine model in layers:
--
--   1. a structured-code compiler with exact step counts;
--   2. a word machine with $112$ words of $W$ bits, whose word operations cost $O(W+S)$ machine steps, together with block moves of $W$ bits between the input or catalytic tape and a word;
--   3. a generic SIMD evaluator for layered vector circuits of symmetric gates, based on Cook's register recursion;
--   4. a sorting vector circuit made of a recursive columnsort network and a constant-depth comparator;
--   5. a clean-memory sorting routine for very long keys.
--
--   This unit contains definitions and supporting lemmas only. The final theorem imports the last unit of the chain.
-- source:
--   Morrison Orozco, Sheffield, Williams, Computing faster with a full memory, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/494.pdf, Section 3.3 (Corollary 1.3 / 3.3, fast catalytic sorting)

import Definitions.hex_a6.hex_c7.Def_CS494X_R1b
import Definitions.hex_8f.hex_e9.Def_CatalyticSorting494_Sorting_SortingInstance

section
set_option autoImplicit false
namespace CS494S.RL
open CS494S CatalyticSorting494.Sorting
variable {x : List Bool} {W S : ℕ}
theorem sub_mod_W {r W' M : ℕ} (h1 : W' ≤ r) (h2 : r < M) : (r + (M - W')) % M = r - W' := by
  rw [show r + (M - W') = (r - W') + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
theorem divLoop_ok (b : ℕ) (st0 : St) (hW1 : 1 ≤ W) (h16 : st0.w 16 = W) (hWW : W < 2 ^ W)
    (hb2 : b < 2 ^ W) (hbd : Bd W st0)
    (h19 : st0.w 19 = 0) (h20 : st0.w 20 = b) (h109 : st0.w 109 = if b < W then 0 else 1) :
    ∃ st' c, Run x W S (.loop 109 (ops divBody)) st0 st' c ∧ st'.w 19 = b / W ∧
      st'.w 20 = b % W ∧ Fr (fun i => i = 19 ∨ i = 20 ∨ i = 41 ∨ i = 109) st0 st' ∧ Bd W st' ∧
      c ≤ (b / W + 1) * (5 * opCost W S) := by
  have h1W : 1 < 2 ^ W := by omega
  obtain ⟨st', c, r, ⟨j, hj19, hj20, hjb, hj109, hj16, hfr, hbd'⟩, hf, hc⟩ :=
    run_loop (x := x) (W := W) (S := S) 109 (ops divBody)
    (fun s => ∃ j, s.w 19 = j ∧ s.w 20 = b - j * W ∧ j * W ≤ b ∧
      s.w 109 = (if b - j * W < W then 0 else 1) ∧ s.w 16 = W ∧
      Fr (fun i => i = 19 ∨ i = 20 ∨ i = 41 ∨ i = 109) st0 s ∧ Bd W s)
    (fun s => s.w 20 / W) (4 * opCost W S) (by
      rintro s ⟨j, h19', h20', hjb, h109', h16', hfr, hbd'⟩ hf
      have hge : W ≤ b - j * W := by
        by_contra hh; rw [h109', if_pos (by omega)] at hf; simp at hf
      have r := run_ops2 (x := x) (W := W) (S := S) divBody (by simp [divBody, NoStk])
        (by simp [divBody]) s
      have hj1 : (j + 1) * W ≤ b := by rw [Nat.succ_mul]; omega
      have hj1' : j + 1 < 2 ^ W := by nlinarith
      have hsub : (s.w 20 + (2 ^ W - W)) % 2 ^ W = b - (j + 1) * W := by
        rw [h20', sub_mod_W hge (by omega), Nat.succ_mul]; omega
      have v20 : (applyAll x W divBody s).w 20 = b - (j + 1) * W := by
        simp [divBody, applyAll, Op.apply, h16', hsub]
      refine ⟨_, _, r, ⟨j + 1, ?_, v20, hj1, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · simp only [divBody, applyAll, Op.apply, set_w]; simp [h19', Nat.mod_eq_of_lt hj1']
      · simp [divBody, applyAll, Op.apply, hsub, h16']
        split_ifs <;> omega
      · simp [divBody, applyAll, Op.apply, h16']
      · exact hfr.trans (applyAll_fr _ _ (by simp [divBody, WritesIn, dst]) (by simp [divBody, Pure]) s)
      · exact applyAll_bd h1W _ (by simp [divBody, Safe]) s hbd'
      · rw [v20, h20']
        have : (b - j * W) / W = (b - (j + 1) * W) / W + 1 := by
          rw [show b - j * W = (b - (j + 1) * W) + W * 1 by rw [Nat.succ_mul]; omega,
            Nat.add_mul_div_left _ _ (by omega)]
        omega
      · simp [divBody])
    st0 ⟨0, h19, by simpa using h20, by simp, by simpa [h20] using h109, h16, Fr.refl _ _, hbd⟩
  have hlt : b - j * W < W := by
    by_contra hh; rw [hj109, if_neg hh] at hf; simp at hf
  have hq : b / W = j := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
  refine ⟨st', c, r, by rw [hj19, hq], ?_, hfr, hbd', ?_⟩
  · rw [hj20, Nat.mod_eq_sub_mul_div, hq, mul_comm]
  · rw [h20] at hc
    have := ctl_le (W := W) (S := S)
    calc c ≤ (b / W + 1) * (4 * opCost W S + ctlCost) := hc
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
end CS494S.RL
namespace CS494S.RL
open CS494S CatalyticSorting494.Sorting
variable {x : List Bool} {W S : ℕ}
theorem Par.q_eq {n b L W f q rr : ℕ} (p : Par n b L W f q rr) : b / W = q ∧ b % W = rr := by
  have h := p.hq
  have hr := p.hrr
  have hW := p.W1
  constructor
  · rw [← h, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]
  · rw [← h, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
theorem pre_ok (n b L W f q rr S : ℕ) (x z : List Bool) (st : St) (h : SCtx n b L W z st)
    (p : Par n b L W f q rr) :
    ∃ st' c, Run x W S preP st st' c ∧ GC n b L W f q rr st' ∧
      Fr (fun i => 16 ≤ i.val) st st' ∧ c ≤ (q + W + 10) * (20 * opCost W S) := by
  have h1W := p.h1W
  have hWlt := p.WltW
  have hW1 := p.W1
  have hLW : 2 ^ L ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by rw [p.hW]; omega)
  have hnbL := p.nbL
  have hbW : b < 2 ^ W := by omega
  have hnW : n < 2 ^ W := by omega
  have hfW := p.fW
  obtain ⟨hqd, hrd⟩ := p.q_eq
  have hb0 := h.bound
  have r1 := run_ops2 (x := x) (W := W) (S := S)
    [.copy 16 0, .shl 16 16, .shl 16 16, .shl 16 16, .shl 16 16] (by simp [NoStk]) (by simp) st
  set s1 := applyAll x W [.copy 16 0, .shl 16 16, .shl 16 16, .shl 16 16, .shl 16 16] st with hs1
  have fr1 : Fr (fun i => 16 ≤ i.val) st s1 :=
    applyAll_fr _ _ (by simp [WritesIn, dst]) (by simp [Pure]) st
  have b1 : Bd W s1 := applyAll_bd h1W _ (by simp [Safe]) st hb0
  have hW16 := p.hW
  have a1 : 2 * L % 2 ^ W = 2 * L := Nat.mod_eq_of_lt (by omega)
  have a2 : 2 * (2 * L) % 2 ^ W = 2 * (2 * L) := Nat.mod_eq_of_lt (by omega)
  have a3 : 2 * (2 * (2 * L)) % 2 ^ W = 2 * (2 * (2 * L)) := Nat.mod_eq_of_lt (by omega)
  have a4 : 2 * (2 * (2 * (2 * L))) % 2 ^ W = 2 * (2 * (2 * (2 * L))) :=
    Nat.mod_eq_of_lt (by omega)
  have s1w16 : s1.w 16 = W := by
    simp [hs1, applyAll, Op.apply, h.w0, a1, a2, a3, a4]; omega
  have s1w1 : s1.w 1 = n := by rw [fr1.1 1 (by decide), h.w1]
  obtain ⟨s2, c2, r2, s2w17, fr2, b2, hc2⟩ :=
    bitlen_spec (x := x) (W := W) (S := S) 17 1 (by decide) (by decide) s1 b1
      (by rw [s1w1]; exact p.hn)
  rw [s1w1, ← p.hf] at s2w17
  rw [s1w1] at hc2
  have r3 := run_ops2 (x := x) (W := W) (S := S) [.zero 41, .inc 41] (by simp [NoStk]) (by simp) s2
  set s3 := applyAll x W [.zero 41, .inc 41] s2 with hs3
  have fr3 : Fr (fun i => 16 ≤ i.val) s2 s3 :=
    applyAll_fr _ _ (by simp [WritesIn, dst]) (by simp [Pure]) s2
  have b3 : Bd W s3 := applyAll_bd h1W _ (by simp [Safe]) s2 b2
  have s3w41 : s3.w 41 = 1 := by simp [hs3, applyAll, Op.apply, Nat.mod_eq_of_lt h1W]
  have s3w17 : s3.w 17 = f := by simp [hs3, applyAll, Op.apply, s2w17]
  obtain ⟨s4, c4, r4, s4w18, fr4', b4, hc4⟩ :=
    shlK_spec (x := x) (W := W) (S := S) 18 41 17 (by decide) (by decide) s3 b3
  have hfW' : 2 ^ f < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) hfW
  rw [s3w41, s3w17, one_mul, Nat.mod_eq_of_lt hfW'] at s4w18
  rw [s3w17] at hc4
  have r5 := run_ops2 (x := x) (W := W) (S := S)
    [.dec 18, .zero 19, .copy 20 2, .lt 41 20 16, .eqz 109 41] (by simp [NoStk]) (by simp) s4
  set s5 := applyAll x W [.dec 18, .zero 19, .copy 20 2, .lt 41 20 16, .eqz 109 41] s4 with hs5
  have fr5 : Fr (fun i => 16 ≤ i.val) s4 s5 :=
    applyAll_fr _ _ (by simp [WritesIn, dst]) (by simp [Pure]) s4
  have b5 : Bd W s5 := applyAll_bd h1W _ (by simp [Safe]) s4 b4
  have fr14 : Fr (fun i => 16 ≤ i.val) st s4 :=
    ((fr1.trans (fr2.mono (by rintro i (rfl|rfl|rfl) <;> decide))).trans fr3).trans
      (fr4'.mono (by rintro i (rfl|rfl|rfl) <;> decide))
  have s4w2 : s4.w 2 = b := by rw [fr14.1 2 (by decide), h.w2]
  have s4w16 : s4.w 16 = W := by
    rw [fr4'.1 16 (by decide)]; simp [hs3, applyAll, Op.apply]; rw [fr2.1 16 (by decide), s1w16]
  have s5w18 : s5.w 18 = 2 ^ f - 1 := by
    simp [hs5, applyAll, Op.apply, s4w18]; exact dec_mod' Nat.one_le_two_pow hfW'
  have s5w19 : s5.w 19 = 0 := by simp [hs5, applyAll, Op.apply]
  have s5w20 : s5.w 20 = b := by simp [hs5, applyAll, Op.apply, s4w2]
  have s5w16 : s5.w 16 = W := by simp [hs5, applyAll, Op.apply, s4w16]
  have s5w109 : s5.w 109 = if b < W then 0 else 1 := by
    simp [hs5, applyAll, Op.apply, s4w2, s4w16]
    split_ifs <;> omega
  obtain ⟨s7, c7, r7, s7w19, s7w20, fr7, b7, hc7⟩ := divLoop_ok (x := x) (S := S) b s5 (by omega)
    s5w16 hWlt hbW b5 s5w19 s5w20 s5w109
  rw [hqd] at s7w19 hc7
  rw [hrd] at s7w20
  have r8 := run_ops2 (x := x) (W := W) (S := S) [.zero 41, .inc 41] (by simp [NoStk]) (by simp) s7
  set s8 := applyAll x W [.zero 41, .inc 41] s7 with hs8
  have fr8 : Fr (fun i => 16 ≤ i.val) s7 s8 :=
    applyAll_fr _ _ (by simp [WritesIn, dst]) (by simp [Pure]) s7
  have b8 : Bd W s8 := applyAll_bd h1W _ (by simp [Safe]) s7 b7
  have s8w41 : s8.w 41 = 1 := by simp [hs8, applyAll, Op.apply, Nat.mod_eq_of_lt h1W]
  have s8w20 : s8.w 20 = rr := by simp [hs8, applyAll, Op.apply, s7w20]
  obtain ⟨s9, c9, r9, s9w21, fr9, b9, hc9⟩ :=
    shlK_spec (x := x) (W := W) (S := S) 21 41 20 (by decide) (by decide) s8 b8
  have hrW : 2 ^ rr < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) p.hrr
  rw [s8w41, s8w20, one_mul, Nat.mod_eq_of_lt hrW] at s9w21
  rw [s8w20] at hc9
  have r10 := run_ops2 (x := x) (W := W) (S := S) [.dec 21] (by simp [NoStk]) (by simp) s9
  have fr10 : Fr (fun i => 16 ≤ i.val) s9 (applyAll x W [.dec 21] s9) :=
    applyAll_fr _ _ (by simp [WritesIn, dst]) (by simp [Pure]) s9
  have b10 : Bd W (applyAll x W [.dec 21] s9) := applyAll_bd h1W _ (by simp [Safe]) s9 b9
  have fr59 : Fr (fun i => 16 ≤ i.val) s5 s9 :=
    ((fr7.mono (by rintro i (rfl|rfl|rfl|rfl) <;> decide)).trans fr8).trans
      (fr9.mono (by rintro i (rfl|rfl|rfl) <;> decide))
  have frall : Fr (fun i => 16 ≤ i.val) st (applyAll x W [.dec 21] s9) :=
    ((fr14.trans fr5).trans fr59).trans fr10
  have k7 : ∀ i : Wd, i ≠ 19 → i ≠ 20 → i ≠ 41 → i ≠ 109 → s7.w i = s5.w i :=
    fun i h1 h2 h3 h4 => fr7.1 i (by simp only [not_or]; exact ⟨h1, h2, h3, h4⟩)
  have k9 : ∀ i : Wd, i ≠ 21 → i ≠ 102 → i ≠ 103 → s9.w i = s8.w i :=
    fun i h1 h2 h3 => fr9.1 i (by simp only [not_or]; exact ⟨h1, h2, h3⟩)
  have g : ∀ i : Wd, i ≠ 21 → (applyAll x W [.dec 21] s9).w i = s9.w i := fun i hi => by
    simp [applyAll, Op.apply, hi]
  have kst : ∀ i : Wd, i.val < 16 → (applyAll x W [.dec 21] s9).w i = st.w i := fun i hi =>
    frall.1 i (by omega)
  refine ⟨_, _, Run.seq r1 (Run.seq r2 (Run.seq r3 (Run.seq r4 (Run.seq r5 (Run.seq r7
    (Run.seq r8 (Run.seq r9 r10))))))), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, frall, ?_⟩
  · rw [kst 0 (by decide), h.w0]
  · rw [kst 1 (by decide), h.w1]
  · rw [kst 2 (by decide), h.w2]
  · rw [kst 3 (by decide), h.w3]
  · rw [g 16 (by decide), k9 16 (by decide) (by decide) (by decide)]
    simp [hs8, applyAll, Op.apply]; rw [k7 16 (by decide) (by decide) (by decide) (by decide), s5w16]
  · rw [g 17 (by decide), k9 17 (by decide) (by decide) (by decide)]
    simp [hs8, applyAll, Op.apply]; rw [k7 17 (by decide) (by decide) (by decide) (by decide)]
    simp [hs5, applyAll, Op.apply]; rw [fr4'.1 17 (by decide), s3w17]
  · rw [g 18 (by decide), k9 18 (by decide) (by decide) (by decide)]
    simp [hs8, applyAll, Op.apply]; rw [k7 18 (by decide) (by decide) (by decide) (by decide), s5w18]
  · rw [g 19 (by decide), k9 19 (by decide) (by decide) (by decide)]
    simp [hs8, applyAll, Op.apply]; exact s7w19
  · rw [g 20 (by decide), k9 20 (by decide) (by decide) (by decide), s8w20]
  · simp [applyAll, Op.apply, s9w21]; exact dec_mod' Nat.one_le_two_pow hrW
  · exact ⟨b10, frall.2.1 ▸ h.ia_lt, frall.2.2.1 ▸ h.da_lt⟩
  · have hlog : Nat.log 2 n + 3 ≤ W + 3 := by have := log_lt_of_lt hnW p.hn; omega
    have e2 : c2 ≤ (W + 3) * (5 * opCost W S) := hc2.trans (Nat.mul_le_mul_right _ hlog)
    have e4 : c4 ≤ (W + 2) * (5 * opCost W S) := hc4.trans (Nat.mul_le_mul_right _ (by omega))
    have e9 : c9 ≤ (W + 2) * (5 * opCost W S) :=
      hc9.trans (Nat.mul_le_mul_right _ (by have := p.hrr; omega))
    simp only [List.length_cons, List.length_nil]
    generalize opCost W S = U at e2 e4 e9 hc7 ⊢
    have f2 : (W + 3) * (5 * U) = 5 * (W * U) + 15 * U := by ring
    have f4 : (W + 2) * (5 * U) = 5 * (W * U) + 10 * U := by ring
    have f7 : (q + 1) * (5 * U) = 5 * (q * U) + 5 * U := by ring
    have fg : (q + W + 10) * (20 * U) = 20 * (q * U) + 20 * (W * U) + 200 * U := by ring
    rw [f2] at e2; rw [f4] at e4 e9; rw [f7] at hc7; rw [fg]
    omega
end CS494S.RL
end

section
set_option autoImplicit false
namespace CS494S.RL
open CS494S CatalyticSorting494.Sorting
variable {x : List Bool} {W S : ℕ}
theorem addr_ok (d i : Wd) (hd : d ≠ 104 ∧ d ≠ 105 ∧ d ≠ 106 ∧ d ≠ i ∧ d ≠ 3)
    (hi : i ≠ 104 ∧ i ≠ 105 ∧ i ≠ 106) (st : St) (hb : Bd W st) (h1W : 1 < 2 ^ W)
    (hlt : st.w 3 + st.w 2 * st.w i < 2 ^ W) :
    ∃ st' c, Run x W S (addrP d i) st st' c ∧ st'.w d = st.w 3 + st.w 2 * st.w i ∧
      Fr (fun j => j = d ∨ j = 104 ∨ j = 105 ∨ j = 106) st st' ∧ Bd W st' ∧
      c ≤ (st.w i + 4) * (5 * opCost W S) := by
  obtain ⟨s1, c1, r1, h1, fr1, b1, hc1⟩ := mulK_spec (x := x) (W := W) (S := S) d 2 i
    ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1⟩ (by decide) hi st hb
  rw [Nat.mod_eq_of_lt (by omega)] at h1
  have r2 := run_ops2 (x := x) (W := W) (S := S) [.add d d 3] (by simp [NoStk]) (by simp) s1
  have s13 : s1.w 3 = st.w 3 := fr1.1 3 (by
    simp only [not_or]; exact ⟨Ne.symm hd.2.2.2.2, by decide, by decide, by decide⟩)
  refine ⟨_, _, Run.seq r1 r2, ?_, ?_, applyAll_bd h1W _ (by simp [Safe]) s1 b1, ?_⟩
  · simp [applyAll, Op.apply, h1, s13]
    rw [Nat.mod_eq_of_lt (by omega)]; ring
  · exact fr1.trans (applyAll_fr _ _ (by simp [WritesIn, dst]) (by simp [Pure]) s1)
  · simp only [List.length_cons, List.length_nil]
    have : (st.w i + 3) * (5 * opCost W S) + 1 * opCost W S ≤ (st.w i + 4) * (5 * opCost W S) := by
      generalize opCost W S = U; ring_nf; omega
    omega
theorem getF_ok (d i : Wd)
    (hd : d ≠ 41 ∧ d ≠ 100 ∧ d ≠ 101 ∧ d ≠ 104 ∧ d ≠ 105 ∧ d ≠ 106 ∧ d ≠ 18)
    (hi : i ≠ 41 ∧ i ≠ 104 ∧ i ≠ 105 ∧ i ≠ 106) (st : St) (hb : Bd W st) (h1W : 1 < 2 ^ W)
    (hlt : st.w 17 * st.w i < 2 ^ W) :
    ∃ st' c, Run x W S (getFP d i) st st' c ∧
      st'.w d = st.w 22 / 2 ^ (st.w 17 * st.w i) &&& st.w 18 ∧
      Fr (fun j => j = d ∨ j = 41 ∨ j = 100 ∨ j = 101 ∨ j = 104 ∨ j = 105 ∨ j = 106) st st' ∧
      Bd W st' ∧ c ≤ (st.w i + st.w 17 * st.w i + 6) * (5 * opCost W S) := by
  obtain ⟨s1, c1, r1, h1, fr1, b1, hc1⟩ := mulK_spec (x := x) (W := W) (S := S) 41 17 i
    ⟨by decide, by decide, by decide, Ne.symm hi.1⟩ (by decide) hi.2 st hb
  rw [Nat.mod_eq_of_lt hlt] at h1
  obtain ⟨s2, c2, r2, h2, fr2, b2, hc2⟩ := shrK_spec (x := x) (W := W) (S := S) d 22 41
    ⟨hd.2.1, hd.2.2.1⟩ (by decide) s1 b1
  have r3 := run_ops2 (x := x) (W := W) (S := S) [.band d d 18] (by simp [NoStk]) (by simp) s2
  have s1_22 : s1.w 22 = st.w 22 := fr1.1 22 (by simp only [not_or]; decide)
  have s2_18 : s2.w 18 = st.w 18 := by
    rw [fr2.1 18 (by simp only [not_or]; exact ⟨Ne.symm hd.2.2.2.2.2.2, by decide, by decide⟩)]
    exact fr1.1 18 (by simp only [not_or]; decide)
  refine ⟨_, _, Run.seq r1 (Run.seq r2 r3), ?_, ?_, applyAll_bd h1W _ (by simp [Safe]) s2 b2, ?_⟩
  · simp [applyAll, Op.apply, h2, h1, s1_22, s2_18]
  · refine ((fr1.mono ?_).trans (fr2.mono ?_)).trans
      ((applyAll_fr (fun j => j = d) _ (by simp [WritesIn, dst]) (by simp [Pure]) s2).mono ?_)
    · rintro j (h|h|h|h) <;> simp [h]
    · rintro j (h|h|h) <;> simp [h]
    · rintro j h; simp [h]
  · rw [h1] at hc2
    simp only [List.length_cons, List.length_nil]
    generalize opCost W S = U at hc1 hc2 ⊢
    have e1 : (st.w i + 3) * (5 * U) = 5 * (st.w i * U) + 15 * U := by ring
    have e2 : (st.w 17 * st.w i + 2) * (5 * U) = 5 * (st.w 17 * st.w i * U) + 10 * U := by ring
    have e3 : (st.w i + st.w 17 * st.w i + 6) * (5 * U) =
      5 * (st.w i * U) + 5 * (st.w 17 * st.w i * U) + 30 * U := by ring
    rw [e1] at hc1; rw [e2] at hc2; rw [e3]
    omega
theorem rdBits_shift (l : List Bool) (a s K N : ℕ) (h : s + K ≤ N) :
    rdBits l (a + s) K = rdBits l a N / 2 ^ s % 2 ^ K := by
  apply rdBits_eq_of
  intro t ht
  rw [rdBits_testBit]
  simp [show s + t < N by omega, Nat.add_assoc]
theorem cmp_upd (u v s K X Y : ℕ) (hX : X = u / 2 ^ s % 2 ^ K) (hY : Y = v / 2 ^ s % 2 ^ K)
    (P : Prop) [Decidable P] (hP : P ↔ u % 2 ^ s < v % 2 ^ s) :
    (if (P ∧ ¬ Y < X) ∨ X < Y then 1 else 0 : ℕ) =
      if u % 2 ^ (s + K) < v % 2 ^ (s + K) then 1 else 0 := by
  have key := lt_chunk (s := s) (A := u % 2 ^ s) (B := v % 2 ^ s) (X := X) (Y := Y)
    (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
  rw [hX, hY, ← mod_split, ← mod_split] at key
  rw [← hX, ← hY] at key
  apply if_congr _ rfl rfl
  rw [key, hP]
  constructor
  · rintro (⟨h1, h2⟩ | h) <;> omega
  · rintro (h | ⟨h1, h2⟩) <;> omega
theorem cmp_ok (st : St) (hW1 : 1 ≤ W) (q rr : ℕ) (hrr : rr ≤ W) (hbd : BdA W st)
    (h16 : st.w 16 = W) (h19 : st.w 19 = q) (h21 : st.w 21 = 2 ^ rr - 1)
    (hA : st.w 26 + (q + 1) * W < 2 ^ W) (hB : st.w 30 + (q + 1) * W < 2 ^ W) :
    ∃ st' c, Run x W S cmpP st st' c ∧
      st'.w 31 = (if rdBits x (st.w 26) (q * W + rr) < rdBits x (st.w 30) (q * W + rr)
        then 1 else 0) ∧
      Keep (fun i => 31 ≤ i.val) st st' ∧ st'.da = st.da ∧ st'.dirty = st.dirty ∧
      st'.stk = st.stk ∧ BdA W st' ∧ c ≤ (q + 3) * (15 * opCost W S) := by
  set A := st.w 26 with hAd
  set B := st.w 30 with hBd
  set N := q * W + rr with hN
  set u := rdBits x A N with hu
  set v := rdBits x B N with hv
  have h1W : 1 < 2 ^ W := Nat.one_lt_two_pow (by omega)
  have r1 := run_ops2 (x := x) (W := W) (S := S) [.copy 32 26, .copy 33 30, .zero 31]
    (by simp [NoStk]) (by simp) st
  set s1 := applyAll x W [.copy 32 26, .copy 33 30, .zero 31] st with hs1
  have b1 : BdA W s1 := applyAll_bdA hW1 _ (by simp [NoStk]) st hbd
  have k1 : Keep (fun i => 31 ≤ i.val) st s1 :=
    applyAll_keep _ _ (by simp [WritesIn, dst]) st
  have p1 := applyAll_pure (x := x) (W := W) [.copy 32 26, .copy 33 30, .zero 31]
    (by simp [Pure]) st
  let Inv : ℕ → St → Prop := fun t s => s.w 32 = A + t * W ∧ s.w 33 = B + t * W ∧
    s.w 31 = (if u % 2 ^ (t * W) < v % 2 ^ (t * W) then 1 else 0) ∧
    Keep (fun i => 31 ≤ i.val) st s ∧ s.da = st.da ∧ s.dirty = st.dirty ∧ s.stk = st.stk ∧
    BdA W s
  have s1_19 : s1.w 19 = q := by rw [k1 19 (by decide), h19]
  obtain ⟨s2, c2, r2, ⟨i32, i33, i31, ik, ida, idt, istk, ibd⟩, hc2⟩ :=
    forK_run (x := x) (W := W) (S := S) 38 39 19 (by decide) (by decide) (ops cmpBody) Inv
      (11 * opCost W S)
      (by
        rintro t s v' hv ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
        refine ⟨a1, a2, a3, ?_, a5, a6, a7, ⟨a8.1.set _ hv, a8.2⟩⟩
        intro i hi
        rw [set_w, if_neg (by rintro rfl; exact hi (by decide))]
        exact a4 i hi)
      (by
        rintro t s v' hv ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
        refine ⟨a1, a2, a3, ?_, a5, a6, a7, ⟨a8.1.set _ hv, a8.2⟩⟩
        intro i hi
        rw [set_w, if_neg (by rintro rfl; exact hi (by decide))]
        exact a4 i hi)
      s1 (by rw [s1_19, ← h19]; exact hbd.1 19)
      (by
        rintro t ht s ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ hc
        rw [s1_19] at ht
        have r := run_ops2 (x := x) (W := W) (S := S) cmpBody (by simp [cmpBody, NoStk])
          (by simp [cmpBody]) s
        have s16 : s.w 16 = W := by rw [a4 16 (by decide), h16]
        have tq : (t + 1) * W ≤ q * W := Nat.mul_le_mul_right _ ht
        rw [Nat.succ_mul] at tq
        have hA' := hA
        have hB' := hB
        rw [Nat.succ_mul] at hA' hB'
        have eA : A + t * W + W < 2 ^ W := by omega
        have eB : B + t * W + W < 2 ^ W := by omega
        have tN : t * W + W ≤ N := by omega
        have hX : rdBits x (A + t * W) W = u / 2 ^ (t * W) % 2 ^ W :=
          rdBits_shift x A (t * W) W N tN
        have hY : rdBits x (B + t * W) W = v / 2 ^ (t * W) % 2 ^ W :=
          rdBits_shift x B (t * W) W N tN
        refine ⟨_, _, r, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · simp [cmpBody, applyAll, Op.apply, a1, s16]
          rw [Nat.mod_eq_of_lt eA]; ring
        · simp [cmpBody, applyAll, Op.apply, a2, s16]
          rw [Nat.mod_eq_of_lt eB]; ring
        · simp only [cmpBody, applyAll, Op.apply, set_w]
          simp [a1, a2, a3, hX, hY, band01, bor01]
          rw [show (t + 1) * W = t * W + W by ring,
            ← cmp_upd u v (t * W) W _ _ rfl rfl (u % 2 ^ (t * W) < v % 2 ^ (t * W)) Iff.rfl]
          apply if_congr _ rfl rfl
          simp [not_lt]
        · exact a4.trans (applyAll_keep (fun i : Wd => 31 ≤ i.val) cmpBody
            (by simp [cmpBody, WritesIn, dst]) s)
        · simp [cmpBody, applyAll, Op.apply, a5]
        · simp [cmpBody, applyAll, Op.apply, a6]
        · simp [cmpBody, applyAll, Op.apply, a7]
        · exact applyAll_bdA hW1 _ (by simp [cmpBody, NoStk]) s a8
        · have : (38 : Wd) ≠ 39 := by decide
          simp [cmpBody, applyAll, Op.apply, hc]
        · simp [cmpBody])
      ⟨by simp [hs1, applyAll, Op.apply, hAd], by simp [hs1, applyAll, Op.apply, hBd],
        by simp [hs1, applyAll, Op.apply, Nat.mod_one], k1, p1.2.1, p1.2.2.1, p1.2.2.2, b1⟩
  rw [s1_19] at hc2 i32 i33 i31
  have r3 := run_ops2 (x := x) (W := W) (S := S) cmpLast (by simp [cmpLast, NoStk])
    (by simp [cmpLast]) s2
  have s2_21 : s2.w 21 = 2 ^ rr - 1 := by rw [ik 21 (by decide), h21]
  have hX : rdBits x (A + q * W) W % 2 ^ rr = u / 2 ^ (q * W) % 2 ^ rr := by
    rw [← Nat.and_two_pow_sub_one_eq_mod, rdBits_and_mask _ _ _ _ hrr]
    exact rdBits_shift x A (q * W) rr N le_rfl
  have hY : rdBits x (B + q * W) W % 2 ^ rr = v / 2 ^ (q * W) % 2 ^ rr := by
    rw [← Nat.and_two_pow_sub_one_eq_mod, rdBits_and_mask _ _ _ _ hrr]
    exact rdBits_shift x B (q * W) rr N le_rfl
  have hu : u < 2 ^ N := rdBits_lt _ _ _
  have hv : v < 2 ^ N := rdBits_lt _ _ _
  refine ⟨_, _, Run.seq r1 (Run.seq r2 r3), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [cmpLast, applyAll, Op.apply, set_w]
    simp [i32, i33, i31, s2_21, hX, hY, band01, bor01]
    have fin : (if u % 2 ^ (q * W + rr) < v % 2 ^ (q * W + rr) then 1 else 0 : ℕ) =
        if u < v then 1 else 0 := by
      rw [← hN, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv]
    rw [← fin, ← cmp_upd u v (q * W) rr _ _ rfl rfl (u % 2 ^ (q * W) < v % 2 ^ (q * W)) Iff.rfl]
    apply if_congr _ rfl rfl
    simp [not_lt]
  · exact ik.trans (applyAll_keep (fun i : Wd => 31 ≤ i.val) cmpLast
      (by simp [cmpLast, WritesIn, dst]) s2)
  · simp [cmpLast, applyAll, Op.apply, ida]
  · simp [cmpLast, applyAll, Op.apply, idt]
  · simp [cmpLast, applyAll, Op.apply, istk]
  · exact applyAll_bdA hW1 _ (by simp [cmpLast, NoStk]) s2 ibd
  · simp only [cmpLast, List.length_cons, List.length_nil]
    generalize opCost W S = U at hc2 ⊢
    have e1 : (q + 2) * (11 * U + 3 * U) = 14 * (q * U) + 28 * U := by ring
    have e2 : (q + 3) * (15 * U) = 15 * (q * U) + 45 * U := by ring
    rw [e1] at hc2; rw [e2]
    omega
end CS494S.RL
end

section
set_option autoImplicit false
namespace CS494S.RL
open CS494S CatalyticSorting494.Sorting
variable {S : ℕ}
theorem key_read {n b L W f q rr : ℕ} (p : Par n b L W f q rr) (keys : List ℕ)
    (hk : IsKeyList n b keys) (e : ℕ) (he : e < n) :
    rdBits (encodeKeys n b keys) (3 * L + 1 + b * e) (q * W + rr) = keys.getD e 0 := by
  rw [p.hq, p.hL, mul_comm b e, show 3 * (Nat.log 2 (n + b) + 1) + 1 + e * b =
    3 * (Nat.log 2 (n + b) + 1) + 1 + e * b + 0 by rfl,
    rdBits_key n b keys e 0 b (by rw [hk.1]; exact he) (by omega)]
  have : keys.getD e 0 < 2 ^ b := hk.2 _ (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hk.1]; exact he)]
    simp)
  rw [pow_zero, Nat.div_one, Nat.mod_eq_of_lt this]
def Srt (keys ℓ : List ℕ) (m : ℕ) : Prop :=
  ℓ.length = m ∧ ℓ.Perm (List.range m) ∧ ℓ.Pairwise (fun i j => keys.getD i 0 ≤ keys.getD j 0)
theorem Srt.lt {keys ℓ : List ℕ} {m : ℕ} (h : Srt keys ℓ m) (j : ℕ) (hj : j < m) :
    ℓ.getD j 0 < m := by
  have hm : ℓ.getD j 0 ∈ ℓ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [h.1]; exact hj)]
    simp
  have := h.2.1.mem_iff.mp hm
  simpa using this
theorem Srt.fits {keys ℓ : List ℕ} {m f : ℕ} (h : Srt keys ℓ m) (hm : m ≤ 2 ^ f) : Fits f ℓ :=
  fun a ha => by have := h.2.1.mem_iff.mp ha; simp at this; omega
theorem Srt.le {keys ℓ : List ℕ} {m : ℕ} (h : Srt keys ℓ m) (i j : ℕ) (hij : i < j) (hj : j < m) :
    keys.getD (ℓ.getD i 0) 0 ≤ keys.getD (ℓ.getD j 0) 0 := by
  have h3 := List.pairwise_iff_getElem.mp h.2.2 i j (by rw [h.1]; omega) (by rw [h.1]; omega) hij
  have e1 : ℓ.getD i 0 = ℓ[i]'(by rw [h.1]; omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [h.1]; omega)]; rfl
  have e2 : ℓ.getD j 0 = ℓ[j]'(by rw [h.1]; omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [h.1]; omega)]; rfl
  rw [e1, e2]; exact h3
def SJ (W : ℕ) (keys ℓ : List ℕ) (m A : ℕ) (st0 s : St) : Prop :=
  ∃ lo hi, s.w 24 = lo ∧ s.w 25 = hi ∧ lo ≤ hi ∧ hi ≤ m ∧
    (∀ j < lo, keys.getD (ℓ.getD j 0) 0 ≤ keys.getD m 0) ∧
    (∀ j, hi ≤ j → j < m → keys.getD m 0 < keys.getD (ℓ.getD j 0) 0) ∧
    s.w 27 = (if lo < hi then 1 else 0) ∧ s.w 26 = A ∧ Keep (fun i => 24 ≤ i.val) st0 s ∧
    s.da = st0.da ∧ s.dirty = st0.dirty ∧ s.stk = st0.stk ∧ BdA W s
theorem log_half (d d' : ℕ) (hd : 0 < d) (h : d' ≤ d / 2) :
    Nat.log 2 (2 * d') < Nat.log 2 (2 * d) := by
  have e : Nat.log 2 (2 * d) = Nat.log 2 d + 1 := by
    rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
  rw [e]
  rcases Nat.eq_zero_or_pos d' with h0 | h0
  · simp [h0]
  · have e' : Nat.log 2 (2 * d') = Nat.log 2 d' + 1 := by
      rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
    rw [e']
    have : Nat.log 2 d' ≤ Nat.log 2 (d / 2) := Nat.log_mono_right h
    rw [Nat.log_div_base] at this
    have : 1 ≤ Nat.log 2 d := Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega
theorem probe_ok {n b L W f q rr : ℕ} (p : Par n b L W f q rr) (keys : List ℕ)
    (hk : IsKeyList n b keys) (ℓ : List ℕ) (m : ℕ) (hm : m < n) (hs : Srt keys ℓ m)
    (st0 : St) (g : GC n b L W f q rr st0) (h22 : st0.w 22 = enc f ℓ) (h23 : st0.w 23 = m)
    (s : St) (hJ : SJ W keys ℓ m (3 * L + 1 + b * m) st0 s) (hf : s.w 27 % 2 = 1) :
    ∃ s' c, Run (encodeKeys n b keys) W S probeP s s' c ∧
      SJ W keys ℓ m (3 * L + 1 + b * m) st0 s' ∧
      Nat.log 2 (2 * (s'.w 25 - s'.w 24)) < Nat.log 2 (2 * (s.w 25 - s.w 24)) ∧
      c ≤ (W + q + 8) * (15 * opCost W S) := by
  set x := encodeKeys n b keys with hx
  obtain ⟨lo, hi, h24, h25, hlh, hhm, hlo, hhi, h27, h26, hk0, hda, hdt, hstk, hbd⟩ := hJ
  have hlt : lo < hi := by
    by_contra hh; rw [h27, if_neg hh] at hf; simp at hf
  have gs : GC n b L W f q rr s := g.of_keep hk0 (fun i h => by omega) hbd
  have s22 : s.w 22 = enc f ℓ := by rw [hk0 22 (by decide), h22]
  have h1W := p.h1W
  have hW1 : 1 ≤ W := by have := p.W1; omega
  have hWlt := p.WltW
  have hnW : n + 1 ≤ W := by
    have := p.fn; have : 1 ≤ f := by rw [p.hf]; omega
    nlinarith
  have hfn := p.fn
  have hbig := p.big
  have hqW := p.qW
  have hnf := p.nf
  have r1 := run_ops2 (x := x) (W := W) (S := S) [.add 28 24 25, .shr 28 28] (by simp [NoStk])
    (by simp) s
  set s1 := applyAll x W [.add 28 24 25, .shr 28 28] s with hs1
  have k1 : Keep (fun i => 24 ≤ i.val) s s1 := applyAll_keep _ _ (by simp [WritesIn, dst]) s
  have p1 := applyAll_pure (x := x) (W := W) [.add 28 24 25, .shr 28 28] (by simp [Pure]) s
  have b1 : BdA W s1 := applyAll_bdA hW1 _ (by simp [NoStk]) s hbd
  set mid := (lo + hi) / 2 with hmid
  have s1w28 : s1.w 28 = mid := by
    simp [hs1, applyAll, Op.apply, h24, h25]; rw [Nat.mod_eq_of_lt (by omega)]
  have g1 : GC n b L W f q rr s1 := gs.of_keep k1 (fun i h => by omega) b1
  have hmidm : mid < m := by omega
  have hfm : f * mid < 2 ^ W := by
    have : f * mid ≤ f * (n + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨s2, c2, r2, s2w29, fr2, bd2, hc2⟩ := getF_ok (x := x) (W := W) (S := S) 29 28
    (by decide) (by decide) s1 b1.1 h1W (by rw [g1.w17, s1w28]; exact hfm)
  have s1w22 : s1.w 22 = enc f ℓ := by rw [k1 22 (by decide), s22]
  have hfits : Fits f ℓ := hs.fits (by omega)
  rw [s1w22, g1.w17, g1.w18, s1w28, enc_field f ℓ hfits mid (by rw [hs.1]; exact hmidm)] at s2w29
  set e := ℓ.getD mid 0 with he
  have hem : e < m := hs.lt mid hmidm
  have b2 : BdA W s2 := b1.of_fr fr2 bd2
  have k2 : Keep (fun i => 24 ≤ i.val) s1 s2 :=
    (fr2.mono (by rintro i (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide)).1
  have g2 : GC n b L W f q rr s2 := g1.of_keep k2 (fun i h => by omega) b2
  have hbe : b * e + b ≤ n * b := by
    rw [mul_comm n b, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  have hbm : b * m + b ≤ n * b := by
    rw [mul_comm n b, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨s3, c3, r3, s3w30, fr3, bd3, hc3⟩ := addr_ok (x := x) (W := W) (S := S) 30 29
    (by decide) (by decide) s2 bd2 h1W (by rw [g2.w3, g2.w2, s2w29]; omega)
  rw [g2.w3, g2.w2, s2w29] at s3w30
  have b3 : BdA W s3 := b2.of_fr fr3 bd3
  have k3 : Keep (fun i => 24 ≤ i.val) s2 s3 :=
    (fr3.mono (by rintro i (rfl|rfl|rfl|rfl) <;> decide)).1
  have g3 : GC n b L W f q rr s3 := g2.of_keep k3 (fun i h => by omega) b3
  have s3w26 : s3.w 26 = 3 * L + 1 + b * m := by
    rw [fr3.1 26 (by decide), fr2.1 26 (by decide), ← h26]
    simp [hs1, applyAll, Op.apply]
  have hA : s3.w 26 + (q + 1) * W < 2 ^ W := by
    have e' : s3.w 26 + (q + 1) * W = 3 * L + 1 + b * m + q * W + W := by rw [s3w26]; ring
    rw [e']; omega
  have hB : s3.w 30 + (q + 1) * W < 2 ^ W := by
    have e' : s3.w 30 + (q + 1) * W = 3 * L + 1 + b * e + q * W + W := by rw [s3w30]; ring
    rw [e']; omega
  obtain ⟨s4, c4, r4, s4w31, k4, da4, dt4, stk4, b4, hc4⟩ := cmp_ok (x := x) (S := S) s3 hW1 q rr
    (le_of_lt p.hrr) b3 g3.w16 g3.w19 g3.w21 hA hB
  rw [s3w26, s3w30, key_read p keys hk m hm, key_read p keys hk e (by omega)] at s4w31
  have k4' : Keep (fun i => 24 ≤ i.val) s3 s4 := k4.mono (fun i h => by omega)
  have s4w28 : s4.w 28 = mid := by
    rw [k4 28 (by decide), fr3.1 28 (by decide), fr2.1 28 (by decide), s1w28]
  have s4w26 : s4.w 26 = 3 * L + 1 + b * m := by rw [k4 26 (by decide), s3w26]
  have kall : Keep (fun i => 24 ≤ i.val) st0 s4 := hk0.trans (k1.trans (k2.trans (k3.trans k4')))
  have da4' : s4.da = st0.da := by rw [da4, fr3.2.2.1, fr2.2.2.1, p1.2.1, hda]
  have dt4' : s4.dirty = st0.dirty := by rw [dt4, fr3.2.2.2.1, fr2.2.2.2.1, p1.2.2.1, hdt]
  have stk4' : s4.stk = st0.stk := by rw [stk4, fr3.2.2.2.2, fr2.2.2.2.2, p1.2.2.2, hstk]
  have s4w24 : s4.w 24 = lo := by
    rw [k4 24 (by decide), fr3.1 24 (by decide), fr2.1 24 (by decide)]
    simp [hs1, applyAll, Op.apply, h24]
  have s4w25 : s4.w 25 = hi := by
    rw [k4 25 (by decide), fr3.1 25 (by decide), fr2.1 25 (by decide)]
    simp [hs1, applyAll, Op.apply, h25]
  have cost4 : 2 * opCost W S + c2 + c3 + c4 ≤ (W + q + 8) * (15 * opCost W S) -
      4 * opCost W S := by
    rw [s1w28, g1.w17] at hc2
    rw [s2w29] at hc3
    have hm1 : mid ≤ W := by omega
    have hm2 : f * mid ≤ W := by
      have : f * mid ≤ f * (n + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    have hc2' : c2 ≤ (W + W + 6) * (5 * opCost W S) :=
      hc2.trans (Nat.mul_le_mul_right _ (by omega))
    have hc3' : c3 ≤ (W + 4) * (5 * opCost W S) :=
      hc3.trans (Nat.mul_le_mul_right _ (by omega))
    generalize opCost W S = U at hc2' hc3' hc4 ⊢
    have e1 : (W + W + 6) * (5 * U) = 10 * (W * U) + 30 * U := by ring
    have e2 : (W + 4) * (5 * U) = 5 * (W * U) + 20 * U := by ring
    have e3 : (q + 3) * (15 * U) = 15 * (q * U) + 45 * U := by ring
    have e4 : (W + q + 8) * (15 * U) = 15 * (W * U) + 15 * (q * U) + 120 * U := by ring
    rw [e1] at hc2'; rw [e2] at hc3'; rw [e3] at hc4; rw [e4]
    omega
  have hctl := ctl_le (W := W) (S := S)
  by_cases hc : keys.getD m 0 < keys.getD e 0
  · 
    have r5 := run_ops2 (x := x) (W := W) (S := S) [.copy 25 28] (by simp [NoStk]) (by simp) s4
    set s5 := applyAll x W [.copy 25 28] s4 with hs5
    have r6 := run_ops2 (x := x) (W := W) (S := S) [.lt 27 24 25] (by simp [NoStk]) (by simp) s5
    have hite : Run x W S (.ite 31 (ops [.copy 25 28]) (ops [.copy 24 28, .inc 24])) s4 s5
        (1 * opCost W S + ctlCost) :=
      Run.iteT (by rw [s4w31, if_pos hc]) r5
    refine ⟨_, _, Run.seq r1 (Run.seq r2 (Run.seq r3 (Run.seq r4 (Run.seq hite r6)))), ?_, ?_, ?_⟩
    · refine ⟨lo, mid, ?_, ?_, by omega, by omega, hlo, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hs5, applyAll, Op.apply, s4w24]
      · simp [hs5, applyAll, Op.apply, s4w28]
      · intro j hj1 hj2
        rcases Nat.eq_or_lt_of_le hj1 with h | h
        · rw [← h]; exact hc
        · exact lt_of_lt_of_le hc (hs.le mid j h hj2)
      · simp [hs5, applyAll, Op.apply, s4w24, s4w28]
      · simp [hs5, applyAll, Op.apply, s4w26]
      · exact kall.trans (applyAll_keep (fun i : Wd => 24 ≤ i.val) _
          (by simp [WritesIn, dst]) _ |>.trans (applyAll_keep (fun i : Wd => 24 ≤ i.val) _
          (by simp [WritesIn, dst]) _))
      · simp [hs5, applyAll, Op.apply, da4']
      · simp [hs5, applyAll, Op.apply, dt4']
      · simp [hs5, applyAll, Op.apply, stk4']
      · exact applyAll_bdA hW1 _ (by simp [NoStk]) _ (applyAll_bdA hW1 _ (by simp [NoStk]) _ b4)
    · have e5 : (applyAll x W [.lt 27 24 25] s5).w 25 - (applyAll x W [.lt 27 24 25] s5).w 24 =
          mid - lo := by simp [hs5, applyAll, Op.apply, s4w24, s4w28]
      rw [e5, h24, h25]
      exact log_half (hi - lo) (mid - lo) (by omega) (by omega)
    · simp only [List.length_cons, List.length_nil]
      omega
  · 
    have r5 := run_ops2 (x := x) (W := W) (S := S) [.copy 24 28, .inc 24] (by simp [NoStk])
      (by simp) s4
    set s5 := applyAll x W [.copy 24 28, .inc 24] s4 with hs5
    have r6 := run_ops2 (x := x) (W := W) (S := S) [.lt 27 24 25] (by simp [NoStk]) (by simp) s5
    have hite : Run x W S (.ite 31 (ops [.copy 25 28]) (ops [.copy 24 28, .inc 24])) s4 s5
        (2 * opCost W S + ctlCost) :=
      Run.iteF (by rw [s4w31, if_neg hc]) r5
    have hm1 : mid + 1 < 2 ^ W := by omega
    refine ⟨_, _, Run.seq r1 (Run.seq r2 (Run.seq r3 (Run.seq r4 (Run.seq hite r6)))), ?_, ?_, ?_⟩
    · refine ⟨mid + 1, hi, ?_, ?_, by omega, hhm, ?_, hhi, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hs5, applyAll, Op.apply, s4w28, Nat.mod_eq_of_lt hm1]
      · simp [hs5, applyAll, Op.apply, s4w25]
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
        · exact le_trans (hs.le j mid h hmidm) (not_lt.mp hc)
        · rw [h]; exact not_lt.mp hc
      · simp [hs5, applyAll, Op.apply, s4w25, s4w28, Nat.mod_eq_of_lt hm1]
      · simp [hs5, applyAll, Op.apply, s4w26]
      · exact kall.trans (applyAll_keep (fun i : Wd => 24 ≤ i.val) _
          (by simp [WritesIn, dst]) _ |>.trans (applyAll_keep (fun i : Wd => 24 ≤ i.val) _
          (by simp [WritesIn, dst]) _))
      · simp [hs5, applyAll, Op.apply, da4']
      · simp [hs5, applyAll, Op.apply, dt4']
      · simp [hs5, applyAll, Op.apply, stk4']
      · exact applyAll_bdA hW1 _ (by simp [NoStk]) _ (applyAll_bdA hW1 _ (by simp [NoStk]) _ b4)
    · have e5 : (applyAll x W [.lt 27 24 25] s5).w 25 - (applyAll x W [.lt 27 24 25] s5).w 24 =
          hi - (mid + 1) := by simp [hs5, applyAll, Op.apply, s4w25, s4w28, Nat.mod_eq_of_lt hm1]
      rw [e5, h24, h25]
      exact log_half (hi - lo) (hi - (mid + 1)) (by omega) (by omega)
    · simp only [List.length_cons, List.length_nil]
      omega
end CS494S.RL
end

section
set_option autoImplicit false
namespace CS494S.RL
open CS494S CatalyticSorting494.Sorting
variable {S : ℕ}
theorem search_ok {n b L W f q rr : ℕ} (p : Par n b L W f q rr) (keys : List ℕ)
    (hk : IsKeyList n b keys) (ℓ : List ℕ) (m : ℕ) (hm : m < n) (hs : Srt keys ℓ m)
    (st0 : St) (g : GC n b L W f q rr st0) (h22 : st0.w 22 = enc f ℓ) (h23 : st0.w 23 = m) :
    ∃ st' c, Run (encodeKeys n b keys) W S searchP st0 st' c ∧
      ∃ lo, st'.w 24 = lo ∧ lo ≤ m ∧
        (∀ j < lo, keys.getD (ℓ.getD j 0) 0 ≤ keys.getD m 0) ∧
        (∀ j, lo ≤ j → j < m → keys.getD m 0 < keys.getD (ℓ.getD j 0) 0) ∧
        Keep (fun i => 24 ≤ i.val) st0 st' ∧ st'.da = st0.da ∧ st'.dirty = st0.dirty ∧
        st'.stk = st0.stk ∧ BdA W st' ∧
        c ≤ (Nat.log 2 n + 4) * ((W + q + 9) * (15 * opCost W S)) := by
  set x := encodeKeys n b keys with hx
  have h1W := p.h1W
  have hW1 : 1 ≤ W := by have := p.W1; omega
  have hbig := p.big
  have hnW : n + 1 ≤ W := by
    have := p.fn; have : 1 ≤ f := by rw [p.hf]; omega
    nlinarith
  have r1 := run_ops2 (x := x) (W := W) (S := S) [.zero 24, .copy 25 23, .lt 27 24 25]
    (by simp [NoStk]) (by simp) st0
  set s1 := applyAll x W [.zero 24, .copy 25 23, .lt 27 24 25] st0 with hs1
  have b1 : BdA W s1 := applyAll_bdA hW1 _ (by simp [NoStk]) st0 g.bd
  have k1 : Keep (fun i => 24 ≤ i.val) st0 s1 := applyAll_keep _ _ (by simp [WritesIn, dst]) st0
  have p1 := applyAll_pure (x := x) (W := W) [.zero 24, .copy 25 23, .lt 27 24 25]
    (by simp [Pure]) st0
  have g1 : GC n b L W f q rr s1 := g.of_keep k1 (fun i h => by omega) b1
  have s1w23 : s1.w 23 = m := by rw [k1 23 (by decide), h23]
  have hbm : b * m ≤ n * b := by rw [mul_comm n b]; exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨s2, c2, r2, s2w26, fr2, bd2, hc2⟩ := addr_ok (x := x) (W := W) (S := S) 26 23
    (by decide) (by decide) s1 b1.1 h1W (by rw [g1.w3, g1.w2, s1w23]; omega)
  rw [g1.w3, g1.w2, s1w23] at s2w26
  rw [s1w23] at hc2
  have b2 : BdA W s2 := b1.of_fr fr2 bd2
  have k2 : Keep (fun i => 24 ≤ i.val) s1 s2 :=
    (fr2.mono (by rintro i (rfl|rfl|rfl|rfl) <;> decide)).1
  have hJ0 : SJ W keys ℓ m (3 * L + 1 + b * m) st0 s2 := by
    refine ⟨0, m, ?_, ?_, by omega, le_rfl, by simp, fun j h1 h2 => by omega, ?_, s2w26,
      k1.trans k2, ?_, ?_, ?_, b2⟩
    · rw [fr2.1 24 (by decide)]; simp [hs1, applyAll, Op.apply]
    · rw [fr2.1 25 (by decide)]; simp [hs1, applyAll, Op.apply, h23]
    · rw [fr2.1 27 (by decide)]; simp [hs1, applyAll, Op.apply, h23]
    · rw [fr2.2.2.1, p1.2.1]
    · rw [fr2.2.2.2.1, p1.2.2.1]
    · rw [fr2.2.2.2.2, p1.2.2.2]
  obtain ⟨s3, c3, r3, ⟨lo, hi, h24, h25, hlh, hhm, hlo, hhi, h27, -, hk3, hda, hdt, hstk, hbd⟩,
      hf, hc3⟩ :=
    run_loop (x := x) (W := W) (S := S) 27 probeP (SJ W keys ℓ m (3 * L + 1 + b * m) st0)
      (fun s => Nat.log 2 (2 * (s.w 25 - s.w 24))) ((W + q + 8) * (15 * opCost W S))
      (fun s hJ hf => by
        obtain ⟨s', c, r, hJ', hμ, hc⟩ := probe_ok (S := S) p keys hk ℓ m hm hs st0 g h22 h23 s hJ hf
        exact ⟨s', c, r, hJ', hμ, hc⟩)
      s2 hJ0
  have hlohi : lo = hi := by
    by_contra hh; rw [h27, if_pos (by omega)] at hf; simp at hf
  subst hlohi
  refine ⟨s3, _, Run.seq r1 (Run.seq r2 r3), lo, h24, hhm, hlo, hhi, hk3, hda, hdt, hstk, hbd, ?_⟩
  have e25 : s2.w 25 - s2.w 24 = m := by
    rw [fr2.1 24 (by decide), fr2.1 25 (by decide)]; simp [hs1, applyAll, Op.apply, h23]
  rw [e25] at hc3
  have hlog : Nat.log 2 (2 * m) + 1 ≤ Nat.log 2 n + 2 := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · simp [h0]
    · rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
      have := Nat.log_mono_right (b := 2) (show m ≤ n by omega)
      omega
  have hctl := ctl_le (W := W) (S := S)
  have hc3' : c3 ≤ (Nat.log 2 n + 2) * ((W + q + 8) * (15 * opCost W S) + opCost W S) :=
    hc3.trans (Nat.mul_le_mul hlog (by omega))
  have hc2' : c2 ≤ (W + 4) * (5 * opCost W S) := hc2.trans (Nat.mul_le_mul_right _ (by omega))
  simp only [List.length_cons, List.length_nil]
  generalize opCost W S = U at hc3' hc2' ⊢
  generalize Nat.log 2 n = lg at hc3' ⊢
  have e1 : (lg + 2) * ((W + q + 8) * (15 * U) + U) =
    15 * (lg * W * U) + 15 * (lg * q * U) + 121 * (lg * U) + 30 * (W * U) + 30 * (q * U) +
      242 * U := by ring
  have e2 : (W + 4) * (5 * U) = 5 * (W * U) + 20 * U := by ring
  have e3 : (lg + 4) * ((W + q + 9) * (15 * U)) =
    15 * (lg * W * U) + 15 * (lg * q * U) + 135 * (lg * U) + 60 * (W * U) + 60 * (q * U) +
      540 * U := by ring
  rw [e1] at hc3'; rw [e2] at hc2'; rw [e3]
  omega
end CS494S.RL
namespace CS494S.RL
open CS494S CatalyticSorting494.Sorting
variable {S : ℕ}
theorem getD_eq_getElem' (l : List ℕ) (i : ℕ) (h : i < l.length) : l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
theorem srt_ins (keys ℓ : List ℕ) (m lo : ℕ) (hs : Srt keys ℓ m) (hlo : lo ≤ m)
    (h1 : ∀ j < lo, keys.getD (ℓ.getD j 0) 0 ≤ keys.getD m 0)
    (h2 : ∀ j, lo ≤ j → j < m → keys.getD m 0 < keys.getD (ℓ.getD j 0) 0) :
    Srt keys (insAt ℓ lo m) (m + 1) := by
  obtain ⟨hl, hp, hpw⟩ := hs
  refine ⟨?_, ?_, ?_⟩
  · simp [insAt, hl]; omega
  · rw [List.range_succ]
    have e : m :: (ℓ.take lo ++ ℓ.drop lo) = m :: ℓ := by rw [List.take_append_drop]
    unfold insAt
    exact List.perm_middle.trans (e ▸ (hp.cons m).trans (List.perm_append_singleton _ _).symm)
  · have hpw' := hpw
    rw [← List.take_append_drop lo ℓ] at hpw'
    rw [List.pairwise_append] at hpw'
    obtain ⟨ht, hd, hx⟩ := hpw'
    have mt : ∀ a ∈ ℓ.take lo, keys.getD a 0 ≤ keys.getD m 0 := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      rw [List.getElem_take]
      have hi' : i < lo := by simp at hi; omega
      have := h1 i hi'
      rwa [getD_eq_getElem' ℓ i (by simp at hi; omega)] at this
    have md : ∀ a ∈ ℓ.drop lo, keys.getD m 0 ≤ keys.getD a 0 := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      rw [List.getElem_drop]
      have hi' : lo + i < m := by simp at hi; omega
      have := h2 (lo + i) (by omega) hi'
      rw [getD_eq_getElem' ℓ (lo + i) (by omega)] at this
      exact le_of_lt this
    unfold insAt
    rw [List.pairwise_append]
    refine ⟨ht, List.pairwise_cons.mpr ⟨md, hd⟩, ?_⟩
    intro a ha c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact mt a ha
    · exact hx a ha c hc'
end CS494S.RL
end

section
set_option autoImplicit false
namespace CS494S.RL
open CS494S CatalyticSorting494.Sorting
variable {x : List Bool} {S : ℕ}
theorem fits_insAt {f : ℕ} {ℓ : List ℕ} (h : Fits f ℓ) (lo m : ℕ) (hm : m < 2 ^ f) :
    Fits f (insAt ℓ lo m) := by
  intro a ha
  unfold insAt at ha
  rcases List.mem_append.mp ha with h1 | h1
  · exact h a (List.mem_of_mem_take h1)
  · rcases List.mem_cons.mp h1 with rfl | h2
    · exact hm
    · exact h a (List.mem_of_mem_drop h2)
theorem ins_ok {n b L W f q rr : ℕ} (p : Par n b L W f q rr) (st : St)
    (g : GC n b L W f q rr st) (ℓ : List ℕ) (m lo : ℕ) (hfits : Fits f ℓ) (hl : ℓ.length = m)
    (hm : m < n) (hlo : lo ≤ m) (h22 : st.w 22 = enc f ℓ) (h23 : st.w 23 = m)
    (h24 : st.w 24 = lo) :
    ∃ st' c, Run x W S insP st st' c ∧ st'.w 22 = enc f (insAt ℓ lo m) ∧
      Keep (fun i => i = 22 ∨ 41 ≤ i.val) st st' ∧ st'.da = st.da ∧ st'.dirty = st.dirty ∧
      st'.stk = st.stk ∧ BdA W st' ∧ c ≤ (W + 4) * (30 * opCost W S) := by
  have h1W := p.h1W
  have hW1 : 1 ≤ W := by have := p.W1; omega
  have hfn := p.fn
  have hWlt := p.WltW
  have hf1 : 1 ≤ f := by rw [p.hf]; omega
  have hflo : f * lo + f ≤ W := by
    have : f * (lo + 1) ≤ f * (n + 1) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at this; omega
  have hpw : 2 ^ (f * lo) < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) (by omega)
  set P := enc f ℓ with hP
  have hins := enc_insAt f ℓ hfits lo m (by omega)
  have hlt : enc f (insAt ℓ lo m) < 2 ^ W := by
    have := enc_lt f (insAt ℓ lo m) (fits_insAt hfits lo m (by have := p.nf; omega))
    have hlen : (insAt ℓ lo m).length = m + 1 := by simp [insAt, hl]; omega
    rw [hlen] at this
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num)
      (le_trans (Nat.mul_le_mul_left _ (by omega)) hfn))
  rw [← hP] at hins
  obtain ⟨s1, c1, r1, s1w41, fr1, bd1, hc1⟩ := mulK_spec (x := x) (W := W) (S := S) 41 17 24
    (by decide) (by decide) (by decide) st g.bd.1
  rw [g.w17, h24, Nat.mod_eq_of_lt (by omega)] at s1w41
  rw [h24] at hc1
  have r2 := run_ops2 (x := x) (W := W) (S := S) [.zero 42, .inc 42] (by simp [NoStk]) (by simp) s1
  set s2 := applyAll x W [.zero 42, .inc 42] s1 with hs2
  have fr2 := applyAll_fr (x := x) (W := W) (fun i : Wd => i = 42) [.zero 42, .inc 42]
    (by simp [WritesIn, dst]) (by simp [Pure]) s1
  have bd2 : Bd W s2 := applyAll_bd h1W _ (by simp [Safe]) s1 bd1
  have s2w42 : s2.w 42 = 1 := by simp [hs2, applyAll, Op.apply, Nat.mod_eq_of_lt h1W]
  obtain ⟨s3, c3, r3, s3w42, fr3, bd3, hc3⟩ := shlK_spec (x := x) (W := W) (S := S) 42 42 41
    (by decide) (by decide) s2 bd2
  have s2w41 : s2.w 41 = f * lo := by rw [fr2.1 41 (by decide), s1w41]
  rw [s2w42, s2w41, one_mul, Nat.mod_eq_of_lt hpw] at s3w42
  rw [s2w41] at hc3
  have r4 := run_ops2 (x := x) (W := W) (S := S) [.dec 42, .band 42 22 42] (by simp [NoStk])
    (by simp) s3
  set s4 := applyAll x W [.dec 42, .band 42 22 42] s3 with hs4
  have fr4 := applyAll_fr (x := x) (W := W) (fun i : Wd => i = 42) [.dec 42, .band 42 22 42]
    (by simp [WritesIn, dst]) (by simp [Pure]) s3
  have bd4 : Bd W s4 := applyAll_bd h1W _ (by simp [Safe]) s3 bd3
  have s3w22 : s3.w 22 = P := by
    rw [fr3.1 22 (by decide), fr2.1 22 (by decide), fr1.1 22 (by decide), h22]
  have s4w42 : s4.w 42 = P % 2 ^ (f * lo) := by
    simp [hs4, applyAll, Op.apply, s3w42, s3w22, dec_mod' Nat.one_le_two_pow hpw]
  obtain ⟨s5, c5, r5, s5w43, fr5, bd5, hc5⟩ := shrK_spec (x := x) (W := W) (S := S) 43 22 41
    (by decide) (by decide) s4 bd4
  have s4w41 : s4.w 41 = f * lo := by
    rw [fr4.1 41 (by decide), fr3.1 41 (by decide), s2w41]
  have s4w22 : s4.w 22 = P := by rw [fr4.1 22 (by decide), s3w22]
  rw [s4w22, s4w41] at s5w43
  rw [s4w41] at hc5
  have r6 := run_ops2 (x := x) (W := W) (S := S) [.add 44 41 17] (by simp [NoStk]) (by simp) s5
  set s6 := applyAll x W [.add 44 41 17] s5 with hs6
  have fr6 := applyAll_fr (x := x) (W := W) (fun i : Wd => i = 44) [.add 44 41 17]
    (by simp [WritesIn, dst]) (by simp [Pure]) s5
  have bd6 : Bd W s6 := applyAll_bd h1W _ (by simp [Safe]) s5 bd5
  have s5w41 : s5.w 41 = f * lo := by rw [fr5.1 41 (by decide), s4w41]
  have s5w17 : s5.w 17 = f := by
    rw [fr5.1 17 (by decide), fr4.1 17 (by decide), fr3.1 17 (by decide), fr2.1 17 (by decide),
      fr1.1 17 (by decide), g.w17]
  have s6w44 : s6.w 44 = f * lo + f := by
    simp [hs6, applyAll, Op.apply, s5w41, s5w17]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨s7, c7, r7, s7w43, fr7, bd7, hc7⟩ := shlK_spec (x := x) (W := W) (S := S) 43 43 44
    (by decide) (by decide) s6 bd6
  have s6w43 : s6.w 43 = P / 2 ^ (f * lo) := by rw [fr6.1 43 (by decide), s5w43]
  rw [s6w43, s6w44] at s7w43
  rw [s6w44] at hc7
  have hhi : P / 2 ^ (f * lo) * 2 ^ (f * lo + f) < 2 ^ W := by omega
  rw [Nat.mod_eq_of_lt hhi] at s7w43
  obtain ⟨s8, c8, r8, s8w45, fr8, bd8, hc8⟩ := shlK_spec (x := x) (W := W) (S := S) 45 23 41
    (by decide) (by decide) s7 bd7
  have s7w23 : s7.w 23 = m := by
    rw [fr7.1 23 (by decide), fr6.1 23 (by decide), fr5.1 23 (by decide), fr4.1 23 (by decide),
      fr3.1 23 (by decide), fr2.1 23 (by decide), fr1.1 23 (by decide), h23]
  have s7w41 : s7.w 41 = f * lo := by rw [fr7.1 41 (by decide), fr6.1 41 (by decide), s5w41]
  rw [s7w23, s7w41] at s8w45
  rw [s7w41] at hc8
  have hmid : m * 2 ^ (f * lo) < 2 ^ W := by omega
  rw [Nat.mod_eq_of_lt hmid] at s8w45
  have r9 := run_ops2 (x := x) (W := W) (S := S) [.add 22 42 45, .add 22 22 43] (by simp [NoStk])
    (by simp) s8
  have bd9 : Bd W (applyAll x W [.add 22 42 45, .add 22 22 43] s8) :=
    applyAll_bd h1W _ (by simp [Safe]) s8 bd8
  have s8w42 : s8.w 42 = P % 2 ^ (f * lo) := by
    rw [fr8.1 42 (by decide), fr7.1 42 (by decide), fr6.1 42 (by decide), fr5.1 42 (by decide),
      s4w42]
  have s8w43 : s8.w 43 = P / 2 ^ (f * lo) * 2 ^ (f * lo + f) := by
    rw [fr8.1 43 (by decide), s7w43]
  have frall : Fr (fun i => i = 22 ∨ 41 ≤ i.val) st (applyAll x W [.add 22 42 45, .add 22 22 43] s8) := by
    refine ((((((((fr1.mono ?_).trans (fr2.mono ?_)).trans (fr3.mono ?_)).trans (fr4.mono ?_)).trans
      (fr5.mono ?_)).trans (fr6.mono ?_)).trans (fr7.mono ?_)).trans (fr8.mono ?_)).trans
      ((applyAll_fr (x := x) (W := W) (fun i : Wd => i = 22) _ (by simp [WritesIn, dst])
        (by simp [Pure]) s8).mono ?_)
    all_goals first
      | (rintro i (rfl|rfl|rfl|rfl) <;> decide)
      | (rintro i (rfl|rfl|rfl) <;> decide)
      | (rintro i rfl; decide)
  refine ⟨_, _, Run.seq r1 (Run.seq r2 (Run.seq r3 (Run.seq r4 (Run.seq r5 (Run.seq r6
    (Run.seq r7 (Run.seq r8 r9))))))), ?_, frall.1, frall.2.2.1, frall.2.2.2.1, frall.2.2.2.2,
    ⟨bd9, frall.2.1 ▸ g.bd.2.1, frall.2.2.1 ▸ g.bd.2.2⟩, ?_⟩
  · have q1 : (P % 2 ^ (f * lo) + m * 2 ^ (f * lo)) % 2 ^ W = P % 2 ^ (f * lo) + m * 2 ^ (f * lo) :=
      Nat.mod_eq_of_lt (by omega)
    have q2 : (P % 2 ^ (f * lo) + m * 2 ^ (f * lo) + P / 2 ^ (f * lo) * 2 ^ (f * lo + f)) % 2 ^ W =
        P % 2 ^ (f * lo) + m * 2 ^ (f * lo) + P / 2 ^ (f * lo) * 2 ^ (f * lo + f) :=
      Nat.mod_eq_of_lt (by omega)
    simp [applyAll, Op.apply, s8w42, s8w43, s8w45, q1, q2, hins]
  · have hl1 : lo + 3 ≤ W + 4 := by
      have : lo ≤ f * lo := Nat.le_mul_of_pos_left _ (by rw [p.hf]; omega)
      omega
    have hc1' : c1 ≤ (W + 4) * (5 * opCost W S) := hc1.trans (Nat.mul_le_mul_right _ hl1)
    have hc3' : c3 ≤ (W + 4) * (5 * opCost W S) := hc3.trans (Nat.mul_le_mul_right _ (by omega))
    have hc5' : c5 ≤ (W + 4) * (5 * opCost W S) := hc5.trans (Nat.mul_le_mul_right _ (by omega))
    have hc7' : c7 ≤ (W + 4) * (5 * opCost W S) := hc7.trans (Nat.mul_le_mul_right _ (by omega))
    have hc8' : c8 ≤ (W + 4) * (5 * opCost W S) := hc8.trans (Nat.mul_le_mul_right _ (by omega))
    simp only [List.length_cons, List.length_nil]
    generalize opCost W S = U at hc1' hc3' hc5' hc7' hc8' ⊢
    have e1 : (W + 4) * (5 * U) = 5 * (W * U) + 20 * U := by ring
    have e2 : (W + 4) * (30 * U) = 30 * (W * U) + 120 * U := by ring
    rw [e1] at hc1' hc3' hc5' hc7' hc8'; rw [e2]
    omega
end CS494S.RL
namespace CS494S.RL
open CS494S CatalyticSorting494.Sorting
variable {S : ℕ}
def SI (n W f : ℕ) (keys : List ℕ) (st0 s : St) : Prop :=
  ∃ m ℓ, s.w 22 = enc f ℓ ∧ s.w 23 = m ∧ m ≤ n ∧ Srt keys ℓ m ∧
    s.w 46 = (if m < n then 1 else 0) ∧ Keep (fun i => 22 ≤ i.val) st0 s ∧ s.da = st0.da ∧
    s.dirty = st0.dirty ∧ s.stk = st0.stk ∧ BdA W s
theorem sort_ok {n b L W f q rr : ℕ} (p : Par n b L W f q rr) (keys : List ℕ)
    (hk : IsKeyList n b keys) (st0 : St) (g : GC n b L W f q rr st0) :
    ∃ st' c, Run (encodeKeys n b keys) W S sortP st0 st' c ∧
      ∃ ℓ, st'.w 22 = enc f ℓ ∧ Srt keys ℓ n ∧ Keep (fun i => 22 ≤ i.val) st0 st' ∧
        st'.da = st0.da ∧ st'.dirty = st0.dirty ∧ st'.stk = st0.stk ∧ BdA W st' ∧
        c ≤ (n + 2) * ((Nat.log 2 n + 6) * ((W + q + 9) * (15 * opCost W S))) := by
  set x := encodeKeys n b keys with hx
  have h1W := p.h1W
  have hW1 : 1 ≤ W := by have := p.W1; omega
  have hnW : n + 1 ≤ W := by
    have := p.fn; have : 1 ≤ f := by rw [p.hf]; omega
    nlinarith
  have hWlt := p.WltW
  have hnf := p.nf
  have r1 := run_ops2 (x := x) (W := W) (S := S) [.zero 22, .zero 23, .lt 46 23 1]
    (by simp [NoStk]) (by simp) st0
  set s1 := applyAll x W [.zero 22, .zero 23, .lt 46 23 1] st0 with hs1
  have b1 : BdA W s1 := applyAll_bdA hW1 _ (by simp [NoStk]) st0 g.bd
  have k1 : Keep (fun i => 22 ≤ i.val) st0 s1 := applyAll_keep _ _ (by simp [WritesIn, dst]) st0
  have p1 := applyAll_pure (x := x) (W := W) [.zero 22, .zero 23, .lt 46 23 1] (by simp [Pure]) st0
  have hI0 : SI n W f keys st0 s1 := by
    refine ⟨0, [], ?_, ?_, by omega, ⟨rfl, by simp, by simp⟩, ?_, k1, p1.2.1, p1.2.2.1,
      p1.2.2.2, b1⟩
    · simp [hs1, applyAll, Op.apply, enc]
    · simp [hs1, applyAll, Op.apply]
    · simp [hs1, applyAll, Op.apply, g.w1]
  set cb := (Nat.log 2 n + 4) * ((W + q + 9) * (15 * opCost W S)) + (W + 4) * (30 * opCost W S) +
    2 * opCost W S with hcb
  obtain ⟨st', c, r, ⟨m, ℓ, h22, h23, hmn, hs, h46, hk', hda, hdt, hstk, hbd⟩, hf, hc⟩ :=
    run_loop (x := x) (W := W) (S := S) 46 (sq [searchP, insP, ops [.inc 23, .lt 46 23 1]])
      (SI n W f keys st0) (fun s => n - s.w 23) cb
      (by
        rintro s ⟨m, ℓ, h22, h23, hmn, hs, h46, hk0, hda, hdt, hstk, hbd⟩ hf
        have hm : m < n := by
          by_contra hh; rw [h46, if_neg hh] at hf; simp at hf
        have gs : GC n b L W f q rr s := g.of_keep hk0 (fun i h => h) hbd
        obtain ⟨s1, c1, r1, lo, h24, hlo, hl1, hl2, k1, da1, dt1, stk1, b1, hc1⟩ :=
          search_ok (S := S) p keys hk ℓ m hm hs s gs h22 h23
        have g1 : GC n b L W f q rr s1 := gs.of_keep k1 (fun i h => by omega) b1
        have s1w22 : s1.w 22 = enc f ℓ := by rw [k1 22 (by decide), h22]
        have s1w23 : s1.w 23 = m := by rw [k1 23 (by decide), h23]
        obtain ⟨s2, c2, r2, s2w22, k2, da2, dt2, stk2, b2, hc2⟩ :=
          ins_ok (x := x) (S := S) p s1 g1 ℓ m lo (hs.fits (by omega)) hs.1 hm hlo s1w22 s1w23 h24
        have s2w23 : s2.w 23 = m := by rw [k2 23 (by decide), s1w23]
        have r3 := run_ops2 (x := x) (W := W) (S := S) [.inc 23, .lt 46 23 1] (by simp [NoStk])
          (by simp) s2
        have hm1 : m + 1 < 2 ^ W := by omega
        refine ⟨_, _, Run.seq r1 (Run.seq r2 r3), ⟨m + 1, insAt ℓ lo m, ?_, ?_, by omega,
          srt_ins keys ℓ m lo hs hlo hl1 hl2, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · simp [applyAll, Op.apply, s2w22]
        · simp [applyAll, Op.apply, s2w23, Nat.mod_eq_of_lt hm1]
        · have s2w1 : s2.w 1 = n := by rw [k2 1 (by decide), k1 1 (by decide), gs.w1]
          simp [applyAll, Op.apply, s2w23, Nat.mod_eq_of_lt hm1, s2w1]
        · refine hk0.trans (k1.mono (fun i h => by omega) |>.trans
            ((k2.mono (fun i h => by rcases h with rfl | h <;> [decide; omega])).trans
            (applyAll_keep (fun i : Wd => 22 ≤ i.val) _ (by simp [WritesIn, dst]) s2)))
        · simp [applyAll, Op.apply, da2, da1, hda]
        · simp [applyAll, Op.apply, dt2, dt1, hdt]
        · simp [applyAll, Op.apply, stk2, stk1, hstk]
        · exact applyAll_bdA hW1 _ (by simp [NoStk]) s2 b2
        · simp [applyAll, Op.apply, s2w23, Nat.mod_eq_of_lt hm1, h23]; omega
        · simp only [List.length_cons, List.length_nil]; rw [hcb]; omega)
      s1 hI0
  have hmn' : m = n := by
    by_contra hh; rw [h46, if_pos (by omega)] at hf; simp at hf
  subst hmn'
  refine ⟨st', _, Run.seq r1 r, ℓ, h22, hs, hk', hda, hdt, hstk, hbd, ?_⟩
  have hs1w23 : s1.w 23 = 0 := by simp [hs1, applyAll, Op.apply]
  rw [hs1w23] at hc
  have hctl := ctl_le (W := W) (S := S)
  have hcb' : cb + ctlCost ≤ (Nat.log 2 m + 6) * ((W + q + 9) * (15 * opCost W S)) -
      3 * opCost W S := by
    rw [hcb]
    generalize opCost W S = U at hctl ⊢
    generalize Nat.log 2 m = lg
    have e1 : (lg + 4) * ((W + q + 9) * (15 * U)) =
      15 * (lg * W * U) + 15 * (lg * q * U) + 135 * (lg * U) + 60 * (W * U) + 60 * (q * U) +
        540 * U := by ring
    have e2 : (W + 4) * (30 * U) = 30 * (W * U) + 120 * U := by ring
    have e3 : (lg + 6) * ((W + q + 9) * (15 * U)) =
      15 * (lg * W * U) + 15 * (lg * q * U) + 135 * (lg * U) + 90 * (W * U) + 90 * (q * U) +
        810 * U := by ring
    rw [e1, e2, e3]
    omega
  simp only [List.length_cons, List.length_nil]
  have := Nat.mul_le_mul_left (m - 0 + 1) hcb'
  generalize (Nat.log 2 m + 6) * ((W + q + 9) * (15 * opCost W S)) = Z at this hcb' ⊢
  have e : (m + 2) * Z = (m - 0 + 1) * Z + Z := by rw [Nat.sub_zero]; ring
  rw [e]
  have hZ : 3 * opCost W S ≤ Z := by omega
  have : (m - 0 + 1) * (Z - 3 * opCost W S) ≤ (m - 0 + 1) * Z := Nat.mul_le_mul_left _ (by omega)
  omega
end CS494S.RL
end

section
set_option autoImplicit false
namespace CS494S.RL
open CS494S CatalyticSorting494.Sorting
variable {S : ℕ}
def DI (z : List Bool) (F : ℕ → Bool) (D : List Bool) : Prop :=
  D.length = z.length ∧ ∀ p < z.length, D.getD p false = xor (z.getD p false) (F p)
theorem DI.congr {z D : List Bool} {F G : ℕ → Bool} (h : DI z F D)
    (hFG : ∀ p < z.length, F p = G p) : DI z G D :=
  ⟨h.1, fun p hp => by rw [h.2 p hp, hFG p hp]⟩
theorem DI.step {z D : List Bool} {F : ℕ → Bool} (h : DI z F D) (a K X : ℕ) :
    DI z (fun p => xor (F p) (decide (a ≤ p ∧ p < a + K) && X.testBit (p - a)))
      (wrBits D a K (rdBits D a K ^^^ X)) := by
  refine ⟨by rw [wrBits_length, h.1], fun p hp => ?_⟩
  rw [wrBits_xor_getD, h.2 p hp, h.1]
  simp [hp, Bool.xor_assoc]
theorem key_bit {n b L W f q rr : ℕ} (p : Par n b L W f q rr) (keys : List ℕ)
    (hk : IsKeyList n b keys) (e j : ℕ) (he : e < n) (hj : j < b) :
    (encodeKeys n b keys).getD (3 * L + 1 + b * e + j) false = (keys.getD e 0).testBit j := by
  rw [p.hL, mul_comm b e]
  exact encodeKeys_key n b keys e j (by rw [hk.1]; exact he) hj
def Fc (out : List Bool) (rb : ℕ) (v : ℕ) (k : ℕ) (p : ℕ) : Bool :=
  (decide (p < rb) && out.getD p false) || (decide (rb ≤ p ∧ p < rb + k) && v.testBit (p - rb))
theorem Fc_step (out : List Bool) (rb v k K p : ℕ) :
    xor (Fc out rb v k p) (decide (rb + k ≤ p ∧ p < rb + k + K) && v.testBit (p - rb)) =
      Fc out rb v (k + K) p := by
  unfold Fc
  by_cases h1 : p < rb
  · simp [h1, show ¬ rb + k ≤ p by omega, show ¬ rb ≤ p by omega]
  · by_cases h2 : p < rb + k
    · simp [h1, h2, show ¬ rb + k ≤ p by omega, show rb ≤ p by omega,
        show p < rb + (k + K) by omega]
    · by_cases h3 : p < rb + k + K
      · simp [h1, h2, h3, show rb ≤ p by omega, show rb + k ≤ p by omega,
          show p < rb + (k + K) by omega]
      · simp [h1, h2, h3, show ¬ p < rb + (k + K) by omega]
end CS494S.RL
namespace CS494S.RL
open CS494S CatalyticSorting494.Sorting
variable {S : ℕ}
theorem chunks_ok {W : ℕ} (x z out : List Bool) (q b v A rb : ℕ) (hW1 : 1 ≤ W)
    (hqb : q * W ≤ b) (hkey : ∀ j < b, x.getD (A + j) false = v.testBit j)
    (s : St) (h16 : s.w 16 = W) (h19 : s.w 19 = q) (h32 : s.w 32 = A) (h33 : s.w 33 = rb)
    (hA : A + (q + 1) * W < 2 ^ W) (hR : rb + (q + 1) * W < 2 ^ W) (hbd : BdA W s)
    (hD : DI z (Fc out rb v 0) s.dirty) :
    ∃ s' c, Run x W S (forK 38 39 19 (ops outBody)) s s' c ∧ s'.w 32 = A + q * W ∧
      s'.w 33 = rb + q * W ∧ DI z (Fc out rb v (q * W)) s'.dirty ∧
      Keep (fun i => 32 ≤ i.val) s s' ∧ s'.stk = s.stk ∧ BdA W s' ∧
      c ≤ (q + 2) * (11 * opCost W S) := by
  have h1W : 1 < 2 ^ W := Nat.one_lt_two_pow (by omega)
  obtain ⟨s', c, r, ⟨a1, a2, a3, a4, a5, a6⟩, hc⟩ := forK_run (x := x) (W := W) (S := S) 38 39 19
    (by decide) (by decide) (ops outBody)
    (fun t s' => s'.w 32 = A + t * W ∧ s'.w 33 = rb + t * W ∧ DI z (Fc out rb v (t * W)) s'.dirty ∧
      Keep (fun i => 32 ≤ i.val) s s' ∧ s'.stk = s.stk ∧ BdA W s') (8 * opCost W S)
    (by
      rintro t s' v' hv ⟨a1, a2, a3, a4, a5, a6⟩
      refine ⟨a1, a2, a3, ?_, a5, ⟨a6.1.set _ hv, a6.2⟩⟩
      intro i hi; rw [set_w, if_neg (by rintro rfl; exact hi (by decide))]; exact a4 i hi)
    (by
      rintro t s' v' hv ⟨a1, a2, a3, a4, a5, a6⟩
      refine ⟨a1, a2, a3, ?_, a5, ⟨a6.1.set _ hv, a6.2⟩⟩
      intro i hi; rw [set_w, if_neg (by rintro rfl; exact hi (by decide))]; exact a4 i hi)
    s (hbd.1 19)
    (by
      rintro t ht s' ⟨a1, a2, a3, a4, a5, a6⟩ hc0
      rw [h19] at ht
      have s16 : s'.w 16 = W := by rw [a4 16 (by decide), h16]
      have tq : t * W + W ≤ q * W := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ht
      have hA' : A + (q * W + W) < 2 ^ W := by rw [← Nat.succ_mul]; exact hA
      have hR' : rb + (q * W + W) < 2 ^ W := by rw [← Nat.succ_mul]; exact hR
      have r := run_ops2 (x := x) (W := W) (S := S) outBody (by simp [outBody, NoStk])
        (by simp [outBody]) s'
      refine ⟨_, _, r, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · simp [outBody, applyAll, Op.apply, a1, s16]
        rw [Nat.mod_eq_of_lt (by omega)]; ring
      · simp [outBody, applyAll, Op.apply, a2, s16]
        rw [Nat.mod_eq_of_lt (by omega)]; ring
      · have e : (applyAll x W outBody s').dirty = wrBits s'.dirty (rb + t * W) W
            (rdBits s'.dirty (rb + t * W) W ^^^ rdBits x (A + t * W) W) := by
          simp [outBody, applyAll, Op.apply, a1, a2]
        rw [e]
        refine (a3.step _ _ _).congr (fun p hp => ?_)
        rw [show (t + 1) * W = t * W + W by ring, ← Fc_step out rb v (t * W) W p]
        congr 1
        by_cases hw : rb + t * W ≤ p ∧ p < rb + t * W + W
        · simp only [hw, decide_true, Bool.true_and]
          rw [rdBits_testBit, show A + t * W + (p - (rb + t * W)) = A + (p - rb) by omega,
            hkey (p - rb) (by omega)]
          simp [show p - (rb + t * W) < W by omega]
        · simp [hw]
      · exact a4.trans (applyAll_keep (fun i : Wd => 32 ≤ i.val) outBody
          (by simp [outBody, WritesIn, dst]) s')
      · simp [outBody, applyAll, Op.apply, a5]
      · exact applyAll_bdA hW1 _ (by simp [outBody, NoStk]) s' a6
      · simp [outBody, applyAll, Op.apply, hc0]
      · simp [outBody])
    ⟨by rw [h32]; simp, by rw [h33]; simp, by simpa using hD, Keep.refl _ _, rfl, hbd⟩
  rw [h19] at a1 a2 a3 hc
  refine ⟨s', c, r, a1, a2, a3, a4, a5, a6, ?_⟩
  calc c ≤ (q + 2) * (8 * opCost W S + 3 * opCost W S) := hc
    _ = (q + 2) * (11 * opCost W S) := by ring
end CS494S.RL
namespace CS494S.RL
open CS494S CatalyticSorting494.Sorting
variable {S : ℕ}
theorem out_bit (b : ℕ) (keys ℓ : List ℕ) (hs : Srt keys ℓ keys.length) (r j : ℕ)
    (hr : r < keys.length) (hj : j < b) :
    (sortedOutput b keys).getD (r * b + j) false = (keys.getD (ℓ.getD r 0) 0).testBit j := by
  unfold sortedOutput
  rw [← sorted_map_eq keys ℓ hs.2.1 hs.2.2,
    flatMap_natBits_getD b _ r j (by simp [hs.1, hr]) hj]
  congr 1
  rw [getD_eq_getElem' _ r (by simp [hs.1, hr]), getD_eq_getElem' ℓ r (by rw [hs.1]; exact hr)]
  simp
theorem sortedOutput_length (b : ℕ) (keys : List ℕ) :
    (sortedOutput b keys).length = keys.length * b := by
  unfold sortedOutput
  rw [List.length_flatMap]
  simp [natBits_length, List.length_insertionSort]
theorem rank_ok {n b L W f q rr : ℕ} (p : Par n b L W f q rr) (keys : List ℕ)
    (hk : IsKeyList n b keys) (ℓ : List ℕ) (hs : Srt keys ℓ n) (z : List Bool)
    (hz : n * b ≤ z.length) (s : St) (g : GC n b L W f q rr s) (h22 : s.w 22 = enc f ℓ)
    (r : ℕ) (hr : r < n) (h23 : s.w 23 = r) (h24 : s.w 24 = r * b)
    (hD : DI z (fun p => decide (p < r * b) && (sortedOutput b keys).getD p false) s.dirty) :
    ∃ s' c, Run (encodeKeys n b keys) W S rankP s s' c ∧ s'.w 23 = r + 1 ∧
      s'.w 24 = (r + 1) * b ∧ s'.w 46 = (if r + 1 < n then 1 else 0) ∧
      DI z (fun p => decide (p < (r + 1) * b) && (sortedOutput b keys).getD p false) s'.dirty ∧
      Keep (fun i => 23 ≤ i.val) s s' ∧ s'.stk = s.stk ∧ BdA W s' ∧
      c ≤ (W + q + 8) * (20 * opCost W S) := by
  set x := encodeKeys n b keys with hx
  set out := sortedOutput b keys with hout
  have h1W := p.h1W
  have hW1 : 1 ≤ W := by have := p.W1; omega
  have hWlt := p.WltW
  have hbig := p.big
  have hqW := p.qW
  have hfn := p.fn
  have hnW : n + 1 ≤ W := by
    have : 1 ≤ f := by rw [p.hf]; omega
    nlinarith
  have hrrW := p.hrr
  have hqrr := p.hq
  have hfr : f * r < 2 ^ W := by
    have : f * r ≤ f * (n + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨s1, c1, r1, s1w29, fr1, bd1, hc1⟩ := getF_ok (x := x) (W := W) (S := S) 29 23
    (by decide) (by decide) s g.bd.1 h1W (by rw [g.w17, h23]; exact hfr)
  rw [h22, g.w17, g.w18, h23, enc_field f ℓ (hs.fits (by have := p.nf; omega)) r
    (by rw [hs.1]; exact hr)] at s1w29
  rw [h23, g.w17] at hc1
  set e := ℓ.getD r 0 with he
  have hen : e < n := hs.lt r hr
  have b1 : BdA W s1 := g.bd.of_fr fr1 bd1
  have k1 : Keep (fun i => 23 ≤ i.val) s s1 :=
    (fr1.mono (by rintro i (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide)).1
  have g1 : GC n b L W f q rr s1 := g.of_keep k1 (fun i h => by omega) b1
  have hbe : b * e + b ≤ n * b := by
    rw [mul_comm n b, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  have hrb : r * b + b ≤ n * b := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨s2, c2, r2, s2w32, fr2, bd2, hc2⟩ := addr_ok (x := x) (W := W) (S := S) 32 29
    (by decide) (by decide) s1 bd1 h1W (by rw [g1.w3, g1.w2, s1w29]; omega)
  rw [g1.w3, g1.w2, s1w29] at s2w32
  rw [s1w29] at hc2
  have b2 : BdA W s2 := b1.of_fr fr2 bd2
  have k2 : Keep (fun i => 23 ≤ i.val) s1 s2 :=
    (fr2.mono (by rintro i (rfl|rfl|rfl|rfl) <;> decide)).1
  have g2 : GC n b L W f q rr s2 := g1.of_keep k2 (fun i h => by omega) b2
  have r3 := run_ops2 (x := x) (W := W) (S := S) [.copy 33 24] (by simp [NoStk]) (by simp) s2
  set s3 := applyAll x W [.copy 33 24] s2 with hs3
  have b3 : BdA W s3 := applyAll_bdA hW1 _ (by simp [NoStk]) s2 b2
  have k3' : Keep (fun i => 32 ≤ i.val) s2 s3 := applyAll_keep _ _ (by simp [WritesIn, dst]) s2
  have k3 : Keep (fun i => 23 ≤ i.val) s2 s3 := k3'.mono (fun i h => by omega)
  have p3 := applyAll_pure (x := x) (W := W) [.copy 33 24] (by simp [Pure]) s2
  have g3 : GC n b L W f q rr s3 := g2.of_keep k3 (fun i h => by omega) b3
  have s2w24 : s2.w 24 = r * b := by
    rw [fr2.1 24 (by decide), fr1.1 24 (by decide), h24]
  have s3w33 : s3.w 33 = r * b := by simp [hs3, applyAll, Op.apply, s2w24]
  have s3w32 : s3.w 32 = 3 * L + 1 + b * e := by simp [hs3, applyAll, Op.apply, s2w32]
  have hkey : ∀ j < b, x.getD (3 * L + 1 + b * e + j) false = (keys.getD e 0).testBit j :=
    fun j hj => key_bit p keys hk e j hen hj
  have hD3 : DI z (Fc out (r * b) (keys.getD e 0) 0) s3.dirty := by
    rw [p3.2.2.1, fr2.2.2.2.1, fr1.2.2.2.1]
    exact hD.congr (fun p hp => by simp [Fc])
  obtain ⟨s4, c4, r4, s4w32, s4w33, hD4, k4, stk4, b4, hc4⟩ := chunks_ok (S := S) x z out q b
    (keys.getD e 0) (3 * L + 1 + b * e) (r * b) hW1 hqW hkey s3 g3.w16 g3.w19 s3w32 s3w33
    (by have : 3 * L + 1 + b * e + (q + 1) * W = 3 * L + 1 + b * e + q * W + W := by ring
        omega)
    (by have : r * b + (q + 1) * W = r * b + q * W + W := by ring
        omega) b3 hD3
  have k4' : Keep (fun i => 23 ≤ i.val) s3 s4 := k4.mono (fun i h => by omega)
  have g4 : GC n b L W f q rr s4 := g3.of_keep k4' (fun i h => by omega) b4
  have r5 := run_ops2 (x := x) (W := W) (S := S) outLast (by simp [outLast, NoStk])
    (by simp [outLast]) s4
  set s5 := applyAll x W outLast s4 with hs5
  have b5 : BdA W s5 := applyAll_bdA hW1 _ (by simp [outLast, NoStk]) s4 b4
  have k5' : Keep (fun i => 32 ≤ i.val) s4 s5 :=
    applyAll_keep _ _ (by simp [outLast, WritesIn, dst]) s4
  have k5 : Keep (fun i => 23 ≤ i.val) s4 s5 := k5'.mono (fun i h => by omega)
  have hD5 : DI z (fun p => decide (p < (r + 1) * b) && out.getD p false) s5.dirty := by
    have e5 : s5.dirty = wrBits s4.dirty (r * b + q * W) W (rdBits s4.dirty (r * b + q * W) W ^^^
        rdBits x (3 * L + 1 + b * e + q * W) W % 2 ^ rr) := by
      simp [hs5, outLast, applyAll, Op.apply, s4w32, s4w33, g4.w21]
    rw [e5]
    refine (hD4.step _ _ _).congr (fun pp hp => ?_)
    have hwin : (decide (r * b + q * W ≤ pp ∧ pp < r * b + q * W + W) &&
        (rdBits x (3 * L + 1 + b * e + q * W) W % 2 ^ rr).testBit (pp - (r * b + q * W))) =
        (decide (r * b + q * W ≤ pp ∧ pp < r * b + q * W + rr) &&
          (keys.getD e 0).testBit (pp - r * b)) := by
      by_cases hw : r * b + q * W ≤ pp ∧ pp < r * b + q * W + rr
      · rw [Nat.testBit_mod_two_pow, rdBits_testBit,
          show 3 * L + 1 + b * e + q * W + (pp - (r * b + q * W)) = 3 * L + 1 + b * e + (pp - r * b)
            by omega, hkey (pp - r * b) (by omega)]
        simp [hw, show pp < r * b + q * W + W by omega, show pp - (r * b + q * W) < rr by omega,
          show pp - (r * b + q * W) < W by omega]
      · rw [Nat.testBit_mod_two_pow]
        by_cases hw2 : r * b + q * W ≤ pp ∧ pp < r * b + q * W + W
        · simp [hw, hw2, show ¬ pp - (r * b + q * W) < rr by omega,
            show ¬ pp < r * b + q * W + rr by omega]
        · simp [hw, hw2]
    rw [hwin, Fc_step, hqrr]
    unfold Fc
    by_cases h1 : pp < r * b
    · simp [h1, show pp < (r + 1) * b by rw [Nat.succ_mul]; omega]
    · by_cases h2 : pp < r * b + b
      · have hob := out_bit b keys ℓ (by rw [hk.1]; exact hs) r (pp - r * b) (by rw [hk.1]; exact hr)
          (by omega)
        rw [show r * b + (pp - r * b) = pp by omega, ← he, ← hout, List.getD_eq_getElem?_getD,
          List.getD_eq_getElem?_getD] at hob
        simp [h1, h2, show pp < (r + 1) * b by rw [Nat.succ_mul]; omega, hob,
          show r * b ≤ pp by omega]
      · simp [h1, h2, show ¬ pp < (r + 1) * b by rw [Nat.succ_mul]; omega]
  have r6 := run_ops2 (x := x) (W := W) (S := S) [.add 24 24 2, .inc 23, .lt 46 23 1]
    (by simp [NoStk]) (by simp) s5
  have k6 : Keep (fun i => 23 ≤ i.val) s5 (applyAll x W [.add 24 24 2, .inc 23, .lt 46 23 1] s5) :=
    applyAll_keep _ _ (by simp [WritesIn, dst]) s5
  have p6 := applyAll_pure (x := x) (W := W) [.add 24 24 2, .inc 23, .lt 46 23 1] (by simp [Pure]) s5
  have kall : Keep (fun i => 23 ≤ i.val) s s5 := k1.trans (k2.trans (k3.trans (k4'.trans k5)))
  have s5w24 : s5.w 24 = r * b := by
    rw [k5' 24 (by decide), k4 24 (by decide), k3' 24 (by decide), s2w24]
  have s5w23 : s5.w 23 = r := by
    rw [k5' 23 (by decide), k4 23 (by decide), k3' 23 (by decide), fr2.1 23 (by decide),
      fr1.1 23 (by decide), h23]
  have s5w2 : s5.w 2 = b := by rw [kall 2 (by decide), g.w2]
  have s5w1 : s5.w 1 = n := by rw [kall 1 (by decide), g.w1]
  have hr1 : r + 1 < 2 ^ W := by omega
  have hrb1 : r * b + b < 2 ^ W := by omega
  refine ⟨_, _, Run.seq r1 (Run.seq r2 (Run.seq r3 (Run.seq r4 (Run.seq r5 r6)))), ?_, ?_, ?_,
    ?_, kall.trans k6, ?_, applyAll_bdA hW1 _ (by simp [NoStk]) s5 b5, ?_⟩
  · simp [applyAll, Op.apply, s5w23, Nat.mod_eq_of_lt hr1]
  · simp [applyAll, Op.apply, s5w24, s5w2, Nat.mod_eq_of_lt hrb1]; ring
  · simp [applyAll, Op.apply, s5w23, s5w1, Nat.mod_eq_of_lt hr1]
  · rw [p6.2.2.1]; exact hD5
  · have e5 : s5.stk = s4.stk := by simp [hs5, outLast, applyAll, Op.apply]
    rw [p6.2.2.2, e5, stk4, p3.2.2.2, fr2.2.2.2.2, fr1.2.2.2.2]
  · have hr' : r ≤ W := by omega
    have hfr' : f * r ≤ W := by
      have : f * r ≤ f * (n + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    have hc1' : c1 ≤ (W + W + 6) * (5 * opCost W S) := hc1.trans (Nat.mul_le_mul_right _ (by omega))
    have hc2' : c2 ≤ (W + 4) * (5 * opCost W S) := hc2.trans (Nat.mul_le_mul_right _ (by omega))
    simp only [outLast, List.length_cons, List.length_nil]
    generalize opCost W S = U at hc1' hc2' hc4 ⊢
    have e1 : (W + W + 6) * (5 * U) = 10 * (W * U) + 30 * U := by ring
    have e2 : (W + 4) * (5 * U) = 5 * (W * U) + 20 * U := by ring
    have e4 : (q + 2) * (11 * U) = 11 * (q * U) + 22 * U := by ring
    have e5 : (W + q + 8) * (20 * U) = 20 * (W * U) + 20 * (q * U) + 160 * U := by ring
    rw [e1] at hc1'; rw [e2] at hc2'; rw [e4] at hc4; rw [e5]
    omega
end CS494S.RL
end

section
set_option autoImplicit false
namespace CS494S.RL
open CS494S CatalyticSorting494.Sorting
variable {S : ℕ}
theorem out_ok {n b L W f q rr : ℕ} (p : Par n b L W f q rr) (keys : List ℕ)
    (hk : IsKeyList n b keys) (ℓ : List ℕ) (hs : Srt keys ℓ n) (z : List Bool)
    (hz : n * b ≤ z.length) (s0 : St) (g : GC n b L W f q rr s0) (h22 : s0.w 22 = enc f ℓ)
    (hd : s0.dirty = z) :
    ∃ s' c, Run (encodeKeys n b keys) W S outP s0 s' c ∧
      s'.dirty = xorPrefix (sortedOutput b keys) z ∧ s'.stk = s0.stk ∧
      c ≤ (n + 2) * ((W + q + 9) * (20 * opCost W S)) := by
  set x := encodeKeys n b keys with hx
  set out := sortedOutput b keys with hout
  have hW1 : 1 ≤ W := by have := p.W1; omega
  have hnW : n + 1 ≤ W := by
    have := p.fn; have : 1 ≤ f := by rw [p.hf]; omega
    nlinarith
  have hWlt := p.WltW
  have hn := p.hn
  let Inv : St → Prop := fun st => GC n b L W f q rr st ∧ st.w 22 = enc f ℓ ∧ st.w 23 ≤ n ∧
    st.w 24 = st.w 23 * b ∧ st.w 46 = (if st.w 23 < n then 1 else 0) ∧
    DI z (fun p => decide (p < st.w 23 * b) && out.getD p false) st.dirty ∧ st.stk = s0.stk
  have r0 := run_ops2 (x := x) (W := W) (S := S) [.zero 23, .zero 24, .lt 46 23 1]
    (by simp [NoStk]) (by simp) s0
  set s1 := applyAll x W [.zero 23, .zero 24, .lt 46 23 1] s0 with hs1
  have k1 : Keep (fun i => 23 ≤ i.val) s0 s1 := applyAll_keep _ _ (by simp [WritesIn, dst]) s0
  have p1 := applyAll_pure (x := x) (W := W) [.zero 23, .zero 24, .lt 46 23 1] (by simp [Pure]) s0
  have b1 : BdA W s1 := applyAll_bdA hW1 _ (by simp [NoStk]) s0 g.bd
  have s1w23 : s1.w 23 = 0 := by simp [hs1, applyAll, Op.apply]
  have s1w24 : s1.w 24 = 0 := by simp [hs1, applyAll, Op.apply]
  have s1w46 : s1.w 46 = 1 := by
    simp [hs1, applyAll, Op.apply, g.w1, show 0 < n from hn]
  have I1 : Inv s1 := by
    refine ⟨g.of_keep k1 (fun i h => by omega) b1, by rw [k1 22 (by decide), h22], by omega,
      by rw [s1w24, s1w23]; simp, by rw [s1w46, s1w23]; simp [hn], ?_, p1.2.2.2⟩
    rw [p1.2.2.1, hd]
    exact ⟨rfl, fun pp _ => by rw [s1w23]; simp⟩
  have body : ∀ st, Inv st → st.w 46 % 2 = 1 →
      ∃ st' c, Run x W S rankP st st' c ∧ Inv st' ∧ n - st'.w 23 < n - st.w 23 ∧
        c ≤ (W + q + 8) * (20 * opCost W S) := by
    rintro st ⟨gs, s22, s23, s24, s46, sD, sstk⟩ hodd
    have hr : st.w 23 < n := by
      by_contra hc; rw [s46, if_neg hc] at hodd; simp at hodd
    obtain ⟨s', c, rr', w23, w24, w46, D', k', stk', b', hc⟩ := rank_ok (S := S) p keys hk ℓ hs z hz
      st gs s22 (st.w 23) hr rfl s24 sD
    refine ⟨s', c, rr', ⟨gs.of_keep k' (fun i h => by omega) b', by rw [k' 22 (by decide), s22],
      by omega, by rw [w24, w23], by rw [w46, w23], by rw [w23]; exact D', stk'.trans sstk⟩,
      by omega, hc⟩
  obtain ⟨s2, c2, r2, ⟨_, _, s23, _, s46, sD, sstk⟩, hodd, hc2⟩ :=
    run_loop 46 rankP Inv (fun st => n - st.w 23) _ body s1 I1
  have hfin : s2.w 23 = n := by
    by_contra hc
    rw [s46, if_pos (by omega)] at hodd; simp at hodd
  rw [hfin] at sD
  have hol : out.length = n * b := by rw [hout, sortedOutput_length, hk.1]
  refine ⟨s2, _, Run.seq r0 r2, ?_, sstk.trans p1.2.2.2, ?_⟩
  · apply list_ext_getD _ _ (by rw [sD.1, xorPrefix_length _ _ (by omega)])
    intro pp
    by_cases hp : pp < z.length
    · rw [sD.2 pp hp, xorPrefix_getD _ _ (by omega)]
      by_cases h2 : pp < n * b
      · simp [h2]
      · rw [List.getD_eq_default _ _ (show out.length ≤ pp by omega)]; simp [h2]
    · rw [List.getD_eq_default _ _ (show s2.dirty.length ≤ pp by rw [sD.1]; omega),
        List.getD_eq_default _ _ (show (xorPrefix out z).length ≤ pp by
          rw [xorPrefix_length _ _ (by omega)]; omega)]
  · rw [s1w23] at hc2
    have hct := ctl_le (W := W) (S := S)
    simp only [List.length_cons, List.length_nil] at hc2 ⊢
    generalize opCost W S = U at hc2 hct ⊢
    generalize ctlCost = C at hc2 hct ⊢
    have e1 : (n - 0 + 1) * ((W + q + 8) * (20 * U) + C) ≤ (n + 1) * ((W + q + 9) * (20 * U)) := by
      apply Nat.mul_le_mul (by omega)
      have : (W + q + 9) * (20 * U) = (W + q + 8) * (20 * U) + 20 * U := by ring
      omega
    have e2 : (n + 2) * ((W + q + 9) * (20 * U)) =
        (n + 1) * ((W + q + 9) * (20 * U)) + (W + q + 9) * (20 * U) := by ring
    have e3 : 3 * U ≤ (W + q + 9) * (20 * U) := by
      have : (W + q + 9) * (20 * U) = (W + q) * (20 * U) + 180 * U := by ring
      omega
    omega
end CS494S.RL
namespace CS494S.RL
open CS494S CatalyticSorting494.Sorting
theorem progL_ok (n b : ℕ) (keys : List ℕ) (hk : IsKeyList n b keys) (hn : 0 < n) (hb : 0 < b)
    (S : ℕ) (z : List Bool) (hz : n * b ≤ z.length) (st : St) (L W : ℕ)
    (hL : L = Nat.log 2 (n + b) + 1) (hW : W = 16 * L) (h : SCtx n b L W z st)
    (hreg : regL n W) :
    ∃ st' c, Run (encodeKeys n b keys) W S progLP st st' c ∧
      st'.dirty = xorPrefix (sortedOutput b keys) z ∧
      c ≤ 1000 * (n + 1) * (Nat.log 2 (n + 1) + 3) * (b / W + W + 2) * opCost W S := by
  have hW0 : 0 < W := by omega
  have p : Par n b L W (Nat.log 2 n + 1) (b / W) (b % W) :=
    ⟨hn, hb, hL, hW, hreg, rfl, Nat.div_add_mod' b W, Nat.mod_lt _ hW0⟩
  obtain ⟨s1, c1, r1, g1, fr1, hc1⟩ := pre_ok n b L W _ _ _ S (encodeKeys n b keys) z st h p
  obtain ⟨s2, c2, r2, ℓ, h22, hs, _, _, hd2, _, _, hc2⟩ := sort_ok (S := S) p keys hk s1 g1
  obtain ⟨s3, c3, r3, hd3, _, hc3⟩ := out_ok (S := S) p keys hk ℓ hs z hz s2
    (g1.of_keep (by assumption) (fun i h => h) (by assumption)) h22
    (by rw [hd2, fr1.2.2.2.1, h.dirty])
  refine ⟨s3, c1 + (c2 + c3), Run.seq r1 (Run.seq r2 r3), hd3, ?_⟩
  have hl : Nat.log 2 n ≤ Nat.log 2 (n + 1) := Nat.log_mono_right (by omega)
  generalize Nat.log 2 (n + 1) = l at hl ⊢
  generalize b / W = q at hc1 hc2 hc3 ⊢
  generalize opCost W S = U at hc1 hc2 hc3 ⊢
  have hXY : 1 ≤ (n + 1) * (l + 3) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hs' : (n + 2) * ((Nat.log 2 n + 6) * ((W + q + 9) * (15 * U))) ≤
      300 * ((n + 1) * (l + 3) * (q + W + 2) * U) := by
    calc _ ≤ (2 * (n + 1)) * ((2 * (l + 3)) * ((5 * (q + W + 2)) * (15 * U))) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega)
            (Nat.mul_le_mul_right _ (by omega)))
      _ = _ := by ring
  have ho' : (n + 2) * ((W + q + 9) * (20 * U)) ≤ 200 * ((n + 1) * (l + 3) * (q + W + 2) * U) := by
    calc _ ≤ (2 * (n + 1)) * ((5 * (q + W + 2)) * (20 * U)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
      _ = 200 * ((n + 1) * (q + W + 2) * U) * 1 := by ring
      _ ≤ 200 * ((n + 1) * (q + W + 2) * U) * (l + 3) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hp' : (q + W + 10) * (20 * U) ≤ 120 * ((n + 1) * (l + 3) * (q + W + 2) * U) := by
    calc _ ≤ (6 * (q + W + 2)) * (20 * U) := Nat.mul_le_mul_right _ (by omega)
      _ = 120 * ((q + W + 2) * U) * 1 := by ring
      _ ≤ 120 * ((q + W + 2) * U) * ((n + 1) * (l + 3)) := Nat.mul_le_mul_left _ hXY
      _ = _ := by ring
  have e : 1000 * (n + 1) * (l + 3) * (q + W + 2) * U =
      1000 * ((n + 1) * (l + 3) * (q + W + 2) * U) := by ring
  rw [e]
  omega
end CS494S.RL
end

section
set_option autoImplicit false
namespace CS494S
open CatalyticSorting494.Sorting
def setup : Prog := RL.setupP
def condL : Prog := RL.condLP
def progL : Prog := RL.progLP
theorem setup_spec (n b : ℕ) (keys : List ℕ) (hk : IsKeyList n b keys) (hn : 0 < n) (hb : 0 < b)
    (S : ℕ) (z : List Bool) :
    let L := Nat.log 2 (n + b) + 1
    ∃ st c, Run (encodeKeys n b keys) (WC * L) S setup (St.init L z) st c ∧
      SCtx n b L (WC * L) z st ∧ c ≤ 100 * opCost (WC * L) S * (L + 4) :=
  RL.setup_ok n b keys hn hb S z
theorem condL_spec (n b L W S : ℕ) (x z : List Bool) (st : St) (h : SCtx n b L W z st)
    (hW : W = WC * L) (hL : L = Nat.log 2 (n + b) + 1) :
    ∃ st' c, Run x W S condL st st' c ∧ SCtx n b L W z st' ∧
      st'.w 4 = (if regL n W then 1 else 0) ∧ c ≤ 1000 * opCost W S * (W + 1) :=
  RL.condL_ok n b L W S x z st h hW hL
theorem progL_spec (n b : ℕ) (keys : List ℕ) (hk : IsKeyList n b keys) (hn : 0 < n) (hb : 0 < b)
    (S : ℕ) (z : List Bool) (hz : n * b ≤ z.length) (st : St)
    (h : SCtx n b (Nat.log 2 (n + b) + 1) (WC * (Nat.log 2 (n + b) + 1)) z st)
    (hreg : regL n (WC * (Nat.log 2 (n + b) + 1))) :
    let W := WC * (Nat.log 2 (n + b) + 1)
    ∃ st' c, Run (encodeKeys n b keys) W S progL st st' c ∧
      st'.dirty = xorPrefix (sortedOutput b keys) z ∧
      c ≤ 1000 * (n + 1) * (Nat.log 2 (n + 1) + 3) * (b / W + W + 2) * opCost W S :=
  RL.progL_ok n b keys hk hn hb S z hz st _ _ rfl rfl h hreg
end CS494S
end


