-- Prove2me | Definitions.hex_9e.hex_66.Def_CS494X_G2
-- name    : CS494X_G2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:50:12.248581+00:00
-- url     : https://prove2.me/theorems/9e667d3a-f4c6-5e5b-ac94-93bcc14a5750
-- title:
--   Catalytic sorting machine library, part G2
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

import Definitions.hex_03.hex_0c.Def_CS494X_G1b

set_option maxHeartbeats 4000000


section
set_option autoImplicit false
namespace CS494S
namespace RC
open CatalyticSorting494.Sorting CS494S.Sort CS494S.EV CS494S.EVA
def svOf (n b : ℕ) : SV :=
  let p := prmOf n b
  let W := Wof n b
  let M := 2 ^ W
  let lW := Nat.log 2 W
  let ln := Nat.log 2 n
  let lq := lqof n b
  let q2 := 2 * lq
  let lW1 := lW + 1
  let flg := if q2 < lW1 then 1 else 0
  let sb := (lW1 + (M - q2)) % M
  let K := Kof n
  let F := 2 ^ (2 * K)
  let D := F * 19 + 1
  let sz := 2 ^ p.LS
  let NP := p.N * p.g
  let r1 := 2 * (2 * sz)
  let NXM := NP * (p.X * p.MW)
  let NP2 := 2 * (NP * p.P)
  let NM2 := NP * (p.MW * p.MW)
  let r7 := r1 + NXM + NP2 + NP2 + NP2 + NP2 + NM2
  let HPL := r7 + 2 * (NP * p.g)
  { n := n, b := b, L := Lof n b, W := W, M := M, lW := lW, ln := ln, llK := Nat.log 2 ln,
    K2h := Nat.log 2 ln / 2, K := K, L1 := ln + 1, c0 := c0of n, lq := lq, q2 := q2, lW1 := lW1,
    flg := flg, sb := sb, fs := flg * sb, lx := lxof n b, g := p.g, Q := p.Q, X := p.X,
    lN := p.lN, MW := p.MW, K2 := 2 * K, F := F, D19 := F * 19, D := D,
    LS1 := p.lN + c0of n, LS2 := p.lN + c0of n + 5, LS := p.LS, sz := sz, N := p.N, P := p.P,
    nb := n * b, NP := NP, sz2 := 2 * sz, r1 := r1, XMW := p.X * p.MW, NXM := NXM,
    r2 := r1 + NXM, NPP := NP * p.P, NP2 := NP2, r3 := r1 + NXM + NP2,
    r4 := r1 + NXM + NP2 + NP2, r5 := r1 + NXM + NP2 + NP2 + NP2,
    r6 := r1 + NXM + NP2 + NP2 + NP2 + NP2,
    M2 := p.MW * p.MW, NM2 := NM2, r7 := r7, NG := NP * p.g, NG2 := 2 * (NP * p.g), HPL := HPL,
    D1 := D + 1, HP := HPL * (D + 1) }
theorem sz_eq (p : Prm) (h : p.c0 ≤ p.lN) : p.sz = 2 ^ p.LS := by
  simp only [Prm.sz, Prm.NGr, Prm.g, Prm.X, Prm.LS]
  rw [show p.lN + p.c0 + 5 + p.lx = (p.lN - p.c0) + p.c0 + p.c0 + 5 + p.lx by omega]
  simp only [pow_add]; ring
theorem NP_eq (p : Prm) (h : p.c0 ≤ p.lN) : p.NP = p.N * p.g := by
  simp only [Prm.NP, Prm.NGr, Prm.g, Prm.N]
  rw [show p.lN = (p.lN - p.c0) + p.c0 by omega, Nat.add_sub_cancel]
  simp only [pow_add]; try ring
theorem F_eq (K : ℕ) : 2 ^ (2 * K) = 4 ^ K := by rw [pow_mul]; norm_num
theorem sv_D (n b : ℕ) : (svOf n b).D = (prmOf n b).depth := by
  show 2 ^ (2 * Kof n) * 19 + 1 = 19 * 4 ^ Kof n + 1
  rw [F_eq]; ring
theorem sv_HPL (n b : ℕ) (h : (prmOf n b).c0 ≤ (prmOf n b).lN) :
    (svOf n b).HPL = (prmOf n b).HPL := by
  have e1 := sz_eq _ h
  have e2 := NP_eq _ h
  show _ = 4 * (prmOf n b).sz + (prmOf n b).NP * ((prmOf n b).X * (prmOf n b).MW +
    8 * ((prmOf n b).Q * (prmOf n b).Q) + (prmOf n b).MW * (prmOf n b).MW + 2 * (prmOf n b).g)
  rw [e1, e2]
  simp only [svOf, Prm.P]; ring
theorem sv_HP (n b : ℕ) (h : (prmOf n b).c0 ≤ (prmOf n b).lN) :
    (svOf n b).HP = (prmOf n b).HP := by
  have e1 := sv_HPL n b h
  have e2 := sv_D n b
  show (svOf n b).HPL * ((svOf n b).D + 1) = ((prmOf n b).depth + 1) * (prmOf n b).HPL
  rw [e1, e2, mul_comm]
theorem sv_rB (n b : ℕ) (h : (prmOf n b).c0 ≤ (prmOf n b).lN) :
    (prmOf n b).rB 1 = (svOf n b).r1 ∧ (prmOf n b).rB 2 = (svOf n b).r2 ∧
    (prmOf n b).rB 3 = (svOf n b).r3 ∧ (prmOf n b).rB 4 = (svOf n b).r4 ∧
    (prmOf n b).rB 5 = (svOf n b).r5 ∧ (prmOf n b).rB 6 = (svOf n b).r6 ∧
    (prmOf n b).rB 7 = (svOf n b).r7 := by
  have e1 := sz_eq _ h
  have e2 := NP_eq _ h
  simp only [Prm.rB, Finset.sum_range_succ, Finset.sum_range_zero, Prm.cnt, Prm.Ms, Prm.Xs,
    e1, e2, svOf, Prm.P]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring
theorem two_pow_gt (m : ℕ) (h : 2 ≤ m) : m + 1 < 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k <;> simp_all
    · have := ih hk; rw [pow_succ]; omega
end RC
end CS494S
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace RC
open CatalyticSorting494.Sorting CS494S.Sort CS494S.EV CS494S.EVA
def zeroW : List Wd := [36, 37, 38, 39, 45, 46, 47, 55, 56, 57]
def zeroL : List Op := zeroW.map Op.zero
def instSetupP : Prog := .seq (seqs ((msOf default).map Mc.prog)) (opsP zeroL)
section
variable {x : List Bool} {W : ℕ}
theorem zeros_apply (l : List Wd) (s : St) :
    (∀ j, (applyAll x W (l.map Op.zero) s).w j = if j ∈ l then 0 else s.w j) ∧
    (applyAll x W (l.map Op.zero) s).dirty = s.dirty ∧
    (applyAll x W (l.map Op.zero) s).stk = s.stk := by
  induction l generalizing s with
  | nil => simp [applyAll]
  | cons d l ih =>
    obtain ⟨h1, h2, h3⟩ := ih (Op.apply x W s (.zero d))
    simp only [Op.apply] at h1 h2 h3
    simp only [List.map_cons, applyAll_cons, Op.apply]
    refine ⟨fun j => ?_, by rw [h2]; rfl, by rw [h3]; rfl⟩
    rw [h1 j, set_w]
    by_cases hj : j = d <;> by_cases hl : j ∈ l <;> simp [hj, hl]
theorem scr_mem (j : Wd) : (j ∈ zeroW) = (scrB j = true) := by
  revert j; decide
theorem evAll_dirty (ms : List Mc) (t : St) :
    (evAll ms t).dirty = t.dirty ∧ (evAll ms t).stk = t.stk := by
  induction ms generalizing t with
  | nil => exact ⟨rfl, rfl⟩
  | cons m ms ih => exact ih _
theorem cost_facts (W K ln c0 lq op : ℕ) (hW : 27 ≤ W) (hc0 : c0 + 1 ≤ ln + 5) (hlq : lq ≤ W) :
    op ≤ 8 * (W + 6) * (K + 6) * (ln + 6) * op ∧
    (16 + 1) * op ≤ 8 * (W + 6) * (K + 6) * (ln + 6) * op ∧
    (19 + 1) * op ≤ 8 * (W + 6) * (K + 6) * (ln + 6) * op ∧
    (5 + 1) * op ≤ 8 * (W + 6) * (K + 6) * (ln + 6) * op ∧
    (W + 2) * (4 * op) ≤ 8 * (W + 6) * (K + 6) * (ln + 6) * op ∧
    (W + 2) * (8 * op) ≤ 8 * (W + 6) * (K + 6) * (ln + 6) * op ∧
    (K + 2) * (8 * op) ≤ 8 * (W + 6) * (K + 6) * (ln + 6) * op ∧
    5 * op + (K + 3) * (8 * op) + (c0 + 1) * ((K + 5) * (8 * op)) ≤
      8 * (W + 6) * (K + 6) * (ln + 6) * op ∧
    5 * op + (lq + 1) * (5 * op) ≤ 8 * (W + 6) * (K + 6) * (ln + 6) * op ∧
    60 * op ≤ 8 * (W + 6) * (K + 6) * (ln + 6) * op ∧
    63 * (8 * (W + 6) * (K + 6) * (ln + 6) * op) + 10 * op ≤
      10 ^ 5 * (W + 1) * (K + 1) * (ln + 5) * op := by
  obtain ⟨Z, hZ⟩ : ∃ Z, (W + 6) * (K + 6) * (ln + 6) = Z := ⟨_, rfl⟩
  have eB : 8 * (W + 6) * (K + 6) * (ln + 6) * op = (8 * Z) * op := by rw [← hZ]; ring
  rw [eB]
  have h1 : (K + 6) * (ln + 6) ≥ 36 := by nlinarith
  have hWZ : 33 * 36 ≤ Z := by rw [← hZ]; nlinarith
  have hW2 : W + 6 ≤ Z := by rw [← hZ, mul_assoc]; nlinarith
  have hK2 : (K + 6) * (ln + 6) ≤ Z := by rw [← hZ, mul_assoc]; nlinarith
  have hK3 : K + 6 ≤ (K + 6) * (ln + 6) := by nlinarith
  have hc : (c0 + 1) * (K + 5) ≤ (ln + 5) * (K + 5) := Nat.mul_le_mul_right _ hc0
  have hc' : 29 + 8 * K + 8 * ((ln + 5) * (K + 5)) ≤ 8 * ((K + 6) * (ln + 6)) := by nlinarith
  have hfin : Z ≤ 72 * ((W + 1) * (K + 1) * (ln + 5)) := by
    rw [← hZ]
    have a1 : W + 6 ≤ 6 * (W + 1) := by omega
    have a2 : K + 6 ≤ 6 * (K + 1) := by omega
    have a3 : ln + 6 ≤ 2 * (ln + 5) := by omega
    calc (W + 6) * (K + 6) * (ln + 6) ≤ (6 * (W + 1)) * (6 * (K + 1)) * (2 * (ln + 5)) :=
          Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3
      _ = 72 * ((W + 1) * (K + 1) * (ln + 5)) := by ring
  have m : ∀ a : ℕ, a ≤ 8 * Z → a * op ≤ 8 * Z * op := fun a ha => Nat.mul_le_mul_right _ ha
  refine ⟨?_, m _ (by omega), m _ (by omega), m _ (by omega), ?_, ?_, ?_, ?_, ?_, m _ (by omega), ?_⟩
  · exact le_trans (by simp) (m 1 (by omega))
  · rw [show (W + 2) * (4 * op) = (4 * (W + 2)) * op by ring]; exact m _ (by omega)
  · rw [show (W + 2) * (8 * op) = (8 * (W + 2)) * op by ring]; exact m _ (by omega)
  · rw [show (K + 2) * (8 * op) = (8 * (K + 2)) * op by ring]; exact m _ (by omega)
  · rw [show 5 * op + (K + 3) * (8 * op) + (c0 + 1) * ((K + 5) * (8 * op)) =
      (29 + 8 * K + 8 * ((c0 + 1) * (K + 5))) * op by ring]; exact m _ (by omega)
  · rw [show 5 * op + (lq + 1) * (5 * op) = (10 + 5 * lq) * op by ring]; exact m _ (by omega)
  · rw [show 63 * (8 * Z * op) + 10 * op = (504 * Z + 10) * op by ring,
      show 10 ^ 5 * (W + 1) * (K + 1) * (ln + 5) * op =
        (10 ^ 5 * ((W + 1) * (K + 1) * (ln + 5))) * op by ring]
    exact Nat.mul_le_mul_right _ (by omega)
theorem lx_val (W q2 lW1 : ℕ) (hq : q2 < 2 ^ W) (hl : lW1 < 2 ^ W) :
    (q2 + (if q2 < lW1 then 1 else 0) * ((lW1 + (2 ^ W - q2)) % 2 ^ W)) % 2 ^ W = max q2 lW1 := by
  generalize 2 ^ W = M at *
  split_ifs with hc
  · rw [show lW1 + (M - q2) = (lW1 - q2) + M by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show lW1 - q2 < M by omega), one_mul, show q2 + (lW1 - q2) = lW1 by omega,
      Nat.mod_eq_of_lt hl, max_eq_right hc.le]
  · rw [zero_mul, add_zero, Nat.mod_eq_of_lt hq, max_eq_left (by omega)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem instSetup_spec' (n b : ℕ) (keys : List ℕ) (hn : 0 < n) (hb : 0 < b)
    (hreg : ¬ regL n (Wof n b)) (z : List Bool) (hz : z.length = capC n b)
    (st : St) (h : SCtx n b (Lof n b) (Wof n b) z st) :
    ∃ st' c, Run (encodeKeys n b keys) (Wof n b) (Sof n) instSetupP st st' c ∧
      InvC n b st' ∧ (∀ i, st'.w i < 2 ^ Wof n b) ∧ st'.stk = [] ∧ st'.dirty = z ∧
      st'.w 16 = (prmOf n b).depth ∧ st'.w 17 = (prmOf n b).LS ∧ st'.w 18 = (prmOf n b).HP ∧
      st'.w 19 = (prmOf n b).kap ∧ st'.w 20 = baseOf n b ∧ c ≤ cSetupC n b := by
  have hok := prmOf_ok' n b hn hb hreg
  have hcap := capC_lt' n b hn hb hreg
  obtain ⟨hroom, hszc, hhpc, _⟩ := cap_ge n b
  have hW16 := RCN.W16 n b
  have hnb := RCN.nb_lt n b
  have hlnL := RCN.log_n_le n b
  have hKl := RCP.K_le n
  have hc0s := RCN.c0_small n
  have hL2 : 2 ≤ Lof n b := by
    have : 0 < Nat.log 2 (n + b) := Nat.log_pos (by norm_num) (by omega)
    unfold Lof; omega
  have hWL : Wof n b = 16 * Lof n b := rfl
  have hLW : 2 ^ Lof n b ≤ 2 ^ Wof n b := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hW27 : 27 ≤ Wof n b := by omega
  have hMpos : 2 ^ 27 ≤ 2 ^ Wof n b := Nat.pow_le_pow_right (by norm_num) hW27
  have hWlt : Wof n b < 2 ^ Wof n b := Nat.lt_two_pow_self
  have hlogW2 : 2 ≤ Nat.log 2 (Wof n b) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hlogWle : 2 ^ Nat.log 2 (Wof n b) ≤ Wof n b := Nat.pow_log_le_self 2 (by omega)
  have hlW1 : Nat.log 2 (Wof n b) + 1 < Wof n b :=
    lt_of_lt_of_le (two_pow_gt _ hlogW2) hlogWle
  have hLSW : (prmOf n b).LS < Wof n b :=
    (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt hszc hcap)
  have hq2 : 2 * lqof n b ≤ lxof n b := le_max_left _ _
  have hlx : lxof n b ≤ (prmOf n b).LS := by
    show lxof n b ≤ (prmOf n b).lN + c0of n + 5 + lxof n b; omega
  have hc0lN : c0of n ≤ (prmOf n b).lN := hok.c0_le
  have hpos : ∀ k, 1 ≤ 2 ^ k := fun k => Nat.one_le_two_pow
  have hNP : 1 ≤ (prmOf n b).N * (prmOf n b).g := Nat.mul_le_mul (hpos _) (hpos _)
  have hPp : 1 ≤ (prmOf n b).P := Nat.mul_le_mul (hpos _) (hpos _)
  have hHP := sv_HP n b hc0lN
  have hHPL := sv_HPL n b hc0lN
  have hHPL1 : 1 ≤ (svOf n b).HPL := by
    show 1 ≤ 2 * (2 * 2 ^ (prmOf n b).LS) + _ + _ + _ + _ + _ + _ + _
    have := hpos (prmOf n b).LS; omega
  have hcf := cost_facts (Wof n b) (Kof n) (Nat.log 2 n) (c0of n) (lqof n b) (opCost (Wof n b) (Sof n))
    hW27 (by omega) (by omega)
  obtain ⟨k1, k17, k20, k6, k4, k8, kcs, kc0, klq, kvm, ktot⟩ := hcf
  have hR := ms_ok (x := encodeKeys n b keys) (S := Sof n) (svOf n b)
    (8 * (Wof n b + 6) * (Kof n + 6) * (Nat.log 2 n + 6) * opCost (Wof n b) (Sof n)) st
    h.w0 h.w1 h.w2 rfl (by show Lof n b * 16 = 16 * Lof n b; ring) rfl rfl rfl rfl
    (by show Nat.log 2 (Nat.log 2 n) / 2 / 2 = Kof n; unfold Kof; omega)
    rfl rfl rfl rfl rfl rfl
    (lx_val (Wof n b) (2 * lqof n b) (Nat.log 2 (Wof n b) + 1) (by omega) (by omega))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by show (svOf n b).HP < 2 ^ Wof n b; rw [hHP]; omega)
    (Nat.le_mul_of_pos_right _ (by show 0 < (svOf n b).D + 1; omega)) (Nat.le_mul_of_pos_left _ (show 0 < (svOf n b).HPL by omega))
    (Nat.le_mul_of_pos_left _ hNP) (Nat.le_mul_of_pos_left _ hNP) (Nat.le_mul_of_pos_left _ hNP)
    (Nat.le_mul_of_pos_right _ hPp) (Nat.le_mul_of_pos_left _ (hpos _))
    (Nat.le_mul_of_pos_right _ (hpos _)) (Nat.le_mul_of_pos_left _ (hpos _))
    (Nat.le_mul_of_pos_right _ (hpos _)) (Nat.le_mul_of_pos_left _ (hpos _))
    Nat.lt_two_pow_self Nat.lt_two_pow_self hLSW hc0lN hok.c0_ge hq2 hlW1
    (by show 2 * Kof n < Wof n b; omega)
    (Nat.mod_lt _ (by omega))
    (by show (if _ then 1 else 0) * (svOf n b).sb ≤ (svOf n b).sb; split_ifs <;> simp)
    (by show (if _ then 1 else 0) ≤ 1; split_ifs <;> simp)
    (by show n * b < 2 ^ Wof n b; unfold baseOf at hroom; omega)
    (by show n < 2 ^ Wof n b; omega) hWlt (Nat.log_le_self 2 (Wof n b)) (by show Nat.log 2 n < Wof n b; omega)
    (Nat.log_le_self 2 (Nat.log 2 n)) hW27 (by show 100 ≤ 2 ^ Wof n b; omega)
    (by show Nat.log 2 n + 1 ≤ Net.cs (c0of n) (Kof n); have := RCP.c0_spec n; omega)
    (by
      intro c' h4 hlt
      have hm := Nat.find_min (c0_exists n (Kof n)) hlt
      show Net.cs c' (Kof n) < Nat.log 2 n + 1
      simp only [not_and, not_lt] at hm
      have := hm h4; omega)
    (RCP.lq_spec n b)
    (by
      intro q' hlt
      have hm := Nat.find_min (lq_exists b (Wof n b) (by unfold Wof Lof; omega)) hlt
      show 2 ^ q' * 2 ^ q' * Wof n b < b + 1
      omega)
    (by
      show 4 * (b + 1) ≤ 2 ^ Wof n b
      have : 4 * 2 ^ Lof n b ≤ 2 ^ Wof n b := by
        rw [show 4 * 2 ^ Lof n b = 2 ^ (Lof n b + 2) by rw [pow_add]; ring]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)
    k1 k17 k20 k6 k4 k8 kcs kc0 klq kvm
  have hF : Fw (encodeKeys n b keys) (Wof n b) (Sof n) instSetupP st
      (fun s' => ∃ s1, Ag s1 (evAll (msOf (svOf n b)) st) ∧
        s' = applyAll (encodeKeys n b keys) (Wof n b) zeroL s1)
      (63 * (8 * (Wof n b + 6) * (Kof n + 6) * (Nat.log 2 n + 6) * opCost (Wof n b) (Sof n)) +
        10 * opCost (Wof n b) (Sof n)) := by
    unfold instSetupP
    rw [msOf_prog default (svOf n b)]
    have h1 := mcs_fw (x := encodeKeys n b keys) (W := Wof n b) (S := Sof n) _ (msOf (svOf n b))
      (by simp [msOf]) st st (Ag.refl st) hR
    rw [msOf_len] at h1
    exact fw_seq h1 (fun s1 hs1 => fw_mono (fw_ops zeroL rfl (by simp [zeroL, zeroW]) s1)
      (fun s' hs' => ⟨s1, hs1, hs'⟩) (by rfl))
  obtain ⟨st', c, hrun, ⟨s1, hag, rfl⟩, hc⟩ := hF
  obtain ⟨hz1, hz2, hz3⟩ := zeros_apply (x := encodeKeys n b keys) (W := Wof n b) zeroW s1
  have hT : ∀ j, scrB j = false →
      (applyAll (encodeKeys n b keys) (Wof n b) zeroL s1).w j = (evAll (msOf (svOf n b)) st).w j := by
    intro j hj
    have hm : j ∉ zeroW := by rw [scr_mem, hj]; simp
    rw [show zeroL = zeroW.map Op.zero from rfl, hz1 j, if_neg hm]
    exact hag.1 j hj
  have hdT := evAll_dirty (msOf (svOf n b)) st
  have hdirty : (applyAll (encodeKeys n b keys) (Wof n b) zeroL s1).dirty = z := by
    rw [show zeroL = zeroW.map Op.zero from rfl, hz2, hag.2.1, hdT.1, h.dirty]
  have hstk : (applyAll (encodeKeys n b keys) (Wof n b) zeroL s1).stk = [] := by
    rw [show zeroL = zeroW.map Op.zero from rfl, hz3, hag.2.2, hdT.2, h.stk]
  have hlogW1 : 1 ≤ Nat.log 2 (Wof n b) := by omega
  have hrB := sv_rB n b hc0lN
  have hsz := sz_eq (prmOf n b) hc0lN
  have hD := sv_D n b
  have w16 : (applyAll (encodeKeys n b keys) (Wof n b) zeroL s1).w 16 = (prmOf n b).depth := by
    rw [hT 16 (by decide), ← hD]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false])
  have w17 : (applyAll (encodeKeys n b keys) (Wof n b) zeroL s1).w 17 = (prmOf n b).LS := by
    rw [hT 17 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  have w18 : (applyAll (encodeKeys n b keys) (Wof n b) zeroL s1).w 18 = (prmOf n b).HP := by
    rw [hT 18 (by decide), ← hHP]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false])
  have w19 : (applyAll (encodeKeys n b keys) (Wof n b) zeroL s1).w 19 = (prmOf n b).kap := by
    rw [hT 19 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false])
    show Nat.log 2 (Wof n b) + 1 = max 2 (Nat.log 2 (Wof n b) + 1)
    omega
  have w20 : (applyAll (encodeKeys n b keys) (Wof n b) zeroL s1).w 20 = baseOf n b := by
    rw [hT 20 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  refine ⟨_, c, hrun, ⟨hok, hreg, hn, hb, by rw [hdirty, hz], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, w16, w17, w18, w19, w20, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, hstk, hdirty, w16, w17, w18, w19, w20, ?_⟩
  · rw [hT 0 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); exact h.w0
  · rw [hT 1 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); exact h.w1
  · rw [hT 2 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); exact h.w2
  · rw [hT 3 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); exact h.w3
  · rw [hT 5 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  · rw [hT 6 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  · rw [hT 7 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  · rw [hT 8 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  · rw [hT 9 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  · rw [hT 10 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  · rw [hT 11 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  · rw [hT 12 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  · rw [hT 13 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  · rw [hT 14 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  · rw [hT 15 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  · rw [hT 21 (by decide), hsz]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  · rw [hT 22 (by decide), ← hHPL]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false])
  · intro r
    fin_cases r
    · refine (hT _ (by simp [scrB])).trans ?_; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); exact hrB.1.symm
    · refine (hT _ (by simp [scrB])).trans ?_; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); exact hrB.2.1.symm
    · refine (hT _ (by simp [scrB])).trans ?_; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); exact hrB.2.2.1.symm
    · refine (hT _ (by simp [scrB])).trans ?_; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); exact hrB.2.2.2.1.symm
    · refine (hT _ (by simp [scrB])).trans ?_; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); exact hrB.2.2.2.2.1.symm
    · refine (hT _ (by simp [scrB])).trans ?_; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); exact hrB.2.2.2.2.2.1.symm
    · refine (hT _ (by simp [scrB])).trans ?_; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); exact hrB.2.2.2.2.2.2.symm
  · rw [hT 30 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false])
    show 2 ^ (2 * Kof n) * 19 = 19 * 4 ^ Kof n
    rw [F_eq]; ring
  · rw [hT 31 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  · rw [hT 32 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false])
  · rw [hT 33 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  · rw [hT 34 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  · rw [hT 35 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); exact F_eq _
  · intro i
    rw [show zeroL = zeroW.map Op.zero from rfl, hz1 i]
    split_ifs with hi
    · exact Nat.two_pow_pos _
    · have hi' : scrB i = false := by rw [scr_mem] at hi; simpa using hi
      rw [hag.1 i hi']
      exact evAll_lt _ _ st h.bound hR i
  · exact le_trans hc ktot
end
end RC
end CS494S
end


