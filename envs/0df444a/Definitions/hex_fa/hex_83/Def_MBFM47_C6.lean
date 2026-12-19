-- Prove2me | Definitions.hex_fa.hex_83.Def_MBFM47_C6
-- name    : MBFM47_C6
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T03:43:50.962136+00:00
-- url     : https://prove2.me/theorems/fa832b37-a65c-5780-a720-3fc9202a9158
-- title:
--   Theorem 4.7 program library (C6)
-- statement:
--   Library chunk of the verified oracle-RAM implementation of the Theorem 4.7 mechanism (Multidimensional Budget-Feasible Mechanism Design, Section 4). It contains machine-level semantics lemmas, a high-level language with a verified compiler to the oracle RAM, the parametric LP solver for $\mathrm{BFLP}$/$\mathrm{CDLP}$ (two-constraint linear programs solved with demand queries), and the correctness, work bounds, and output law of each program stage. It is consumed by the proof of `MultidimBFM.theorem_4_7_v2_poly`.
--
--   **Formalization Note** This file is a proof library (definitions together with supporting lemmas), split into chunks only to stay within the compile limit.
-- source:
--   Multidimensional Budget-Feasible Mechanism Design, Theorem 4.7 and Lemma 4.9 (polynomial-time implementation)

import Definitions.hex_62.hex_74.Def_MBFM47_C5


set_option linter.unusedSimpArgs false

namespace P47
open SantaClausNSW.MaxMin MultidimBFM Finset

theorem MnF_qList_eq (h : HS) (n : ℕ) (a b : ℚ) (l : Fin n → ℚ) (h0 : h.qb 0 = a) (h1 : h.qb 1 = b)
    (hl : ∀ g : Fin n, h.qb (2 + g) = l g) : qList h (n + 2) = a :: b :: List.ofFn l := by
  apply List.ext_getElem
  · simp [qList]
  · intro m hm1 hm2
    rcases m with _ | _ | m
    · simp [qList, h0]
    · simp [qList, h1]
    · simp only [qList, List.getElem_map, List.getElem_range, List.getElem_cons_succ, List.getElem_ofFn]
      rw [show m + 1 + 1 = 2 + m by omega]
      exact hl ⟨m, by simp [qList] at hm1; omega⟩

set_option maxHeartbeats 2000000 in
theorem MnF_pay_Q (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (M : ℕ)
    (hLN : n + 8 ≤ L.N) (hnM : n ≤ M) (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M)
    (i : Fin k) (hbi : bitSizeQ (((i : ℕ)) : ℚ) ≤ M) (T : Finset (Fin n))
    (h : HS) (h1 : h.sc rONE = 1) (hn : h.sc rN = n) (hPI : h.sc rPI = ((i : ℕ) : ℚ))
    (hTS : SetArr h aTS T) (hown : OwnArr h owner) :
    MnF_Sp L O (forUp rF rN (seqs [.ld rT1 aTS rF, .ld rT2 aOWN rF, ifEq rT2 rPI .skip (.const rT1 0),
        .const rT2 2, .add rT2 rT2 rF, .qst rT2 rT1])) h
      (fun h' => (∀ x, x ≠ rF → x ≠ rT1 → x ≠ rT2 → h'.sc x = h.sc x) ∧ h'.ar = h.ar ∧
        h'.out = h.out ∧ h'.olen = h.olen ∧ (∀ m, m < 2 → h'.qb m = h.qb m) ∧
        (∀ g : Fin n, h'.qb (2 + g) = if g ∈ T ∩ G owner i then 1 else 0) ∧
        h'.w ≤ h.w + (n + 1) * (20 * (L.CW + M + 100))) := by
  apply MnF_Sp.forUp n (by decide) (by decide) (by decide) (by decide) hn h1
    (fun j h' => (∀ x, x ≠ rF → x ≠ rT1 → x ≠ rT2 → h'.sc x = h.sc x) ∧ h'.ar = h.ar ∧
        h'.out = h.out ∧ h'.olen = h.olen ∧ (∀ m, m < 2 → h'.qb m = h.qb m) ∧
        (∀ g : Fin n, (g : ℕ) < j → h'.qb (2 + g) = if g ∈ T ∩ G owner i then 1 else 0) ∧
        h'.w ≤ h.w + 21 + j * (20 * (L.CW + M + 100)))
  · refine ⟨fun x hx _ _ => by simp [upd, hx], rfl, rfl, rfl, fun m _ => rfl,
      fun g hg => absurd hg (by omega), by simp [MnF_bQ_zero]⟩
  · intro j hj h' hI hj' hN' h1'
    obtain ⟨hsc, har, hout, holen, hq01, hq, hw⟩ := hI
    set e : Fin n := ⟨j, hj⟩ with he
    have hts' : h'.ar aTS j = if e ∈ T then 1 else 0 := by rw [har]; exact hTS e
    have how' : h'.ar aOWN j = ((owner e : ℕ) : ℚ) := by rw [har]; exact hown e
    have hpi' : h'.sc rPI = ((i : ℕ) : ℚ) := by rw [hsc _ (by decide) (by decide) (by decide), hPI]
    have bj : bitSizeQ (j : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le j; omega
    have bj1 : bitSizeQ ((j : ℚ) + 1) ≤ M + 2 := by
      have := MnF_bQc ((j : ℚ) + 1) (j + 1) (by push_cast; ring); omega
    have b2j : bitSizeQ ((2 : ℚ) + j) ≤ M + 3 := by
      have := MnF_bQc ((2 : ℚ) + j) (2 + j) (by push_cast; ring); omega
    have bn : bitSizeQ (n : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le n; omega
    have bc : bitSizeQ (if e ∈ T then (1 : ℚ) else 0) ≤ 2 := by
      split_ifs <;> simp [MnF_bQ_one, MnF_bQ_zero]
    have bo := hownb e
    have b2 := MnF_bQ_two
    simp only [seqs]
    apply MnF_Sp.seq; apply MnF_Sp.ld j (by decide) (by decide) (by decide) (by simp [MnF_bumpW, hj']) (by omega)
    apply MnF_Sp.seq; apply MnF_Sp.ld j (by decide) (by decide) (by decide) (by simp [upd, MnF_bumpW, hj']) (by omega)
    apply MnF_Sp.seq

    refine MnF_Sp.mono (Q := fun h3 => h3.sc rT1 = (if e ∈ T ∩ G owner i then 1 else 0) ∧
      h3.sc rT2 = ((owner e : ℕ) : ℚ) ∧
      (∀ x, x ≠ rT1 → x ≠ rT2 → h3.sc x = h'.sc x) ∧ h3.ar = h'.ar ∧ h3.qb = h'.qb ∧
      h3.out = h'.out ∧ h3.olen = h'.olen ∧
      h3.w ≤ h'.w + (L.CW + bitSizeQ (j : ℚ) + bitSizeQ (n : ℚ)) + (L.CW + 2) + (L.CW + M) +
        2 * (L.CW + 2 * M) + 21) ?_ ?_
    · by_cases hoi : owner e = i
      · apply MnF_Sp.ifEq_eq (by decide) (by decide) (by simp [upd, MnF_bumpW, how', hpi', hoi])
        apply MnF_Sp.skip
        refine ⟨?_, by simp [upd, MnF_bumpW, how'], fun x hx1 hx2 => by simp [upd, MnF_bumpW, hx1, hx2],
          rfl, rfl, rfl, rfl, ?_⟩
        · simp [upd, MnF_bumpW, hts', G, hoi]
        · simp only [MnF_bumpW, MnF_tC, upd, hj', hN', hts', how', hpi', if_true, if_false,
            show (rT1 : ℕ) ≠ rT2 by decide, show (rPI : ℕ) ≠ rT2 by decide,
            show (rPI : ℕ) ≠ rT1 by decide, show (rT2 : ℕ) ≠ rT1 by decide]
          omega
      · have hne : ((owner e : ℕ) : ℚ) ≠ ((i : ℕ) : ℚ) := by
          intro hh; apply hoi; exact Fin.ext (by exact_mod_cast hh)
        apply MnF_Sp.ifEq_ne (by decide) (by decide) (by simp [upd, MnF_bumpW, how', hpi', hne])
        intro d hd
        apply MnF_Sp.const (by decide)
        refine ⟨?_, by simp [upd, MnF_bumpW, how'], fun x hx1 hx2 => by simp [upd, MnF_bumpW, hx1, hx2],
          rfl, rfl, rfl, rfl, ?_⟩
        · simp [upd, MnF_bumpW, G, hoi]
        · have hd' : d ≤ 2 * (L.CW + bitSizeQ (((owner e : ℕ) : ℚ)) + bitSizeQ (((i : ℕ)) : ℚ)) := by
            simpa [MnF_tC, upd, MnF_bumpW, how', hpi'] using hd
          simp only [MnF_bumpW, MnF_tC, upd, hj', hN', hts', how', hpi', if_true, if_false, MnF_bQ_zero,
            show (rT1 : ℕ) ≠ rT2 by decide, show (rPI : ℕ) ≠ rT2 by decide,
            show (rPI : ℕ) ≠ rT1 by decide, show (rT2 : ℕ) ≠ rT1 by decide]
          omega
    · intro h3 ⟨t1, t2, sc3, ar3, qb3, out3, olen3, w3⟩
      have f3 : h3.sc rF = (j : ℚ) := by rw [sc3 _ (by decide) (by decide), hj']
      apply MnF_Sp.seq; apply MnF_Sp.const (by decide)
      apply MnF_Sp.seq; apply MnF_Sp.add (by decide) (by decide) (by decide)
      apply MnF_Sp.qst (2 + j) (by decide) (by decide) (by simp [upd, f3]) (by omega)
      have bi : bitSizeQ (if e ∈ T ∩ G owner i then (1 : ℚ) else 0) ≤ 2 := by
        split_ifs <;> simp [MnF_bQ_one, MnF_bQ_zero]
      refine ⟨by simp [upd, f3], by simp [upd]; rw [sc3 _ (by decide) (by decide), hN'],
        by simp [upd]; rw [sc3 _ (by decide) (by decide), h1'], ?_⟩
      refine ⟨fun x hx1 hx2 hx3 => ?_, by simp [ar3, har], by simp [out3, hout],
        by simp [olen3, holen], fun m hm => ?_, fun g hg => ?_, ?_⟩
      · simp only [upd, hx1, hx3, if_false]; rw [sc3 x hx2 hx3, hsc x hx1 hx2 hx3]
      · simp only [upd]; rw [if_neg (by omega), qb3, hq01 m hm]
      · simp only [upd]
        by_cases hgj : (g : ℕ) = j
        · have : g = e := Fin.ext hgj
          subst this
          rw [if_pos (by omega)]; simp [upd, t1]
        · rw [if_neg (by omega), qb3]; exact hq g (by omega)
      · show h3.w + (20 + bitSizeQ (2 : ℚ)) + _ + _ + (20 + bitSizeQ (j : ℚ) + 2 + bitSizeQ ((j : ℚ) + 1)) ≤ _
        simp only [upd, f3, t1, if_true, if_false, b2, show (rF : ℕ) ≠ rT2 by decide,
          show (rT1 : ℕ) ≠ rT2 by decide]
        rw [add_mul, one_mul]
        omega
  · intro h' hI hi hb h1'
    obtain ⟨hsc, har, hout, holen, hq01, hq, hw⟩ := hI
    have bn : bitSizeQ (n : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le n; omega
    refine ⟨fun x h1 h2 h3 => by simp [MnF_bumpW, hsc x h1 h2 h3], har, hout, holen, hq01,
      fun g => hq g g.2, ?_⟩
    show h'.w + (L.CW + bitSizeQ (h'.sc rF) + bitSizeQ (h'.sc rN)) ≤ _
    rw [hi, hb, add_mul, one_mul]
    omega

theorem MnF_Runs_seq_inv {L : Lay} {O : Oracle} {s t h h2} (H : Runs L O (.seq s t) h h2) :
    ∃ h1, Runs L O s h h1 ∧ Runs L O t h1 h2 := by
  obtain ⟨f, e⟩ := H
  cases f with
  | zero => simp [exe] at e
  | succ f =>
    rw [exe_seq] at e
    cases e1 : exe L O f s h with
    | none => rw [e1] at e; simp at e
    | some h1 => rw [e1] at e; exact ⟨h1, ⟨f, e1⟩, ⟨f, e⟩⟩

theorem MnF_Sp.assoc {L : Lay} {O : Oracle} {a b c h Q} (H : MnF_Sp L O (.seq (.seq a b) c) h Q) :
    MnF_Sp L O (.seq a (.seq b c)) h Q := by
  obtain ⟨h3, r, q⟩ := H
  obtain ⟨h2, r12, r3⟩ := MnF_Runs_seq_inv r
  obtain ⟨h1, r1, r2⟩ := MnF_Runs_seq_inv r12
  exact ⟨h3, Runs.seq r1 (Runs.seq r2 r3), q⟩

theorem MnF_flag (L : Lay) (O : Oracle) {n : ℕ} (arr flag : ℕ) (ha : arr < 16) (hf : flag < 32)
    (hf1 : flag ≠ rT1) (hfo : flag ≠ rONE) (S : Finset (Fin n)) (e : Fin n) (h : HS)
    (hS : SetArr h arr S) (hF : h.sc rF = ((e : ℕ) : ℚ)) (hN : n ≤ L.N) (h1 : h.sc rONE = 1) :
    MnF_Sp L O (.seq (.ld rT1 arr rF) (ifEq rT1 rONE (.const flag 1) .skip)) h
      (fun h3 => h3.sc flag = (if e ∈ S then 1 else h.sc flag) ∧
        (∀ x, x ≠ rT1 → x ≠ flag → h3.sc x = h.sc x) ∧ h3.ar = h.ar ∧ h3.qb = h.qb ∧
        h3.rb = h.rb ∧ h3.out = h.out ∧ h3.olen = h.olen ∧
        h3.w ≤ h.w + (L.CW + 2) + 2 * (L.CW + 4) + 22) := by
  have ha' : h.ar arr e = if e ∈ S then 1 else 0 := hS e
  apply MnF_Sp.seq; apply MnF_Sp.ld e (by decide) ha (by decide) hF (by have := e.2; omega)
  by_cases he : e ∈ S
  · apply MnF_Sp.ifEq_eq (by decide) (by decide) (by simp [upd, ha', he, h1])
    apply MnF_Sp.const hf
    refine ⟨by simp [upd, he], fun x hx1 hx2 => by simp [upd, MnF_bumpW, hx1, hx2], rfl, rfl, rfl, rfl, rfl, ?_⟩
    simp only [MnF_bumpW, MnF_tC, upd, ha', he, h1, if_true, if_false, MnF_bQ_one,
      show (rONE : ℕ) ≠ rT1 by decide]
    omega
  · apply MnF_Sp.ifEq_ne (by decide) (by decide) (by simp [upd, ha', he, h1])
    intro d hd
    apply MnF_Sp.skip
    refine ⟨by simp [upd, MnF_bumpW, he, hf1], fun x hx1 hx2 => by simp [upd, MnF_bumpW, hx1],
      rfl, rfl, rfl, rfl, rfl, ?_⟩
    have hd' : d ≤ 2 * (L.CW + 1 + 2) := by
      simpa [MnF_tC, upd, ha', he, h1, MnF_bQ_one, MnF_bQ_zero, show (rONE : ℕ) ≠ rT1 by decide] using hd
    simp only [MnF_bumpW, ha', he, if_false, MnF_bQ_zero]
    omega

open Classical in

noncomputable def MnF_flQ {n k : ℕ} (owner : Fin n → Fin k) (i : Fin k) (S : Finset (Fin n)) (f : ℕ) : ℚ :=
  if ∃ g : Fin n, (g : ℕ) < f ∧ g ∈ S ∧ owner g = i then 1 else 0

theorem MnF_flQ_zero {n k : ℕ} (owner : Fin n → Fin k) (i : Fin k) (S : Finset (Fin n)) :
    MnF_flQ owner i S 0 = 0 := by simp [MnF_flQ]

theorem MnF_flQ_succ {n k : ℕ} (owner : Fin n → Fin k) (i : Fin k) (S : Finset (Fin n)) (e : Fin n) :
    MnF_flQ owner i S ((e : ℕ) + 1) = if e ∈ S ∧ owner e = i then 1 else MnF_flQ owner i S e := by
  unfold MnF_flQ
  by_cases h : e ∈ S ∧ owner e = i
  · rw [if_pos h, if_pos ⟨e, by omega, h.1, h.2⟩]
  · rw [if_neg h]
    congr 1
    apply propext; constructor
    · rintro ⟨g, hg, h1, h2⟩
      refine ⟨g, ?_, h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hg with hg | hg
      · exact hg
      · exact absurd ⟨(Fin.ext hg ▸ h1 : e ∈ S), (Fin.ext hg ▸ h2 : owner e = i)⟩ h
    · rintro ⟨g, hg, h1, h2⟩; exact ⟨g, by omega, h1, h2⟩

theorem MnF_flQ_n {n k : ℕ} (owner : Fin n → Fin k) (i : Fin k) (S : Finset (Fin n)) :
    MnF_flQ owner i S n = hitQ S owner i := by
  unfold MnF_flQ hitQ
  congr 1
  apply propext; constructor
  · rintro ⟨g, _, h1, h2⟩; exact ⟨g, by simp [G, h1, h2]⟩
  · rintro ⟨g, hg⟩; simp [G] at hg; exact ⟨g, g.2, hg.1, hg.2⟩

theorem MnF_flQ_01 {n k : ℕ} (owner : Fin n → Fin k) (i : Fin k) (S : Finset (Fin n)) (f : ℕ) :
    bitSizeQ (MnF_flQ owner i S f) ≤ 2 := by
  unfold MnF_flQ; split_ifs <;> simp [MnF_bQ_one, MnF_bQ_zero]

set_option maxHeartbeats 2000000 in
theorem MnF_pay_H (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (M : ℕ)
    (hLN : n + 8 ≤ L.N) (hnM : n ≤ M) (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M)
    (i : Fin k) (hbi : bitSizeQ (((i : ℕ)) : ℚ) ≤ M) (T D1 D2 : Finset (Fin n))
    (h : HS) (h1 : h.sc rONE = 1) (hn : h.sc rN = n) (hPI : h.sc rPI = ((i : ℕ) : ℚ))
    (hTS : SetArr h aTS T) (hX1 : SetArr h aX1 D1) (hX2 : SetArr h aX2 D2) (hown : OwnArr h owner)
    (hFL : h.sc rFL = 0) (hXD : h.sc rXD = 0) (hYD : h.sc rYD = 0) :
    MnF_Sp L O (forUp rF rN (seqs [.ld rT2 aOWN rF, ifEq rT2 rPI (seqs [
        .ld rT1 aTS rF, ifEq rT1 rONE (.const rFL 1) .skip,
        .ld rT1 aX1 rF, ifEq rT1 rONE (.const rXD 1) .skip,
        .ld rT1 aX2 rF, ifEq rT1 rONE (.const rYD 1) .skip]) .skip])) h
      (fun h' => (∀ x, x ≠ rF → x ≠ rT1 → x ≠ rT2 → x ≠ rFL → x ≠ rXD → x ≠ rYD → h'.sc x = h.sc x) ∧
        h'.ar = h.ar ∧ h'.out = h.out ∧ h'.olen = h.olen ∧
        h'.sc rFL = hitQ T owner i ∧ h'.sc rXD = hitQ D1 owner i ∧ h'.sc rYD = hitQ D2 owner i ∧
        h'.w ≤ h.w + (n + 1) * (20 * (L.CW + M + 100))) := by
  apply MnF_Sp.forUp n (by decide) (by decide) (by decide) (by decide) hn h1
    (fun j h' => (∀ x, x ≠ rF → x ≠ rT1 → x ≠ rT2 → x ≠ rFL → x ≠ rXD → x ≠ rYD → h'.sc x = h.sc x) ∧
        h'.ar = h.ar ∧ h'.out = h.out ∧ h'.olen = h.olen ∧
        h'.sc rFL = MnF_flQ owner i T j ∧ h'.sc rXD = MnF_flQ owner i D1 j ∧ h'.sc rYD = MnF_flQ owner i D2 j ∧
        h'.w ≤ h.w + 21 + j * (20 * (L.CW + M + 100)))
  · refine ⟨fun x hx _ _ _ _ _ => by simp [upd, hx], rfl, rfl, rfl, ?_, ?_, ?_, by simp [MnF_bQ_zero]⟩
    · simp [upd, hFL, MnF_flQ_zero]
    · simp [upd, hXD, MnF_flQ_zero]
    · simp [upd, hYD, MnF_flQ_zero]
  · intro j hj h' hI hj' hN' h1'
    obtain ⟨hsc, har, hout, holen, hfl, hxd, hyd, hw⟩ := hI
    set e : Fin n := ⟨j, hj⟩ with he
    have how' : h'.ar aOWN j = ((owner e : ℕ) : ℚ) := by rw [har]; exact hown e
    have hpi' : h'.sc rPI = ((i : ℕ) : ℚ) := by
      rw [hsc _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hPI]
    have bj : bitSizeQ (j : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le j; omega
    have bj1 : bitSizeQ ((j : ℚ) + 1) ≤ M + 2 := by
      have := MnF_bQc ((j : ℚ) + 1) (j + 1) (by push_cast; ring); omega
    have bn : bitSizeQ (n : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le n; omega
    have bo := hownb e
    have hjN : (e : ℕ) = j := rfl
    simp only [seqs]
    apply MnF_Sp.seq; apply MnF_Sp.ld j (by decide) (by decide) (by decide) (by simp [MnF_bumpW, hj']) (by omega)

    refine MnF_Sp.mono (Q := fun h3 =>
      h3.sc rFL = MnF_flQ owner i T (j + 1) ∧ h3.sc rXD = MnF_flQ owner i D1 (j + 1) ∧
      h3.sc rYD = MnF_flQ owner i D2 (j + 1) ∧
      (∀ x, x ≠ rT1 → x ≠ rT2 → x ≠ rFL → x ≠ rXD → x ≠ rYD → h3.sc x = h'.sc x) ∧
      h3.ar = h'.ar ∧ h3.out = h'.out ∧ h3.olen = h'.olen ∧
      h3.w ≤ h'.w + (L.CW + bitSizeQ (j : ℚ) + bitSizeQ (n : ℚ)) + (L.CW + M) +
        2 * (L.CW + 2 * M) + 3 * ((L.CW + 2) + 2 * (L.CW + 4) + 22)) ?_ ?_
    · by_cases hoi : owner e = i
      · apply MnF_Sp.ifEq_eq (by decide) (by decide) (by simp [upd, MnF_bumpW, how', hpi', hoi])
        apply MnF_Sp.assoc; apply MnF_Sp.seq
        refine (MnF_flag L O aTS rFL (by decide) (by decide) (by decide) (by decide) T e _
          (fun g => by simp [MnF_bumpW]; rw [har]; exact hTS g) (by simp [upd, MnF_bumpW, hj', hjN])
          (by omega) (by simp [upd, MnF_bumpW, h1'])).mono ?_
        intro s1 ⟨f1, sc1, ar1, _, _, out1, olen1, w1⟩
        apply MnF_Sp.assoc; apply MnF_Sp.seq
        refine (MnF_flag L O aX1 rXD (by decide) (by decide) (by decide) (by decide) D1 e s1
          (fun g => by rw [ar1]; simp [MnF_bumpW]; rw [har]; exact hX1 g)
          (by rw [sc1 _ (by decide) (by decide)]; simp [upd, MnF_bumpW, hj', hjN])
          (by omega) (by rw [sc1 _ (by decide) (by decide)]; simp [upd, MnF_bumpW, h1'])).mono ?_
        intro s2 ⟨f2, sc2, ar2, _, _, out2, olen2, w2⟩
        refine (MnF_flag L O aX2 rYD (by decide) (by decide) (by decide) (by decide) D2 e s2
          (fun g => by rw [ar2, ar1]; simp [MnF_bumpW]; rw [har]; exact hX2 g)
          (by rw [sc2 _ (by decide) (by decide), sc1 _ (by decide) (by decide)]; simp [upd, MnF_bumpW, hj', hjN])
          (by omega)
          (by rw [sc2 _ (by decide) (by decide), sc1 _ (by decide) (by decide)]; simp [upd, MnF_bumpW, h1'])).mono ?_
        intro s3 ⟨f3, sc3, ar3, _, _, out3, olen3, w3⟩
        refine ⟨?_, ?_, ?_, fun x a b c d e' => ?_, by rw [ar3, ar2, ar1]; rfl,
          by rw [out3, out2, out1]; rfl, by rw [olen3, olen2, olen1]; rfl, ?_⟩
        · rw [sc3 _ (by decide) (by decide), sc2 _ (by decide) (by decide), f1, ← hjN, MnF_flQ_succ]
          simp [hoi, upd, MnF_bumpW, hfl, hjN]
        · rw [sc3 _ (by decide) (by decide), f2, ← hjN, MnF_flQ_succ]
          rw [sc1 _ (by decide) (by decide)]; simp [hoi, upd, MnF_bumpW, hxd, hjN]
        · rw [f3, ← hjN, MnF_flQ_succ]
          rw [sc2 _ (by decide) (by decide), sc1 _ (by decide) (by decide)]; simp [hoi, upd, MnF_bumpW, hyd, hjN]
        · rw [sc3 x a e', sc2 x a d, sc1 x a c]; simp [upd, MnF_bumpW, b]
        · have tc : MnF_tC L { h' with sc := upd h'.sc rT2 (h'.ar aOWN j), w := h'.w + (L.CW + bitSizeQ (h'.ar aOWN j)) } rT2 rPI ≤ L.CW + 2 * M := by
            simp only [MnF_tC, upd, how', if_true, show (rPI : ℕ) ≠ rT2 by decide, if_false, hpi']; omega
          simp only [MnF_bumpW] at w1
          rw [how'] at w1 tc
          simp only [MnF_tC, hj', hN', upd, MnF_bumpW, how', hpi', if_true, show (rPI : ℕ) ≠ rT2 by decide, if_false] at w1
          omega
      · have hne : ((owner e : ℕ) : ℚ) ≠ ((i : ℕ) : ℚ) := by
          intro hh; apply hoi; exact Fin.ext (by exact_mod_cast hh)
        apply MnF_Sp.ifEq_ne (by decide) (by decide) (by simp [upd, MnF_bumpW, how', hpi', hne])
        intro d hd
        apply MnF_Sp.skip
        refine ⟨?_, ?_, ?_, fun x a b c d' e' => by simp [upd, MnF_bumpW, b], rfl, rfl, rfl, ?_⟩
        · rw [← hjN, MnF_flQ_succ]; simp [hoi, upd, MnF_bumpW, hfl, hjN]
        · rw [← hjN, MnF_flQ_succ]; simp [hoi, upd, MnF_bumpW, hxd, hjN]
        · rw [← hjN, MnF_flQ_succ]; simp [hoi, upd, MnF_bumpW, hyd, hjN]
        · have hd' : d ≤ 2 * (L.CW + bitSizeQ (((owner e : ℕ) : ℚ)) + bitSizeQ (((i : ℕ)) : ℚ)) := by
            simpa [MnF_tC, upd, MnF_bumpW, how', hpi'] using hd
          simp only [MnF_bumpW, MnF_tC, hj', hN', how']
          omega
    · intro h3 ⟨fl3, xd3, yd3, sc3, ar3, out3, olen3, w3⟩
      have f3 : h3.sc rF = (j : ℚ) := by rw [sc3 _ (by decide) (by decide) (by decide) (by decide) (by decide), hj']
      refine ⟨f3, by rw [sc3 _ (by decide) (by decide) (by decide) (by decide) (by decide), hN'],
        by rw [sc3 _ (by decide) (by decide) (by decide) (by decide) (by decide), h1'], ?_⟩
      refine ⟨fun x a b c d e' f' => ?_, by simp [ar3, har], by simp [out3, hout], by simp [olen3, holen],
        by simp [upd, fl3], by simp [upd, xd3], by simp [upd, yd3], ?_⟩
      · simp only [upd, a, if_false]; rw [sc3 x b c d e' f', hsc x a b c d e' f']
      · show h3.w + (20 + bitSizeQ (j : ℚ) + 2 + bitSizeQ ((j : ℚ) + 1)) ≤ _
        rw [add_mul, one_mul]
        omega
  · intro h' hI hi hb h1'
    obtain ⟨hsc, har, hout, holen, hfl, hxd, hyd, hw⟩ := hI
    have bn : bitSizeQ (n : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le n; omega
    refine ⟨fun x a b c d e f => by simp [MnF_bumpW, hsc x a b c d e f], har, hout, holen,
      by simp [MnF_bumpW, hfl, MnF_flQ_n], by simp [MnF_bumpW, hxd, MnF_flQ_n], by simp [MnF_bumpW, hyd, MnF_flQ_n], ?_⟩
    show h'.w + (L.CW + bitSizeQ (h'.sc rF) + bitSizeQ (h'.sc rN)) ≤ _
    rw [hi, hb, add_mul, one_mul]
    omega

theorem MnF_Sp.seqs_app {L : Lay} {O : Oracle} : ∀ (l1 l2 : List St), l1 ≠ [] → l2 ≠ [] → ∀ {h : HS} {Q : HS → Prop},
    MnF_Sp L O (seqs l1) h (fun h1 => MnF_Sp L O (seqs l2) h1 Q) → MnF_Sp L O (seqs (l1 ++ l2)) h Q
  | [], _, h1, _, _, _, _ => absurd rfl h1
  | [a], l2, _, h2, h, Q, H => by
      obtain ⟨b, l2', rfl⟩ := List.exists_cons_of_ne_nil h2
      exact MnF_Sp.seq H
  | a :: b :: l1, l2, _, h2, h, Q, H => by
      obtain ⟨h', r, q⟩ := H
      have r' : Runs L O (.seq a (seqs (b :: l1))) h h' := r
      obtain ⟨h1, r1, r2⟩ := MnF_Runs_seq_inv r'
      obtain ⟨h3, r3, q3⟩ := MnF_Sp.seqs_app (b :: l1) l2 (by simp) h2 ⟨h', r2, q⟩
      exact ⟨h3, Runs.seq r1 r3, q3⟩

theorem MnF_lb_enc {n : ℕ} (S : Finset (Fin n)) : listBits (encSet S) ≤ 3 * n := by
  unfold listBits encSet
  rw [List.length_ofFn, List.map_ofFn, List.sum_ofFn]
  have : ∑ e : Fin n, (bitSizeQ ∘ fun e => if e ∈ S then (1 : ℚ) else 0) e ≤ ∑ _e : Fin n, 2 :=
    Finset.sum_le_sum (fun e _ => by
      simp only [Function.comp]; split_ifs <;> simp [MnF_bQ_one, MnF_bQ_zero])
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

set_option maxHeartbeats 4000000 in
theorem MnF_pay_A (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (M σ : ℕ)
    (hLN : L.N = n + k + 8) (hnM : n ≤ M) (hσM : σ ≤ M) (hOK : OK O owner σ)
    (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M)
    (me : Fin n) (T : Finset (Fin n)) (h : HS) (h1 : h.sc rONE = 1) (h0 : h.sc rZERO = 0)
    (hn : h.sc rN = n) (hME : h.sc rME = ((me : ℕ) : ℚ)) (hTS : SetArr h aTS T)
    (hown : OwnArr h owner) :
    MnF_Sp L O (seqs [.ld rPI aOWN rME, .const rT1 2, .qst rZERO rT1, .qst rONE rPI,
      forUp rF rN (seqs [.ld rT1 aTS rF, .ld rT2 aOWN rF, ifEq rT2 rPI .skip (.const rT1 0),
       .const rT2 2, .add rT2 rT2 rF, .qst rT2 rT1]),
      .const rT2 2, .add rT2 rT2 rN, .query rT2, .rld rCD rONE]) h
      (fun h' => h'.sc rCD = costQ O ((owner me : ℕ)) (T ∩ G owner (owner me)) ∧
        h'.sc rPI = ((owner me : ℕ) : ℚ) ∧
        (∀ x, x ≠ rPI → x ≠ rT1 → x ≠ rT2 → x ≠ rF → x ≠ rCD → h'.sc x = h.sc x) ∧
        h'.ar = h.ar ∧ h'.out = h.out ∧ h'.olen = h.olen ∧
        h'.w ≤ h.w + ((n + 1) * (20 * (L.CW + M + 100)) + 6 * L.CW + 20 * M + 200)) := by
  have hmeN : (me : ℕ) < L.N := by have := me.2; omega
  have bo := hownb me
  have own' : h.ar aOWN me = ((owner me : ℕ) : ℚ) := hown me
  simp only [seqs]
  apply MnF_Sp.seq; apply MnF_Sp.ld me (by decide) (by decide) (by decide) hME hmeN
  apply MnF_Sp.seq; apply MnF_Sp.const (by decide)
  apply MnF_Sp.seq; apply MnF_Sp.qst 0 (by decide) (by decide) (by simp [upd, h0]) (by omega)
  apply MnF_Sp.seq; apply MnF_Sp.qst 1 (by decide) (by decide) (by simp [upd, h1]) (by omega)
  apply MnF_Sp.seq
  refine MnF_Sp.mono (MnF_pay_Q L O owner M (by omega) hnM hownb (owner me) bo T _
    (by simp [upd, h1]) (by simp [upd, hn]) (by simp [upd, own']) (fun g => hTS g) (fun g => hown g)) ?_
  intro hB ⟨scB, arB, outB, olenB, q01, qg, wB⟩
  have q0 : hB.qb 0 = 2 := by rw [q01 0 (by norm_num)]; simp [upd]
  have q1 : hB.qb 1 = ((owner me : ℕ) : ℚ) := by rw [q01 1 (by norm_num)]; simp [upd, own']
  have hq : qList hB (n + 2) = 2 :: ((owner me : ℕ) : ℚ) :: encSet (T ∩ G owner (owner me)) :=
    MnF_qList_eq hB n _ _ _ q0 q1 qg
  obtain ⟨r, hr, hrb⟩ := hOK.cost (owner me) (T ∩ G owner (owner me))
  have nB : hB.sc rN = n := by rw [scB _ (by decide) (by decide) (by decide)]; simp [upd, hn]
  have oB : hB.sc rONE = 1 := by rw [scB _ (by decide) (by decide) (by decide)]; simp [upd, h1]
  have pB : hB.sc rPI = ((owner me : ℕ) : ℚ) := by
    rw [scB _ (by decide) (by decide) (by decide)]; simp [upd, own']
  have bn : bitSizeQ (n : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le n; omega
  have bn2 : bitSizeQ ((2 : ℚ) + n) ≤ M + 3 := by
    have := MnF_bQc ((2 : ℚ) + n) (2 + n) (by push_cast; ring); omega
  have hl1 : listBits (2 :: ((owner me : ℕ) : ℚ) :: encSet (T ∩ G owner (owner me))) ≤ 3 * n + 5 + M := by
    have := MnF_lb_enc (T ∩ G owner (owner me))
    simp only [listBits, List.length_cons, List.map_cons, List.sum_cons] at this ⊢
    rw [MnF_bQ_two]; omega
  have hl2 : listBits [r] ≤ 1 + M := by simp [listBits]; omega
  apply MnF_Sp.seq; apply MnF_Sp.const (by decide)
  apply MnF_Sp.seq; apply MnF_Sp.add (by decide) (by decide) (by decide)
  apply MnF_Sp.seq; apply MnF_Sp.query (n + 2) (by decide) (by simp [upd, nB]; push_cast; ring) (by omega)
  apply MnF_Sp.rld 1 (by decide) (by decide) (by simp [upd, oB]) (by omega)
  simp only [upd, nB, if_true, show (rT2 : ℕ) ≠ rCD by decide, show (rONE : ℕ) ≠ rCD by decide,
    show (rPI : ℕ) ≠ rCD by decide, show (rPI : ℕ) ≠ rT2 by decide, if_false]
  have hq' : (List.range (n + 2)).map hB.qb = 2 :: ((owner me : ℕ) : ℚ) :: encSet (T ∩ G owner (owner me)) := hq
  have ab : ∀ s : HS, ansBuf s [r] 1 = r := fun s => by simp [ansBuf]
  simp only [qList]
  rw [hq', hr, ab]
  refine ⟨by simp [costQ, hr], by simp [pB], fun x a b c d e => ?_, arB, outB, olenB, ?_⟩
  · simp only [e, if_false, c]
    rw [scB x d b c]; simp [upd, a, b]
  · have e1 : (rN : ℕ) ≠ rT2 := by decide
    simp only [e1, if_false]
    simp only [MnF_bQ_two, upd, own'] at wB
    have bo2 := hownb me
    have e2 : (rPI : ℕ) ≠ rT1 := by decide
    simp only [e2, if_true, if_false, MnF_bQ_two] at wB
    rw [MnF_bQ_two]
    omega

set_option maxHeartbeats 4000000 in
theorem MnF_pay_C (L : Lay) (O : Oracle) (n i me : ℕ) (Y : ℕ) (th xd yd val R kap cd fl : ℚ)
    (hNi : n + i < L.N) (hme : me < L.N)
    (h : HS) (h1 : h.sc rONE = 1) (h0 : h.sc rZERO = 0) (hn : h.sc rN = n) (hPI : h.sc rPI = i)
    (hME : h.sc rME = me) (hTH : h.sc rTH = th) (hXD : h.sc rXD = xd) (hYD : h.sc rYD = yd)
    (hYLO : h.sc rYLO = val) (hKAP : h.sc rKAP = kap) (hRR : h.ar aRR me = R) (hCD : h.sc rCD = cd)
    (hFL : h.sc rFL = fl)
    (bth : bitSizeQ th ≤ Y) (bxd : bitSizeQ xd ≤ Y) (byd : bitSizeQ yd ≤ Y) (bval : bitSizeQ val ≤ Y)
    (bR : bitSizeQ R ≤ Y) (bkap : bitSizeQ kap ≤ Y) (bcd : bitSizeQ cd ≤ Y) (bfl : bitSizeQ fl ≤ Y)
    (bn : bitSizeQ (n : ℚ) ≤ Y) (bi : bitSizeQ (i : ℚ) ≤ Y) (bni : bitSizeQ ((n + i : ℕ) : ℚ) ≤ Y) :
    MnF_Sp L O (seqs [.mul rT1 rTH rXD, .sub rT2 rONE rTH, .mul rT2 rT2 rYD, .add rPR rT1 rT2,
      .ld rT1 aRR rME, .sub rT1 rYLO rT1, .div rMU rT1 rKAP, .add rVD rCD rZERO,
      ifEq rFL rONE (.ite rZERO rPR (seqs [.div rT1 rMU rPR, .add rVD rVD rT1]) .skip) .skip,
      .add rT1 rN rPI, .ost rT1 rVD]) h
      (fun h' => h'.out = upd h.out (n + i) (cd + (if fl = 1 ∧ 0 < th * xd + (1 - th) * yd then
          ((val - R) / kap) / (th * xd + (1 - th) * yd) else 0)) ∧
        (∀ x, x ≠ rT1 → x ≠ rT2 → x ≠ rPR → x ≠ rMU → x ≠ rVD → h'.sc x = h.sc x) ∧
        h'.ar = h.ar ∧ h'.olen = h.olen ∧ h'.w ≤ h.w + 8 * L.CW + 300 * Y + 1000) := by
  set P := th * xd + (1 - th) * yd with hPdef
  set mu := (val - R) / kap with hmu
  have b1 : bitSizeQ (th * xd) ≤ 2 * Y := by have := MnF_bQ_mul th xd; omega
  have b2 : bitSizeQ (1 - th) ≤ 2 * Y + 5 := by
    have := MnF_bQ_sub 1 th; rw [MnF_bQ_one] at this; omega
  have b3 : bitSizeQ ((1 - th) * yd) ≤ 3 * Y + 5 := by have := MnF_bQ_mul (1 - th) yd; omega
  have bP : bitSizeQ P ≤ 10 * Y + 11 := by have := MnF_bQ_add (th * xd) ((1 - th) * yd); rw [← hPdef] at this; omega
  have b5 : bitSizeQ (val - R) ≤ 4 * Y + 1 := by have := MnF_bQ_sub val R; omega
  have bmu : bitSizeQ mu ≤ 5 * Y + 1 := by have := MnF_bQ_div (val - R) kap; rw [← hmu] at this; omega
  have bq : bitSizeQ (mu / P) ≤ 15 * Y + 12 := by have := MnF_bQ_div mu P; omega
  have bv : bitSizeQ (cd + 0 + mu / P) ≤ 32 * Y + 25 := by
    have := MnF_bQ_add (cd + 0) (mu / P); rw [add_zero] at this ⊢; omega
  have bc0 : bitSizeQ (cd + 0) ≤ Y := by rw [add_zero]; exact bcd
  have b0 : bitSizeQ (0 : ℚ) ≤ Y + 1 := by rw [MnF_bQ_zero]; omega
  have b1' : bitSizeQ (1 : ℚ) ≤ Y + 2 := by rw [MnF_bQ_one]; omega
  have bni' : bitSizeQ ((n : ℚ) + (i : ℚ)) ≤ Y := by rw [← Nat.cast_add]; exact bni
  simp only [seqs]
  apply MnF_Sp.seq; apply MnF_Sp.mul (by decide) (by decide) (by decide)
  apply MnF_Sp.seq; apply MnF_Sp.sub (by decide) (by decide) (by decide)
  apply MnF_Sp.seq; apply MnF_Sp.mul (by decide) (by decide) (by decide)
  apply MnF_Sp.seq; apply MnF_Sp.add (by decide) (by decide) (by decide)
  apply MnF_Sp.seq; apply MnF_Sp.ld me (by decide) (by decide) (by decide) (by simp [upd, hME]) hme
  apply MnF_Sp.seq; apply MnF_Sp.sub (by decide) (by decide) (by decide)
  apply MnF_Sp.seq; apply MnF_Sp.div (by decide) (by decide) (by decide)
  apply MnF_Sp.seq; apply MnF_Sp.add (by decide) (by decide) (by decide)
  apply MnF_Sp.seq
  apply MnF_Sp.pre (fun s => s.sc rPR = P ∧ s.sc rMU = mu ∧ s.sc rVD = cd + 0 ∧
      (∀ x, x ≠ rT1 → x ≠ rT2 → x ≠ rPR → x ≠ rMU → x ≠ rVD → s.sc x = h.sc x) ∧
      s.ar = h.ar ∧ s.out = h.out ∧ s.olen = h.olen ∧ s.w ≤ h.w + L.CW + 100 * Y + 300)
  · refine ⟨by simp [upd, hTH, hXD, hYD, h1, hPdef], by simp [upd, hYLO, hRR, hKAP, hmu],
      by simp [upd, hCD, h0], fun x a b c d e => by simp [upd, a, b, c, d, e], rfl, rfl, rfl, ?_⟩
    simp only [upd, hTH, hXD, hYD, h1, hYLO, hRR, hKAP, hCD, h0, if_true, if_false,
      show (rT1 : ℕ) ≠ rT2 by decide, show (rT2 : ℕ) ≠ rT1 by decide, show (rTH : ℕ) ≠ rT1 by decide,
      show (rTH : ℕ) ≠ rT2 by decide, show (rXD : ℕ) ≠ rT1 by decide, show (rONE : ℕ) ≠ rT1 by decide,
      show (rONE : ℕ) ≠ rT2 by decide, show (rYD : ℕ) ≠ rT1 by decide, show (rYD : ℕ) ≠ rT2 by decide,
      show (rME : ℕ) ≠ rT1 by decide, show (rME : ℕ) ≠ rT2 by decide, show (rME : ℕ) ≠ rPR by decide,
      show (rYLO : ℕ) ≠ rT1 by decide, show (rYLO : ℕ) ≠ rT2 by decide, show (rYLO : ℕ) ≠ rPR by decide,
      show (rKAP : ℕ) ≠ rT1 by decide, show (rKAP : ℕ) ≠ rT2 by decide, show (rKAP : ℕ) ≠ rPR by decide,
      show (rCD : ℕ) ≠ rT1 by decide, show (rCD : ℕ) ≠ rT2 by decide, show (rCD : ℕ) ≠ rPR by decide,
      show (rCD : ℕ) ≠ rMU by decide, show (rZERO : ℕ) ≠ rT1 by decide, show (rZERO : ℕ) ≠ rT2 by decide,
      show (rZERO : ℕ) ≠ rPR by decide, show (rZERO : ℕ) ≠ rMU by decide, show (rT1 : ℕ) ≠ rPR by decide,
      show (rT2 : ℕ) ≠ rPR by decide]
    rw [← hmu, ← hPdef]
    omega
  intro s ⟨sPR, sMU, sVD, ssc, sar, sout, solen, sw⟩
  have sFL : s.sc rFL = fl := by rw [ssc _ (by decide) (by decide) (by decide) (by decide) (by decide), hFL]
  have s1 : s.sc rONE = 1 := by rw [ssc _ (by decide) (by decide) (by decide) (by decide) (by decide), h1]
  have s0 : s.sc rZERO = 0 := by rw [ssc _ (by decide) (by decide) (by decide) (by decide) (by decide), h0]
  have sN : s.sc rN = n := by rw [ssc _ (by decide) (by decide) (by decide) (by decide) (by decide), hn]
  have sPI : s.sc rPI = i := by rw [ssc _ (by decide) (by decide) (by decide) (by decide) (by decide), hPI]
  refine MnF_Sp.mono (Q := fun s2 => s2.sc rVD = cd + (if fl = 1 ∧ 0 < P then mu / P else 0) ∧
      (∀ x, x ≠ rT1 → x ≠ rVD → s2.sc x = s.sc x) ∧ s2.ar = s.ar ∧ s2.out = s.out ∧
      s2.olen = s.olen ∧ s2.w ≤ s.w + 3 * L.CW + 150 * Y + 400) ?_ ?_
  · by_cases hfl : fl = 1
    · apply MnF_Sp.ifEq_eq (by decide) (by decide) (by rw [sFL, s1, hfl])
      by_cases hP : 0 < P
      · apply MnF_Sp.ite_t (by decide) (by decide) (by simp [MnF_bumpW, s0, sPR, hP])
        apply MnF_Sp.seq; apply MnF_Sp.div (by decide) (by decide) (by decide)
        apply MnF_Sp.add (by decide) (by decide) (by decide)
        refine ⟨?_, fun x a b => ?_, rfl, rfl, rfl, ?_⟩
        · simp [upd, testW, MnF_bumpW, sVD, sMU, sPR, hfl, hP]
        · simp [upd, testW, MnF_bumpW, a, b]
        · simp only [upd, testW, MnF_bumpW, MnF_tC, sVD, sMU, sPR, sFL, s1, s0, if_true, if_false,
            show (rVD : ℕ) ≠ rT1 by decide, show (rMU : ℕ) ≠ rT1 by decide, show (rPR : ℕ) ≠ rT1 by decide]
          omega
      · apply MnF_Sp.ite_f (by decide) (by decide) (by simp [MnF_bumpW, s0, sPR, hP])
        apply MnF_Sp.skip
        refine ⟨?_, fun x a b => ?_, rfl, rfl, rfl, ?_⟩
        · simp [testW, MnF_bumpW, sVD, hP]
        · simp [testW, MnF_bumpW]
        · simp only [testW, MnF_bumpW, MnF_tC, sFL, s1, s0, sPR]
          omega
    · apply MnF_Sp.ifEq_ne (by decide) (by decide) (by rw [sFL, s1]; exact hfl)
      intro d hd
      apply MnF_Sp.skip
      refine ⟨by simp [MnF_bumpW, sVD, hfl], fun x a b => by simp [MnF_bumpW], rfl, rfl, rfl, ?_⟩
      simp only [MnF_tC, sFL, s1] at hd
      simp only [MnF_bumpW]
      rw [MnF_bQ_one] at hd
      omega
  · intro s2 ⟨vd2, sc2, ar2, out2, olen2, w2⟩
    apply MnF_Sp.seq; apply MnF_Sp.add (by decide) (by decide) (by decide)
    apply MnF_Sp.ost (n + i) (by decide) (by decide)
      (by simp [upd]; rw [sc2 _ (by decide) (by decide), sc2 _ (by decide) (by decide), sN, sPI]) hNi
    have vfin : bitSizeQ (cd + (if fl = 1 ∧ 0 < P then mu / P else 0)) ≤ 32 * Y + 25 := by
      split_ifs
      · rw [← add_zero cd] at bv ⊢; simpa [add_assoc] using bv
      · rw [add_zero]; omega
    refine ⟨?_, fun x a b c d e => ?_, by simp [ar2, sar], by simp [olen2, solen], ?_⟩
    · simp only [upd, show (rVD : ℕ) ≠ rT1 by decide, if_false, vd2, out2, sout]
    · simp only [upd, a, if_false]; rw [sc2 x a e, ssc x a b c d e]
    · simp only [upd, show (rVD : ℕ) ≠ rT1 by decide, if_false, vd2,
        sc2 _ (by decide : (rN : ℕ) ≠ rT1) (by decide), sc2 _ (by decide : (rPI : ℕ) ≠ rT1) (by decide), sN, sPI]
      omega

set_option maxHeartbeats 4000000 in
theorem MnF_pay (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (M σ Y : ℕ)
    (hLN : L.N = n + k + 8) (hnM : n ≤ M) (hσM : σ ≤ M) (hOK : OK O owner σ)
    (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M) (hY1 : M + 3 ≤ Y) (hY2 : L.CW ≤ Y)
    (me : Fin n) (T D1 D2 : Finset (Fin n)) (th val R kap : ℚ) (h : HS)
    (h1 : h.sc rONE = 1) (h0 : h.sc rZERO = 0)
    (hn : h.sc rN = n) (hME : h.sc rME = ((me : ℕ) : ℚ)) (hTS : SetArr h aTS T)
    (hX1 : SetArr h aX1 D1) (hX2 : SetArr h aX2 D2) (hown : OwnArr h owner)
    (hTH : h.sc rTH = th) (hYLO : h.sc rYLO = val) (hKAP : h.sc rKAP = kap) (hRR : h.ar aRR me = R)
    (bth : bitSizeQ th ≤ Y) (bval : bitSizeQ val ≤ Y) (bR : bitSizeQ R ≤ Y) (bkap : bitSizeQ kap ≤ Y) :
    MnF_Sp L O paySt h (fun h' =>
      h'.out = upd h.out (n + (owner me : ℕ)) (costQ O ((owner me : ℕ)) (T ∩ G owner (owner me)) +
        (if hitQ T owner (owner me) = 1 ∧
            0 < th * hitQ D1 owner (owner me) + (1 - th) * hitQ D2 owner (owner me) then
          ((val - R) / kap) / (th * hitQ D1 owner (owner me) + (1 - th) * hitQ D2 owner (owner me))
         else 0)) ∧
      (∀ x, x ≠ rPI → x ≠ rT1 → x ≠ rT2 → x ≠ rF → x ≠ rCD → x ≠ rFL → x ≠ rXD → x ≠ rYD →
        x ≠ rPR → x ≠ rMU → x ≠ rVD → h'.sc x = h.sc x) ∧
      h'.ar = h.ar ∧ h'.olen = h.olen ∧
      h'.w ≤ h.w + 2 * ((n + 1) * (20 * (L.CW + M + 100))) + 14 * L.CW + 20 * M + 300 * Y + 1300) := by
  have hmeN : (me : ℕ) < L.N := by have := me.2; omega
  have bo := hownb me
  rw [show paySt = seqs ([.ld rPI aOWN rME, .const rT1 2, .qst rZERO rT1, .qst rONE rPI,
      forUp rF rN (seqs [.ld rT1 aTS rF, .ld rT2 aOWN rF, ifEq rT2 rPI .skip (.const rT1 0),
       .const rT2 2, .add rT2 rT2 rF, .qst rT2 rT1]),
      .const rT2 2, .add rT2 rT2 rN, .query rT2, .rld rCD rONE] ++
      ([.const rFL 0, .const rXD 0, .const rYD 0,
        forUp rF rN (seqs [.ld rT2 aOWN rF, ifEq rT2 rPI (seqs [
          .ld rT1 aTS rF, ifEq rT1 rONE (.const rFL 1) .skip,
          .ld rT1 aX1 rF, ifEq rT1 rONE (.const rXD 1) .skip,
          .ld rT1 aX2 rF, ifEq rT1 rONE (.const rYD 1) .skip]) .skip])] ++
      [.mul rT1 rTH rXD, .sub rT2 rONE rTH, .mul rT2 rT2 rYD, .add rPR rT1 rT2,
        .ld rT1 aRR rME, .sub rT1 rYLO rT1, .div rMU rT1 rKAP, .add rVD rCD rZERO,
        ifEq rFL rONE (.ite rZERO rPR (seqs [.div rT1 rMU rPR, .add rVD rVD rT1]) .skip) .skip,
        .add rT1 rN rPI, .ost rT1 rVD])) from rfl]
  apply MnF_Sp.seqs_app _ _ (by simp) (by simp)
  refine MnF_Sp.mono (MnF_pay_A L O owner M σ hLN hnM hσM hOK hownb me T h h1 h0 hn hME hTS hown) ?_
  intro hA ⟨cdA, piA, scA, arA, outA, olenA, wA⟩
  apply MnF_Sp.seqs_app _ _ (by simp) (by simp)
  have bi := hownb me
  simp only [seqs]
  apply MnF_Sp.seq; apply MnF_Sp.const (by decide)
  apply MnF_Sp.seq; apply MnF_Sp.const (by decide)
  apply MnF_Sp.seq; apply MnF_Sp.const (by decide)
  have g := fun x (a : x ≠ rPI) (b : x ≠ rT1) (c : x ≠ rT2) (d : x ≠ rF) (e : x ≠ rCD) =>
    (scA x a b c d e).trans rfl
  refine MnF_Sp.mono (MnF_pay_H L O owner M (by omega) hnM hownb (owner me) bi T D1 D2 _
    (by simp [upd]; rw [scA _ (by decide) (by decide) (by decide) (by decide) (by decide), h1])
    (by simp [upd]; rw [scA _ (by decide) (by decide) (by decide) (by decide) (by decide), hn])
    (by simp [upd, piA])
    (fun g => by simp only []; rw [arA]; exact hTS g) (fun g => by simp only []; rw [arA]; exact hX1 g)
    (fun g => by simp only []; rw [arA]; exact hX2 g) (fun g => by simp only []; rw [arA]; exact hown g)
    (by simp [upd]) (by simp [upd]) (by simp [upd])) ?_
  intro hH ⟨scH, arH, outH, olenH, flH, xdH, ydH, wH⟩
  have sc2 : ∀ x, x ≠ rPI → x ≠ rT1 → x ≠ rT2 → x ≠ rF → x ≠ rCD → x ≠ rFL → x ≠ rXD → x ≠ rYD →
      hH.sc x = h.sc x := by
    intro x a b c d e f g' i'
    rw [scH x d b c f g' i']; simp only [upd, f, g', i', if_false]; exact scA x a b c d e
  have hNi : n + (owner me : ℕ) < L.N := by have := (owner me).2; omega
  have hb01 : ∀ (S : Finset (Fin n)), bitSizeQ (hitQ S owner (owner me)) ≤ Y := by
    intro S; unfold hitQ; split_ifs <;> simp [MnF_bQ_one, MnF_bQ_zero] <;> omega
  have bcd : bitSizeQ (costQ O ((owner me : ℕ)) (T ∩ G owner (owner me))) ≤ Y := by
    obtain ⟨r, hr, hrb⟩ := hOK.cost (owner me) (T ∩ G owner (owner me))
    simp [costQ, hr]; omega
  have bn : bitSizeQ (n : ℚ) ≤ Y := by have := MnF_bQ_nat_le n; omega
  have bni : bitSizeQ ((n + (owner me : ℕ) : ℕ) : ℚ) ≤ Y := by
    rw [MnF_bQ_nat]
    have : Nat.size (n + (owner me : ℕ)) ≤ L.AW := by
      unfold Lay.AW; apply Nat.size_le_size; omega
    unfold Lay.CW at hY2; omega
  refine MnF_Sp.mono (MnF_pay_C L O n (owner me : ℕ) me Y th _ _ val R kap _ _ hNi hmeN hH
    (by rw [sc2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1])
    (by rw [sc2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h0])
    (by rw [sc2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hn])
    (by rw [scH _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [upd, piA])
    (by rw [sc2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hME])
    (by rw [sc2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hTH])
    xdH ydH
    (by rw [sc2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hYLO])
    (by rw [sc2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hKAP])
    (by rw [arH, arA]; exact hRR)
    (by rw [scH _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [upd, cdA])
    flH bth (hb01 _) (hb01 _) bval bR bkap bcd (hb01 _) bn (by have := hownb me; omega) bni) ?_
  intro hC ⟨outC, scC, arC, olenC, wC⟩
  refine ⟨?_, fun x a b c d e f g' i' j' k' l' => ?_, by rw [arC, arH, arA], by rw [olenC, olenH, olenA], ?_⟩
  · rw [outC, outH, outA]
  · rw [scC x b c j' k' l']; exact sc2 x a b c d e f g' i'
  · simp only [MnF_bQ_zero] at wH
    rw [add_mul, one_mul] at wA wH ⊢
    omega

end P47


def MBFM47_C6_marker : ℕ := 0


