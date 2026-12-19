-- Prove2me | Definitions.hex_55.hex_db.Def_MBFM47_C7
-- name    : MBFM47_C7
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T03:46:48.150486+00:00
-- url     : https://prove2.me/theorems/55dbc57a-e695-57ff-af89-9cef2958ef2f
-- title:
--   Theorem 4.7 program library (C7)
-- statement:
--   Library chunk of the verified oracle-RAM implementation of the Theorem 4.7 mechanism (Multidimensional Budget-Feasible Mechanism Design, Section 4). It contains machine-level semantics lemmas, a high-level language with a verified compiler to the oracle RAM, the parametric LP solver for $\mathrm{BFLP}$/$\mathrm{CDLP}$ (two-constraint linear programs solved with demand queries), and the correctness, work bounds, and output law of each program stage. It is consumed by the proof of `MultidimBFM.theorem_4_7_v2_poly`.
--
--   **Formalization Note** This file is a proof library (definitions together with supporting lemmas), split into chunks only to stay within the compile limit.
-- source:
--   Multidimensional Budget-Feasible Mechanism Design, Theorem 4.7 and Lemma 4.9 (polynomial-time implementation)

import Definitions.hex_fa.hex_83.Def_MBFM47_C6


set_option linter.unusedSimpArgs false

namespace P47
open SantaClausNSW.MaxMin MultidimBFM Finset

noncomputable def MnF_payF (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (T D1 D2 : Finset (Fin n))
    (th val kap : ℚ) (Rf : Fin k → ℚ) (i : Fin k) : ℚ :=
  costQ O ((i : ℕ)) (T ∩ G owner i) +
    (if hitQ T owner i = 1 ∧ 0 < th * hitQ D1 owner i + (1 - th) * hitQ D2 owner i then
      ((val - Rf i) / kap) / (th * hitQ D1 owner i + (1 - th) * hitQ D2 owner i) else 0)

theorem MnF_ex_succ {n : ℕ} (P : Fin n → Prop) (j : ℕ) (hj : j < n) :
    (∃ e : Fin n, (e : ℕ) < j + 1 ∧ P e) ↔ ((∃ e : Fin n, (e : ℕ) < j ∧ P e) ∨ P ⟨j, hj⟩) := by
  constructor
  · rintro ⟨e, he, hp⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp he with h | h
    · exact Or.inl ⟨e, h, hp⟩
    · right; have : e = ⟨j, hj⟩ := Fin.ext h
      exact this ▸ hp
  · rintro (⟨e, he, hp⟩ | hp)
    · exact ⟨e, by omega, hp⟩
    · exact ⟨⟨j, hj⟩, by simp, hp⟩

set_option maxHeartbeats 8000000 in
theorem MnF_S3_loop (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (r : Fin n → Bool)
    (M σ Y Kc : ℕ) (hLN : L.N = n + k + 8) (hnM : n ≤ M) (hσM : σ ≤ M) (hOK : OK O owner σ)
    (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M) (hY1 : M + 3 ≤ Y) (hY2 : L.CW ≤ Y)
    (hKc : 2 * ((n + 1) * (20 * (L.CW + M + 100))) + 14 * L.CW + 20 * M + 300 * Y + 1300 +
      10 * L.CW + 10 * M + 100 ≤ Kc)
    (T D1 D2 : Finset (Fin n)) (th val kap : ℚ) (Rf : Fin k → ℚ) (h : HS)
    (h1 : h.sc rONE = 1) (h0 : h.sc rZERO = 0) (hn : h.sc rN = n) (hME0 : h.sc rME = 0)
    (hTS : SetArr h aTS T) (hX1 : SetArr h aX1 D1) (hX2 : SetArr h aX2 D2) (hown : OwnArr h owner)
    (hLD : ∀ e : Fin n, h.ar aLD e = ((leader owner e : ℕ) : ℚ))
    (hOM : ∀ e : Fin n, h.ar aOM e = if r (leader owner e) then 1 else 0)
    (hTH : h.sc rTH = th) (hYLO : h.sc rYLO = val) (hKAP : h.sc rKAP = kap)
    (hRR : ∀ e : Fin n, leader owner e = e → r e = true → h.ar aRR e = Rf (owner e))
    (bth : bitSizeQ th ≤ Y) (bval : bitSizeQ val ≤ Y) (bkap : bitSizeQ kap ≤ Y)
    (bR : ∀ i, bitSizeQ (Rf i) ≤ Y) (hout0 : ∀ i : Fin k, h.out (n + i) = 0) :
    MnF_Sp L O (.loop rME rN (seqs [.ld rT1 aLD rME,
        ifEq rT1 rME (seqs [.ld rT2 aOM rME, ifEq rT2 rONE paySt .skip]) .skip,
        .add rME rME rONE])) h
      (fun h' => (∀ m < n, h'.out m = h.out m) ∧
        (∀ i : Fin k, h'.out (n + i) = if ∃ e : Fin n, leader owner e = e ∧ r e = true ∧ owner e = i
          then MnF_payF O owner T D1 D2 th val kap Rf i else 0) ∧
        h'.olen = h.olen ∧ h'.sc rN = n ∧ h'.sc rK = h.sc rK ∧ h'.w ≤ h.w + (n + 1) * Kc) := by
  apply MnF_Sp.loopUp n (by decide) (by decide)
    (fun j s => s.sc rONE = 1 ∧ s.sc rZERO = 0 ∧ s.sc rTH = th ∧ s.sc rYLO = val ∧
      s.sc rKAP = kap ∧ s.sc rK = h.sc rK ∧ s.ar = h.ar ∧ s.olen = h.olen ∧
      (∀ m < n, s.out m = h.out m) ∧
      (∀ i : Fin k, s.out (n + i) = if ∃ e : Fin n, (e : ℕ) < j ∧ leader owner e = e ∧ r e = true ∧ owner e = i
          then MnF_payF O owner T D1 D2 th val kap Rf i else 0) ∧
      s.w ≤ h.w + j * Kc)
    ⟨h1, h0, hTH, hYLO, hKAP, rfl, rfl, rfl, fun m _ => rfl, fun i => by simp [hout0 i], by simp⟩
    (by rw [hME0]) hn
  · intro j hj s hI hsj hsn
    obtain ⟨s1, s0, sth, sylo, skap, sK, sar, solen, soutL, soutR, sw⟩ := hI
    set e : Fin n := ⟨j, hj⟩ with he
    have hjN : (e : ℕ) = j := rfl
    have bj : bitSizeQ (j : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le j; omega
    have bj1 : bitSizeQ ((j : ℚ) + 1) ≤ M + 2 := by
      have := MnF_bQc ((j : ℚ) + 1) (j + 1) (by push_cast; ring); omega
    have bn : bitSizeQ (n : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le n; omega
    have bl : bitSizeQ (((leader owner e : ℕ) : ℚ)) ≤ M + 1 := by
      have := MnF_bQ_nat_le (leader owner e : ℕ); have := (leader owner e).2; omega
    have ld' : s.ar aLD j = ((leader owner e : ℕ) : ℚ) := by rw [sar]; exact hLD e
    have om' : s.ar aOM j = if r (leader owner e) then 1 else 0 := by rw [sar]; exact hOM e
    simp only [seqs]
    apply MnF_Sp.seq; apply MnF_Sp.ld j (by decide) (by decide) (by decide) (by simp [MnF_bumpW, hsj]) (by omega)
    apply MnF_Sp.seq
    refine MnF_Sp.mono (Q := fun s3 => s3.sc rME = j ∧ s3.sc rN = n ∧ s3.sc rONE = 1 ∧ s3.sc rZERO = 0 ∧
      s3.sc rTH = th ∧ s3.sc rYLO = val ∧ s3.sc rKAP = kap ∧ s3.sc rK = h.sc rK ∧ s3.ar = h.ar ∧
      s3.olen = h.olen ∧ (∀ m < n, s3.out m = h.out m) ∧
      (∀ i : Fin k, s3.out (n + i) = if ∃ e : Fin n, (e : ℕ) < j + 1 ∧ leader owner e = e ∧ r e = true ∧ owner e = i
          then MnF_payF O owner T D1 D2 th val kap Rf i else 0) ∧
      s3.w ≤ s.w + (2 * ((n + 1) * (20 * (L.CW + M + 100))) + 14 * L.CW + 20 * M + 300 * Y + 1300) +
        9 * L.CW + 8 * M + 50) ?_ ?_
    · by_cases hl : leader owner e = e
      · have hlq : ((leader owner e : ℕ) : ℚ) = (j : ℚ) := by rw [hl]
        apply MnF_Sp.ifEq_eq (by decide) (by decide) (by simp [upd, MnF_bumpW, ld', hsj, hlq])
        apply MnF_Sp.seq; apply MnF_Sp.ld j (by decide) (by decide) (by decide) (by simp [upd, MnF_bumpW, hsj]) (by omega)
        by_cases hr : r e = true
        · have om1 : s.ar aOM j = 1 := by rw [om', hl, hr]; simp
          apply MnF_Sp.ifEq_eq (by decide) (by decide) (by simp [upd, MnF_bumpW, om1, s1])
          refine MnF_Sp.mono (MnF_pay L O owner M σ Y hLN hnM hσM hOK hownb hY1 hY2 e T D1 D2 th val
            (Rf (owner e)) kap _ (by simp [upd, MnF_bumpW, s1]) (by simp [upd, MnF_bumpW, s0])
            (by simp [upd, MnF_bumpW, hsn]) (by simp [upd, MnF_bumpW, hsj, hjN])
            (fun g => by simp only [MnF_bumpW]; rw [sar]; exact hTS g)
            (fun g => by simp only [MnF_bumpW]; rw [sar]; exact hX1 g)
            (fun g => by simp only [MnF_bumpW]; rw [sar]; exact hX2 g)
            (fun g => by simp only [MnF_bumpW]; rw [sar]; exact hown g)
            (by simp [upd, MnF_bumpW, sth]) (by simp [upd, MnF_bumpW, sylo]) (by simp [upd, MnF_bumpW, skap])
            (by simp only [MnF_bumpW]; rw [sar]; exact hRR e hl hr)
            bth bval (bR _) bkap) ?_
          intro hp ⟨outp, scp, arp, olenp, wp⟩
          have g : ∀ x, x ≠ rPI → x ≠ rT1 → x ≠ rT2 → x ≠ rF → x ≠ rCD → x ≠ rFL → x ≠ rXD → x ≠ rYD →
              x ≠ rPR → x ≠ rMU → x ≠ rVD → x ≠ rT1 → x ≠ rT2 → hp.sc x = s.sc x := by
            intro x a b c d e' f g' i' j' k' l' m' n'
            rw [scp x a b c d e' f g' i' j' k' l']; simp [upd, MnF_bumpW, m', n']
          refine ⟨by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsj],
            by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsn],
            by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s1],
            by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s0],
            by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), sth],
            by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), sylo],
            by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), skap],
            by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), sK],
            by rw [arp]; exact sar, by rw [olenp]; exact solen, fun m hm => ?_, fun i => ?_, ?_⟩
          · rw [outp]; simp only [upd, MnF_bumpW]; rw [if_neg (by omega)]; exact soutL m hm
          · rw [outp]; simp only [upd, MnF_bumpW]
            by_cases hi : owner e = i
            · subst hi
              simp only [eq_self_iff_true, if_true]
              rw [if_pos (⟨e, by simp [he], hl, hr, rfl⟩ : ∃ e' : Fin n, (e' : ℕ) < j + 1 ∧
                leader owner e' = e' ∧ r e' = true ∧ owner e' = owner e)]
              rfl
            · rw [if_neg (by intro hh; apply hi; exact Fin.ext (by omega)), soutR i]
              congr 1
              apply propext
              rw [MnF_ex_succ (fun e' => leader owner e' = e' ∧ r e' = true ∧ owner e' = i) j hj]
              constructor
              · intro hh; exact Or.inl hh
              · rintro (hh | ⟨_, _, hh⟩)
                · exact hh
                · exact absurd hh hi
          · simp only [MnF_bumpW, MnF_tC, upd, hsj, hsn, ld', om1, s1, if_true, if_false,
              show (rME : ℕ) ≠ rT1 by decide, show (rME : ℕ) ≠ rT2 by decide,
              show (rONE : ℕ) ≠ rT2 by decide, show (rT1 : ℕ) ≠ rT2 by decide] at wp ⊢
            rw [hlq] at wp
            simp only [show (rONE : ℕ) ≠ rT1 by decide, if_false, MnF_bQ_one] at wp
            omega
        · have om0 : s.ar aOM j = 0 := by rw [om', hl]; simp [hr]
          apply MnF_Sp.ifEq_ne (by decide) (by decide) (by simp [upd, MnF_bumpW, om0, s1])
          intro d hd
          apply MnF_Sp.skip
          refine ⟨by simp [upd, MnF_bumpW, hsj], by simp [upd, MnF_bumpW, hsn], by simp [upd, MnF_bumpW, s1],
            by simp [upd, MnF_bumpW, s0], by simp [upd, MnF_bumpW, sth], by simp [upd, MnF_bumpW, sylo],
            by simp [upd, MnF_bumpW, skap], by simp [upd, MnF_bumpW, sK], sar, solen, soutL, fun i => ?_, ?_⟩
          · simp only [MnF_bumpW]; rw [soutR i]
            congr 1; apply propext
            rw [MnF_ex_succ (fun e' => leader owner e' = e' ∧ r e' = true ∧ owner e' = i) j hj]
            constructor
            · intro hh; exact Or.inl hh
            · rintro (hh | ⟨_, hh, _⟩)
              · exact hh
              · exact absurd hh hr
          · simp only [MnF_tC, upd, MnF_bumpW, om0, s1, if_true, if_false, hsj, hsn, ld',
              show (rONE : ℕ) ≠ rT2 by decide, show (rME : ℕ) ≠ rT1 by decide,
              show (rT1 : ℕ) ≠ rT2 by decide, show (rME : ℕ) ≠ rT2 by decide,
              show (rONE : ℕ) ≠ rT1 by decide] at hd ⊢
            try simp only [hlq, MnF_bQ_zero, MnF_bQ_one] at hd ⊢
            have : 0 ≤ (2 * ((n + 1) * (20 * (L.CW + M + 100)))) := Nat.zero_le _
            omega
      · have hlq : ((leader owner e : ℕ) : ℚ) ≠ (j : ℚ) := by
          intro hh; apply hl; exact Fin.ext (by exact_mod_cast hh)
        apply MnF_Sp.ifEq_ne (by decide) (by decide) (by simp [upd, MnF_bumpW, ld', hsj, hlq])
        intro d hd
        apply MnF_Sp.skip
        refine ⟨by simp [upd, MnF_bumpW, hsj], by simp [upd, MnF_bumpW, hsn], by simp [upd, MnF_bumpW, s1],
          by simp [upd, MnF_bumpW, s0], by simp [upd, MnF_bumpW, sth], by simp [upd, MnF_bumpW, sylo],
          by simp [upd, MnF_bumpW, skap], by simp [upd, MnF_bumpW, sK], sar, solen, soutL, fun i => ?_, ?_⟩
        · simp only [MnF_bumpW]; rw [soutR i]
          congr 1; apply propext
          rw [MnF_ex_succ (fun e' => leader owner e' = e' ∧ r e' = true ∧ owner e' = i) j hj]
          constructor
          · intro hh; exact Or.inl hh
          · rintro (hh | ⟨hh, _, _⟩)
            · exact hh
            · exact absurd hh hl
        · simp only [MnF_tC, upd, MnF_bumpW, if_true, if_false, hsj, hsn, ld',
            show (rME : ℕ) ≠ rT1 by decide] at hd ⊢
          omega
    · intro s3 ⟨m3, n3, o3, z3, t3, y3, k3, K3, a3, l3, oL3, oR3, w3⟩
      apply MnF_Sp.add (by decide) (by decide) (by decide)
      refine ⟨by simp [upd, m3, o3], by simp [upd, n3], ?_⟩
      refine ⟨by simp [upd, o3], by simp [upd, z3], by simp [upd, t3], by simp [upd, y3],
        by simp [upd, k3], by simp [upd, K3], a3, l3, oL3, oR3, ?_⟩
      show s3.w + (20 + bitSizeQ (s3.sc rME) + bitSizeQ (s3.sc rONE) + bitSizeQ (s3.sc rME + s3.sc rONE)) ≤ _
      rw [m3, o3, MnF_bQ_one, add_mul, one_mul]
      omega
  · intro s hI hsi hsb
    obtain ⟨s1, s0, sth, sylo, skap, sK, sar, solen, soutL, soutR, sw⟩ := hI
    have bn : bitSizeQ (n : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le n; omega
    refine ⟨soutL, fun i => ?_, solen, by simp [MnF_bumpW, hsb], by simp [MnF_bumpW, sK], ?_⟩
    · simp only [MnF_bumpW]; rw [soutR i]
      congr 1; apply propext
      constructor
      · rintro ⟨e, _, hh⟩; exact ⟨e, hh⟩
      · rintro ⟨e, hh⟩; exact ⟨e, e.2, hh⟩
    · simp only [MnF_bumpW, MnF_tC, hsi, hsb]
      rw [add_mul, one_mul]
      omega

set_option maxHeartbeats 2000000 in
theorem MnF_S3_out (L : Lay) (O : Oracle) {n : ℕ} (M : ℕ) (hLN : n + 8 ≤ L.N) (hnM : n ≤ M)
    (T : Finset (Fin n)) (h : HS) (h1 : h.sc rONE = 1) (hn : h.sc rN = n) (hTS : SetArr h aTS T) :
    MnF_Sp L O (forUp rE rN (seqs [.ld rT1 aTS rE, .ost rE rT1])) h
      (fun h' => (∀ x, x ≠ rE → x ≠ rT1 → h'.sc x = h.sc x) ∧ h'.ar = h.ar ∧ h'.olen = h.olen ∧
        (∀ e : Fin n, h'.out e = if e ∈ T then 1 else 0) ∧ (∀ m, n ≤ m → h'.out m = h.out m) ∧
        h'.w ≤ h.w + (n + 1) * (20 * (L.CW + M + 100))) := by
  apply MnF_Sp.forUp n (by decide) (by decide) (by decide) (by decide) hn h1
    (fun j h' => (∀ x, x ≠ rE → x ≠ rT1 → h'.sc x = h.sc x) ∧ h'.ar = h.ar ∧ h'.olen = h.olen ∧
        (∀ e : Fin n, (e : ℕ) < j → h'.out e = if e ∈ T then 1 else 0) ∧
        (∀ m, j ≤ m → h'.out m = h.out m) ∧ h'.w ≤ h.w + 21 + j * (20 * (L.CW + M + 100)))
  · refine ⟨fun x hx _ => by simp [upd, hx], rfl, rfl, fun e he => absurd he (by omega),
      fun m _ => rfl, by simp [MnF_bQ_zero]⟩
  · intro j hj h' hI hj' hN' h1'
    obtain ⟨hsc, har, holen, hlo, hhi, hw⟩ := hI
    have bj : bitSizeQ (j : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le j; omega
    have bj1 : bitSizeQ ((j : ℚ) + 1) ≤ M + 2 := by
      have := MnF_bQc ((j : ℚ) + 1) (j + 1) (by push_cast; ring); omega
    have bn : bitSizeQ (n : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le n; omega
    have ts : h'.ar aTS j = if (⟨j, hj⟩ : Fin n) ∈ T then 1 else 0 := by rw [har]; exact hTS ⟨j, hj⟩
    have bt : bitSizeQ (h'.ar aTS j) ≤ 2 := by rw [ts]; split_ifs <;> simp [MnF_bQ_one, MnF_bQ_zero]
    simp only [seqs]
    apply MnF_Sp.seq; apply MnF_Sp.ld j (by decide) (by decide) (by decide) (by simp [MnF_bumpW, hj']) (by omega)
    apply MnF_Sp.ost j (by decide) (by decide) (by simp [upd, MnF_bumpW, hj']) (by omega)
    refine ⟨by simp [upd, MnF_bumpW, hj'], by simp [upd, MnF_bumpW, hN'], by simp [upd, MnF_bumpW, h1'], ?_⟩
    refine ⟨fun x a b => ?_, har, holen, fun e he => ?_, fun m hm => ?_, ?_⟩
    · simp only [upd, a, b, if_false]; exact hsc x a b
    · simp only [upd]
      by_cases hej : (e : ℕ) = j
      · rw [if_pos hej]; simp only [if_true]
        have : e = ⟨j, hj⟩ := Fin.ext hej
        simp only [MnF_bumpW]; rw [ts, this]
      · rw [if_neg hej]; exact hlo e (by omega)
    · simp only [upd]; rw [if_neg (by omega)]; exact hhi m (by omega)
    · show h'.w + (L.CW + bitSizeQ (h'.sc rE) + bitSizeQ (h'.sc rN)) + (L.CW + bitSizeQ (h'.ar aTS j)) +
        (L.CW + bitSizeQ (h'.ar aTS j)) + (20 + bitSizeQ (j : ℚ) + 2 + bitSizeQ ((j : ℚ) + 1)) ≤ _
      rw [hj', hN', add_mul, one_mul]
      omega
  · intro h' hI hi hb h1'
    obtain ⟨hsc, har, holen, hlo, hhi, hw⟩ := hI
    have bn : bitSizeQ (n : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le n; omega
    refine ⟨fun x a b => by simp [MnF_bumpW, hsc x a b], har, holen, fun e => hlo e e.2, hhi, ?_⟩
    show h'.w + (L.CW + bitSizeQ (h'.sc rE) + bitSizeQ (h'.sc rN)) ≤ _
    rw [hi, hb, add_mul, one_mul]
    omega

theorem MnF_outr_lo {n k : ℕ} (S : Finset (Fin n)) (f : Fin k → ℚ) (e : Fin n) :
    (encSet S ++ List.ofFn f).getD e 0 = if e ∈ S then 1 else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [encSet])]
  simp [encSet]

theorem MnF_outr_hi {n k : ℕ} (S : Finset (Fin n)) (f : Fin k → ℚ) (i : Fin k) :
    (encSet S ++ List.ofFn f).getD (n + i) 0 = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [encSet])]
  simp [encSet]

theorem MnF_payr_eq (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (B : ℚ) (r : Fin n → Bool) (t : ℤ)
    (hV : 0 < V1r O owner B (splitOf owner r)) (i : Fin k) :
    (if ∃ e : Fin n, leader owner e = e ∧ r e = true ∧ owner e = i then
      MnF_payF O owner (Tr O owner B (splitOf owner r) t) (mainr O owner B (splitOf owner r)).D1
        (mainr O owner B (splitOf owner r)).D2 (mainr O owner B (splitOf owner r)).th
        (mainr O owner B (splitOf owner r)).val (kapr O owner B (splitOf owner r))
        (Rr O owner B (splitOf owner r)) i else 0) = payr O owner B (splitOf owner r) t i := by
  have hiff : (∃ e : Fin n, leader owner e = e ∧ r e = true ∧ owner e = i) ↔
      (0 < V1r O owner B (splitOf owner r) ∧ splitOf owner r i = true ∧ ∃ e, owner e = i) := by
    constructor
    · rintro ⟨e, hl, hr, ho⟩
      refine ⟨hV, ?_, ⟨e, ho⟩⟩
      rw [← ho, MnF_split_leader, hl, hr]
    · rintro ⟨_, hs, e, ho⟩
      refine ⟨leader owner e, ?_, ?_, by rw [MnF_leader_owner owner e, ho]⟩
      · exact MnF_leader_congr owner _ e (MnF_leader_owner owner e)
      · rw [← hs, ← ho, MnF_split_leader]
  unfold payr
  by_cases hex : ∃ e : Fin n, leader owner e = e ∧ r e = true ∧ owner e = i
  · rw [if_pos hex, if_pos (hiff.mp hex)]
    unfold MnF_payF Pr sr
    have hh : hitQ (Tr O owner B (splitOf owner r) t) owner i = 1 ↔
        (Tr O owner B (splitOf owner r) t ∩ G owner i).Nonempty := by
      unfold hitQ; split_ifs with hn <;> simp [hn]
    congr 1
    exact if_congr (and_congr hh Iff.rfl) rfl rfl
  · rw [if_neg hex, if_neg (mt hiff.mpr hex)]

theorem MnF_polyS3 (M n CW : ℕ) (hn : n ≤ M) (hCW : CW ≤ 100 * M + 1000) :
    (2 * ((n + 1) * (20 * (CW + M + 100))) + 14 * CW + 20 * M + 300 * (M + 1000) ^ 5 + 1300 +
      10 * CW + 10 * M + 100 ≤ 400 * (M + 1000) ^ 5) ∧
    (20 * CW + 10 * M + 500 + 10 * (M + 1000) ^ 3 + 3 * (M + 1000) ^ 5 +
      (n + 1) * (20 * (CW + M + 100)) + (n + 1) * (400 * (M + 1000) ^ 5) ≤ (M + 1000) ^ 10) ∧
    M + 3 ≤ (M + 1000) ^ 5 ∧ CW ≤ (M + 1000) ^ 5 ∧ 2 * (M + 1000) ^ 3 ≤ (M + 1000) ^ 5 := by
  obtain ⟨X, hX⟩ : ∃ X, X = M + 1000 := ⟨_, rfl⟩
  have hX1 : 1000 ≤ X := by rw [hX]; exact Nat.le_add_left _ _
  have hnX : n + 1 ≤ X := by rw [hX]; exact Nat.add_le_add hn (by norm_num)
  have hMX : M + 1000 ≤ X := le_of_eq hX.symm
  have pA := MnF_polyA M n CW hn hCW
  rw [← hX] at pA ⊢
  have hX4 : 10000 ≤ X ^ 4 := le_trans (by norm_num : 10000 ≤ 1000 ^ 4) (Nat.pow_le_pow_left hX1 4)
  have hX5 : 10000 * X ≤ X ^ 5 := by
    calc 10000 * X ≤ X ^ 4 * X := Nat.mul_le_mul_right _ hX4
      _ = X ^ 5 := by ring
  have hX2 : 4 ≤ X ^ 2 := le_trans (by norm_num : 4 ≤ 1000 ^ 2) (Nat.pow_le_pow_left hX1 2)
  have hX3 : 4 ≤ X ^ 3 := le_trans (by norm_num : 4 ≤ 1000 ^ 3) (Nat.pow_le_pow_left hX1 3)
  have h35 : 2 * X ^ 3 ≤ X ^ 5 := by
    calc 2 * X ^ 3 ≤ X ^ 2 * X ^ 3 := Nat.mul_le_mul_right _ (le_trans (by norm_num) hX2)
      _ = X ^ 5 := by ring
  have hC : (n + 1) * (20 * (CW + M + 100)) ≤ (n + 12) * (20 * (CW + M + 100)) :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_left (by norm_num) n)
  have h6 : (n + 1) * (400 * X ^ 5) ≤ X ^ 7 := by
    calc (n + 1) * (400 * X ^ 5) ≤ X * (400 * X ^ 5) := Nat.mul_le_mul_right _ hnX
      _ = 400 * X ^ 6 := by ring
      _ ≤ X * X ^ 6 := Nat.mul_le_mul_right _ (le_trans (by norm_num) hX1)
      _ = X ^ 7 := by ring
  have h57 : 4 * X ^ 5 ≤ X ^ 7 := by
    calc 4 * X ^ 5 ≤ X ^ 2 * X ^ 5 := Nat.mul_le_mul_right _ hX2
      _ = X ^ 7 := by ring
  have h710 : 4 * X ^ 7 ≤ X ^ 10 := by
    calc 4 * X ^ 7 ≤ X ^ 3 * X ^ 7 := Nat.mul_le_mul_right _ hX3
      _ = X ^ 10 := by ring
  clear hX4 hX2 hX3
  generalize X ^ 10 = A10 at *
  generalize X ^ 7 = A7 at *
  generalize X ^ 5 = A5 at *
  generalize X ^ 3 = A3 at *
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

set_option maxHeartbeats 16000000 in
theorem S3_spec (L : Lay) {n k : ℕ} (hk : 0 < k) (owner : Fin n → Fin k)
    (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (c : Profile n k)
    (hc : ∀ i, IsCostFn owner i (c i)) (σ : ℕ) (hrat : IsRatInstance σ v c) (O : Oracle)
    (hO : IsInstanceOracle owner v c O) (B : ℚ) (hB : 0 < B) (r : Fin n → Bool) (h : HS)
    (hpost : S2Post L O owner B r h) (t : ℤ) (ht : h.sc 31 = (t : ℚ))
    (htr : 0 ≤ t ∧ t < ((distr O owner B (splitOf owner r)).length : ℤ))
    (hLN : L.N = n + k + 8) (M : ℕ) (hnM : n ≤ M) (hσM : σ ≤ M) (hCW : L.CW ≤ 100 * M + 1000)
    (hBb : bitSizeQ B ≤ M) (hkb : bitSizeQ (k : ℚ) ≤ M) :
    ∃ h', Runs L O S3 h h' ∧
      (∀ j < n + k, h'.out j = (outr O owner B (splitOf owner r) t).getD j 0) ∧
      h'.olen = ((n + k : ℕ) : ℚ) ∧ h'.w ≤ h.w + (M + 1000) ^ 10 := by
  have hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M := fun e => by
    have hkb' := hkb
    rw [MnF_bQ_nat]; rw [MnF_bQ_nat] at hkb'; have := Nat.size_le_size (owner e).2.le; omega
  obtain ⟨hctx, hK, hBr, hown, hLD, hOM, hSV0, hKAP, hpos, hDN, hqb, hout, holen⟩ := hpost
  obtain ⟨hn, h1, h0, hN⟩ := hctx
  have hOK := OK_of_correct owner v c σ hrat O hO
  obtain ⟨hV0, bV⟩ := MnF_V1_bits owner v hv c hc σ hrat O hO B hB M hnM hσM hBb (splitOf owner r)
  obtain ⟨_, hlen⟩ := MnF_distr_bits owner v hv c hc σ hrat O hO B hB M hnM hσM hBb r
  obtain ⟨pKc, pTot, pY1, pY2, p35⟩ := MnF_polyS3 M n L.CW hnM hCW
  have ht01 : t = 0 ∨ t = 1 := by omega
  have bt : bitSizeQ (t : ℚ) ≤ 2 := by
    rcases ht01 with h' | h' <;> subst h' <;> simp [MnF_bQ_zero, MnF_bQ_one]
  have bnk := MnF_bk_CW L hLN
  set ω := splitOf owner r with hω
  set V := V1r O owner B ω with hVdef
  set TT := Tr O owner B ω t with hTT
  suffices H : MnF_Sp L O S3 h (fun h' => (∀ j < n + k, h'.out j = (outr O owner B ω t).getD j 0) ∧
      h'.olen = ((n + k : ℕ) : ℚ) ∧ h'.w ≤ h.w + (M + 1000) ^ 10) by
    obtain ⟨h', r', p, q, w⟩ := H; exact ⟨h', r', p, q, w⟩
  simp only [S3, seqs]
  apply MnF_Sp.seq; apply MnF_Sp.const (by decide)
  apply MnF_Sp.seq; apply MnF_Sp.ld 0 (by decide) (by decide) (by decide) (by simp [upd]) (by omega)
  apply MnF_Sp.seq
  refine MnF_Sp.mono (Q := fun s => SetArr s aTS TT ∧ (∀ x, x ≠ rE → x ≠ rT1 → x ≠ rT2 → s.sc x = h.sc x) ∧
      (∀ o, o ≠ aTS → s.ar o = h.ar o) ∧ s.out = h.out ∧ s.olen = h.olen ∧
      s.w ≤ h.w + 3 * L.CW + 3 * (M + 1000) ^ 3 + 50) ?_ ?_
  · by_cases hVp : 0 < V
    · apply MnF_Sp.ite_t (by decide) (by decide) (by simp [upd, h0, hSV0, hVp])
      obtain ⟨_, _, hX1D, hX2D, _⟩ := hpos hVp
      by_cases ht0 : t = 0
      · apply MnF_Sp.ite_t (by decide) (by decide) (by simp [testW, upd, ht, ht0, h1])
        refine MnF_Sp.mono (MnF_Sp.ofEx (copyArr_spec L O _ ⟨by simp [testW, upd, hn], by simp [testW, upd, h1],
          by simp [testW, upd, h0], hN⟩ aX1 aTS (by decide) (by decide) _ (by exact fun g => hX1D g)
          M hnM hCW)) ?_
        intro s ⟨hS, ⟨fsc, far, fout, folen⟩, _, _, hw⟩
        have eTT : TT = (mainr O owner B ω).D1 := by rw [hTT]; unfold Tr; rw [if_pos hVp, if_pos ht0]
        refine ⟨eTT ▸ hS, fun x a b c => ?_, fun o ho => ?_, fout, folen, ?_⟩
        · rw [fsc x (by simp [a, b])]; simp [testW, upd, b, c]
        · rw [far o (by simp [ho])]; rfl
        · simp only [testW, upd, if_true, if_false, ht, h1, h0, hSV0, MnF_bQ_zero, MnF_bQ_one,
            show (rZERO : ℕ) ≠ rT1 by decide, show (rZERO : ℕ) ≠ rT2 by decide,
            show (rONE : ℕ) ≠ rT1 by decide, show (rONE : ℕ) ≠ rT2 by decide,
            show (31 : ℕ) ≠ rT1 by decide, show (31 : ℕ) ≠ rT2 by decide] at hw
          omega
      · apply MnF_Sp.ite_f (by decide) (by decide) (by
          simp only [testW, upd, ht, h1, show (31 : ℕ) ≠ rT1 by decide, show (31 : ℕ) ≠ rT2 by decide,
            show (rONE : ℕ) ≠ rT1 by decide, show (rONE : ℕ) ≠ rT2 by decide, if_false]
          have : (1 : ℤ) ≤ t := by omega
          exact_mod_cast not_lt.mpr this)
        refine MnF_Sp.mono (MnF_Sp.ofEx (copyArr_spec L O _ ⟨by simp [testW, upd, hn], by simp [testW, upd, h1],
          by simp [testW, upd, h0], hN⟩ aX2 aTS (by decide) (by decide) _ (by exact fun g => hX2D g)
          M hnM hCW)) ?_
        intro s ⟨hS, ⟨fsc, far, fout, folen⟩, _, _, hw⟩
        have eTT : TT = (mainr O owner B ω).D2 := by rw [hTT]; unfold Tr; rw [if_pos hVp, if_neg ht0]
        refine ⟨eTT ▸ hS, fun x a b c => ?_, fun o ho => ?_, fout, folen, ?_⟩
        · rw [fsc x (by simp [a, b])]; simp [testW, upd, b, c]
        · rw [far o (by simp [ho])]; rfl
        · simp only [testW, upd, if_true, if_false, ht, h1, h0, hSV0, MnF_bQ_zero, MnF_bQ_one,
            show (rZERO : ℕ) ≠ rT1 by decide, show (rZERO : ℕ) ≠ rT2 by decide,
            show (rONE : ℕ) ≠ rT1 by decide, show (rONE : ℕ) ≠ rT2 by decide,
            show (31 : ℕ) ≠ rT1 by decide, show (31 : ℕ) ≠ rT2 by decide] at hw
          omega
    · apply MnF_Sp.ite_f (by decide) (by decide) (by simp [upd, h0, hSV0, hVp])
      refine MnF_Sp.mono (MnF_Sp.ofEx (zeroArr_spec L O _ ⟨by simp [testW, upd, hn], by simp [testW, upd, h1],
          by simp [testW, upd, h0], hN⟩ aTS (by decide) M hnM hCW)) ?_
      intro s ⟨hS, ⟨fsc, far, fout, folen⟩, _, _, hw⟩
      have eTT : TT = ∅ := by rw [hTT]; unfold Tr; rw [if_neg hVp]
      refine ⟨eTT ▸ hS, fun x a b c => ?_, fun o ho => ?_, fout, folen, ?_⟩
      · rw [fsc x (by simp [a])]; simp [testW, upd, b, c]
      · rw [far o (by simp [ho])]; rfl
      · simp only [testW, upd, if_true, if_false, h0, hSV0, MnF_bQ_zero,
          show (rZERO : ℕ) ≠ rT1 by decide, show (rZERO : ℕ) ≠ rT2 by decide] at hw
        omega
  intro s1 ⟨ts1, sc1, ar1, out1, olen1, w1⟩
  apply MnF_Sp.seq
  refine MnF_Sp.mono (MnF_S3_out L O M (by omega) hnM TT s1
    (by rw [sc1 _ (by decide) (by decide) (by decide), h1])
    (by rw [sc1 _ (by decide) (by decide) (by decide), hn]) ts1) ?_
  intro s2 ⟨sc2, ar2, olen2, outL2, outH2, w2⟩
  have g2 : ∀ x, x ≠ rE → x ≠ rT1 → x ≠ rT2 → s2.sc x = h.sc x := fun x a b c => by
    rw [sc2 x a b, sc1 x a b c]
  have a2 : ∀ o, o ≠ aTS → s2.ar o = h.ar o := fun o ho => by rw [ar2, ar1 o ho]
  apply MnF_Sp.seq; apply MnF_Sp.const (by decide)
  apply MnF_Sp.seq; apply MnF_Sp.ld 0 (by decide) (by decide) (by decide) (by simp [upd]) (by omega)
  have sv0 : s2.ar aSV 0 = V := by rw [a2 _ (by decide)]; exact hSV0
  apply MnF_Sp.seq
  refine MnF_Sp.mono (Q := fun s3 => (∀ j < n + k, s3.out j = (outr O owner B ω t).getD j 0) ∧
      s3.sc rN = n ∧ s3.sc rK = k ∧ s3.olen = h.olen ∧
      s3.w ≤ s2.w + 7 * L.CW + 3 * (M + 1000) ^ 3 + 2 * (M + 1000) ^ 5 + 200 + (n + 1) * (400 * (M + 1000) ^ 5)) ?_ ?_
  · by_cases hVp : 0 < V
    · apply MnF_Sp.ite_t (by decide) (by decide) (by
        simp only [upd, sv0, show (rZERO : ℕ) ≠ rT1 by decide, show (rZERO : ℕ) ≠ rT2 by decide, if_false]
        rw [g2 _ (by decide) (by decide) (by decide), h0]; exact hVp)
      obtain ⟨sv1, sv2, hX1D, hX2D, hRRD⟩ := hpos hVp
      obtain ⟨_, hkap0, _, bkap⟩ := MnF_CD_hyps owner v hv c hc σ hrat O hO B hB M hnM hσM hBb ω hVp
      obtain ⟨bval, bth⟩ := MnF_CD_bits owner v hv c hc σ hrat O hO B hB M hnM hσM hBb ω hVp (U2 owner ω)
      have bR : ∀ i : Fin k, bitSizeQ (Rr O owner B ω i) ≤ (M + 1000) ^ 5 := fun i =>
        (MnF_CD_bits owner v hv c hc σ hrat O hO B hB M hnM hσM hBb ω hVp (U2 owner ω \ G owner i)).1
      have s1v : s2.ar aSV 1 = (mainr O owner B ω).val := by rw [a2 _ (by decide)]; exact sv1
      have s2v : s2.ar aSV 2 = (mainr O owner B ω).th := by rw [a2 _ (by decide)]; exact sv2
      apply MnF_Sp.seq; apply MnF_Sp.const (by decide)
      apply MnF_Sp.seq; apply MnF_Sp.ld 1 (by decide) (by decide) (by decide) (by simp [testW, upd]) (by omega)
      apply MnF_Sp.seq; apply MnF_Sp.const (by decide)
      apply MnF_Sp.seq; apply MnF_Sp.ld 2 (by decide) (by decide) (by decide) (by simp [testW, upd]) (by omega)
      apply MnF_Sp.seq; apply MnF_Sp.const (by decide)
      refine MnF_Sp.mono (MnF_S3_loop L O owner r M σ ((M + 1000) ^ 5) (400 * (M + 1000) ^ 5) hLN hnM hσM hOK hownb
        pY1 pY2 pKc TT (mainr O owner B ω).D1 (mainr O owner B ω).D2 (mainr O owner B ω).th
        (mainr O owner B ω).val (kapr O owner B ω) (Rr O owner B ω) _
        (by simp [testW, upd]; rw [g2 _ (by decide) (by decide) (by decide), h1])
        (by simp [testW, upd]; rw [g2 _ (by decide) (by decide) (by decide), h0])
        (by simp [testW, upd]; rw [g2 _ (by decide) (by decide) (by decide), hn])
        (by simp [testW, upd])
        (by exact fun g => by show s2.ar aTS g = _; rw [ar2]; exact ts1 g)
        (by exact fun g => by show s2.ar aX1 g = _; rw [a2 _ (by decide)]; exact hX1D g)
        (by exact fun g => by show s2.ar aX2 g = _; rw [a2 _ (by decide)]; exact hX2D g)
        (by exact fun g => by show s2.ar aOWN g = _; rw [a2 _ (by decide)]; exact hown g)
        (by exact fun g => by show s2.ar aLD g = _; rw [a2 _ (by decide)]; exact hLD g)
        (by exact fun g => by show s2.ar aOM g = _; rw [a2 _ (by decide)]; exact hOM g)
        (by simp [testW, upd, s2v])
        (by simp [testW, upd, s1v])
        (by simp [testW, upd]; rw [g2 _ (by decide) (by decide) (by decide), hKAP])
        (by exact fun e hl hr => by show s2.ar aRR e = _; rw [a2 _ (by decide)]; exact hRRD e hl hr)
        bth bval (by omega) bR
        (by exact fun i => by show s2.out (n + i) = 0; rw [outH2 _ (by omega), out1, hout])) ?_
      intro s4 ⟨oL, oR, ol4, n4, k4, w4⟩
      refine ⟨fun j hj => ?_, n4, ?_, ?_, ?_⟩
      · by_cases hjn : j < n
        · rw [oL j hjn]
          simp only [testW, upd]
          have := outL2 ⟨j, hjn⟩
          simp only at this
          rw [this, outr]
          exact (MnF_outr_lo TT (payr O owner B ω t) ⟨j, hjn⟩).symm
        · obtain ⟨i, rfl⟩ : ∃ i : Fin k, j = n + i := ⟨⟨j - n, by omega⟩, by simp; omega⟩
          rw [oR i, outr, MnF_outr_hi, hTT]
          exact MnF_payr_eq O owner B r t hVp i
      · rw [k4]; simp [testW, upd]; rw [g2 _ (by decide) (by decide) (by decide), hK]
      · rw [ol4]; simp only [testW]; rw [olen2, olen1]
      · simp only [testW, upd, if_true, if_false, sv0, s1v, s2v, MnF_bQ_zero, MnF_bQ_one, MnF_bQ_two,
          show (rZERO : ℕ) ≠ rT1 by decide, show (rZERO : ℕ) ≠ rT2 by decide,
          show (rMT : ℕ) ≠ rYLO by decide, show (rMT : ℕ) ≠ rTH by decide,
          show (rYLO : ℕ) ≠ rMT by decide] at w4 ⊢
        rw [g2 _ (by decide) (by decide) (by decide), h0, MnF_bQ_zero] at w4
        have bval' : bitSizeQ (mainr O owner B ω).val ≤ (M + 1000) ^ 5 := bval
        have bth' : bitSizeQ (mainr O owner B ω).th ≤ (M + 1000) ^ 5 := bth
        omega
    · apply MnF_Sp.ite_f (by decide) (by decide) (by
        simp only [upd, sv0, show (rZERO : ℕ) ≠ rT1 by decide, show (rZERO : ℕ) ≠ rT2 by decide, if_false]
        rw [g2 _ (by decide) (by decide) (by decide), h0]; exact hVp)
      apply MnF_Sp.skip
      have eTT : TT = ∅ := by rw [hTT]; unfold Tr; rw [if_neg hVp]
      refine ⟨fun j hj => ?_, by simp [testW, upd]; rw [g2 _ (by decide) (by decide) (by decide), hn],
        by simp [testW, upd]; rw [g2 _ (by decide) (by decide) (by decide), hK], by simp only [testW]; rw [olen2, olen1], ?_⟩
      · by_cases hjn : j < n
        · simp only [testW, upd]
          have := outL2 ⟨j, hjn⟩
          simp only at this
          rw [this, outr]
          exact (MnF_outr_lo TT (payr O owner B ω t) ⟨j, hjn⟩).symm
        · obtain ⟨i, rfl⟩ : ∃ i : Fin k, j = n + i := ⟨⟨j - n, by omega⟩, by simp; omega⟩
          simp only [testW]
          rw [outH2 _ (by omega), out1, hout, outr, MnF_outr_hi]
          unfold payr; rw [if_neg (by rintro ⟨hh, _⟩; exact hVp hh)]
      · simp only [testW, upd, if_true, if_false, sv0, MnF_bQ_zero,
          show (rZERO : ℕ) ≠ rT1 by decide, show (rZERO : ℕ) ≠ rT2 by decide]
        rw [g2 _ (by decide) (by decide) (by decide), h0, MnF_bQ_zero]
        omega
  intro s3 ⟨o3, n3, k3, ol3, w3⟩
  apply MnF_Sp.seq; apply MnF_Sp.add (by decide) (by decide) (by decide)
  apply MnF_Sp.olen (by decide)
  refine ⟨fun j hj => o3 j hj, by simp [upd, n3, k3], ?_⟩
  simp only [upd, if_true, n3, k3]
  have e1 : ((n : ℚ) + (k : ℚ)) = (((n + k : ℕ)) : ℚ) := by push_cast; ring
  rw [e1]
  have bn : bitSizeQ (n : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le n; omega
  omega

end P47


def MBFM47_C7_marker : ℕ := 0


