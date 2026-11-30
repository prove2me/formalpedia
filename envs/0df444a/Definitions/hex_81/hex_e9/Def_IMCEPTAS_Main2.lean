-- Prove2me | Definitions.hex_81.hex_e9.Def_IMCEPTAS_Main2
-- name    : IMCEPTAS_Main2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:11:12.694763+00:00
-- url     : https://prove2.me/theorems/81e902a1-9e70-412e-ae7f-1e7955b346f0
-- title:
--   EPTAS for interval Max-Cut: assembly of Theorem 1.1 from the specifications
-- statement:
--   The assembly of Theorem 1.1 from the procedure specifications.
--
--   1. The Max-Cut main procedure picks the best root entry, reconstructs consistent choices, and writes the chosen set; its output $X$ satisfies $\mathrm{cut}_G(X) \ge (1-\varepsilon)\,\mathrm{mc}(G)$.
--   2. The Max-Bisection main procedure picks the best eligible root entry, reconstructs, and writes the adjusted set $X$ with $|X| = \lfloor n/2 \rfloor$ and $\mathrm{cut}_G(X) \ge (1-\varepsilon)\,\mathrm{mb}(G)$.
--   3. Time and space are at most $2^{27}\,\omega^{\Lambda}(\Lambda+1)^2(b+1)^2 (n+1)^2 \le 2^{C\varepsilon^{-2}\log^3(2/\varepsilon)}(n+1)^2$, and the word size $(n+q+2)^c\lceil 2^{c\varepsilon^{-2}\log^3(2/\varepsilon)}\rceil$ suffices for all values.
--
--   The final statement `main_abstract` derives the full statement of Theorem 1.1 for any two programs that satisfy all procedure specifications.
-- source:
--   Ahmadzadeh, Alimi: An EPTAS for Max-Cut on Interval Graphs (STOC 2027 submission #636), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/636.pdf, Sections 4-5 and Theorem 1.1

import Definitions.hex_66.hex_27.Def_IMCEPTAS_Main1

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl

open IntervalMaxCutEPTAS.Scheme Light Classical

variable {n : ℕ}

noncomputable def Tback (n p q : ℕ) : ℕ :=
  (5 + 2 + 100 * (n + 1) ^ 2) + ((6 + 2 + costDP n (bOf p q) (gam p q)) +
    (6 + 2 + 1000 * (n + 1) ^ 2 + 2))

theorem inputAt_encode (J : Rep ℤ n) (p q : ℕ) : InputAt (memOf (encode J p q)) J p q := by
  refine ⟨by simp [memOf, encode], by simp [memOf, encode], by simp [memOf, encode], ?_, ?_⟩
  · intro v
    simp only [memOf, encode, List.getD_eq_getElem?_getD]
    rw [List.append_assoc, List.getElem?_append_right (by simp)]
    rw [List.getElem?_append_left (by simp <;> omega)]
    simp
  · intro v
    simp only [memOf, encode, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp <;> omega)]
    have e : 3 + n + (v : ℕ) - (n + 1 + 1 + 1) = v := by omega
    simp [e]

set_option maxHeartbeats 1000000 in
theorem body_cut (P : Program) (hB : SpecB P) (hM : SpecM P) (hRank : SpecRank P)
    (hDeg : SpecDeg P) (hVert : SpecVert P) (hShift : SpecShift P) (hRound : SpecRound P)
    (hCells : SpecCells P) (hAnchor : SpecAnchor P) (hGroups : SpecGroups P) (hW : SpecW P)
    (hDP : SpecDP P) (hArg : SpecArgmax P) (hRec : SpecRecon P) (hOut : SpecOutCut P)
    (lim : Limits) (d p q : ℕ) (hp : 0 < p) (hpq : p < q) (J : Rep ℤ n) (σ : State)
    (hin : InputAt σ.mem J p q)
    (hsp : tbl0 n (8 * bigM n) (bOf p q) + tableTotal (S0 J p q) (gam p q) ≤ lim.space)
    (hword : ((2 ^ 20 * (n + q + 2) ^ 4 + 4 * lim.space : ℕ) : ℤ) ≤ lim.word)
    (hdepth : d + 1 + 4 * n + 64 ≤ lim.depth) :
    Ends lim P d mainCut σ (Tfront n p q + Tback n p q) (fun σ' => ∃ (y : Fin n → ℕ) (ts : ℕ → ℕ),
      Consist (S0 J p q) (gam p q) y ts ∧
      (∀ t' ≤ W (S0 J p q) 1, F (S0 J p q) (gam p q) 1 (fun _ => 0) t' ≤
        F (S0 J p q) (gam p q) 1 (fun _ => 0) (ts 1)) ∧
      σ'.loc 0 = (vb n 25 : ℤ) ∧ ArrF σ'.mem (vb n 25) (fun v => bit (v ∈ chosenSet (S0 J p q) y))) := by
  have hbp := bOf_props p q hp hpq
  have hθ := theta_props (rhoJ J) (bOf p q) (by omega)
  have hγ := gam_pos p q hp hpq
  have hdpf := dpFacts (S0 J p q) (by simp [S0]; omega) hθ.1 (gam p q) hγ.1 hγ.2
  have hok : Ok lim n (8 * bigM n) (bOf p q) p q (d + 1) :=
    ⟨rfl, hword, le_trans (Nat.le_add_right _ _) hsp, by omega, by omega, hbp.2.1, hp, hpq⟩
  obtain ⟨bA, hPA, sA⟩ := hArg
  obtain ⟨bR, hPR, sR⟩ := hRec
  obtain ⟨bO, hPO, sO⟩ := hOut
  unfold mainCut Tback
  refine Ends.seq' (Ends.mono (front_ok P hB hM hRank hDeg hVert hShift hRound hCells hAnchor
    hGroups hW hDP lim d p q hp hpq J σ hin hsp hword hdepth) le_rfl ?_)
  rintro σ1 ⟨hstd, SM, TM⟩

  refine Ends.callG (100 * (n + 1) ^ 2) _ stdE_safe hPA (by omega) (le_refl _)
    (by rw [hstd.args]; exact sA lim (d + 1) n _ _ p q (S0 J p q) σ1.mem hok rfl hθ.1 hsp SM TM) ?_
  rintro l2 m2 ⟨t, ht0, htW, htF, htmax, hm2⟩ h2a h2o
  have hstd2 := hstd.upd' (m := m2.mem) (by norm_num) h2o
  rw [hm2] at hstd2 ⊢
  have h28 : (⟨l2, σ1.mem⟩ : State).loc 8 = (t : ℤ) := by simp only; rw [h2a, ht0]

  refine Ends.callG (costDP n (bOf p q) (gam p q)) _ (stdE1_safe 8) hPR (by omega) (le_refl _)
    (by rw [hstd2.args1 8 _ h28]
        exact sR lim (d + 1) n _ _ p q (S0 J p q) σ1.mem t hok rfl hθ.1 hdpf hsp SM TM htW htF) ?_
  rintro l3 m3 ⟨y, ts, hts, hcons, Y, F3⟩ h3a h3o
  have hstd3 := hstd2.upd' (m := m3.mem) (by norm_num) h3o
  have SM3 := SM.frame F3 (by simp [vb, cb, upB]; omega)

  refine Ends.callG (100 * (n + 1) ^ 2) 2 stdE_safe hPO (by omega) (by rw [stdE_cost]; omega)
    (by rw [hstd3.args]; exact sO lim (d + 1) n _ _ p q (S0 J p q) m3.mem y hok rfl hθ.1 SM3 Y) ?_
  rintro l4 m4 ⟨h40, OUT, F4⟩ h4a h4o
  refine Ends.setL (by simp) (by simp) ?_
  refine ⟨y, ts, hcons, by rw [hts]; exact htmax, ?_, OUT⟩
  simp [h4a, h40]

set_option maxHeartbeats 1000000 in
theorem body_bis (P : Program) (hB : SpecB P) (hM : SpecM P) (hRank : SpecRank P)
    (hDeg : SpecDeg P) (hVert : SpecVert P) (hShift : SpecShift P) (hRound : SpecRound P)
    (hCells : SpecCells P) (hAnchor : SpecAnchor P) (hGroups : SpecGroups P) (hW : SpecW P)
    (hDP : SpecDP P) (hArg : SpecArgBis P) (hRec : SpecRecon P) (hOut : SpecBisOut P)
    (lim : Limits) (d p q : ℕ) (hp : 0 < p) (hpq : p < q) (J : Rep ℤ n) (σ : State)
    (hin : InputAt σ.mem J p q)
    (hsp : tbl0 n (8 * bigM n) (bOf p q) + tableTotal (S0 J p q) (gam p q) ≤ lim.space)
    (hword : ((2 ^ 20 * (n + q + 2) ^ 4 + 4 * lim.space : ℕ) : ℤ) ≤ lim.word)
    (hdepth : d + 1 + 4 * n + 64 ≤ lim.depth) :
    Ends lim P d mainBis σ (Tfront n p q + Tback n p q) (fun σ' => ∃ (y : Fin n → ℕ) (ts : ℕ → ℕ)
      (X : Finset (Fin n)),
      Consist (S0 J p q) (gam p q) y ts ∧ Eligible (S0 J p q) p q (ts 1) ∧
      (∀ t' ≤ W (S0 J p q) 1, Eligible (S0 J p q) p q t' → F (S0 J p q) (gam p q) 1 (fun _ => 0) t' ≤
        F (S0 J p q) (gam p q) 1 (fun _ => 0) (ts 1)) ∧
      Adjusted (S0 J p q).ρ.graph (chosenSet (S0 J p q) y ∪ firstRej (S0 J p q) (zStar (S0 J p q) (ts 1))) X ∧
      σ'.loc 0 = (vb n 25 : ℤ) ∧ ArrF σ'.mem (vb n 25) (fun v => bit (v ∈ X))) := by
  have hbp := bOf_props p q hp hpq
  have hθ := theta_props (rhoJ J) (bOf p q) (by omega)
  have hγ := gam_pos p q hp hpq
  have hdpf := dpFacts (S0 J p q) (by simp [S0]; omega) hθ.1 (gam p q) hγ.1 hγ.2
  have hok : Ok lim n (8 * bigM n) (bOf p q) p q (d + 1) :=
    ⟨rfl, hword, le_trans (Nat.le_add_right _ _) hsp, by omega, by omega, hbp.2.1, hp, hpq⟩
  have hex := bis_exists (S0 J p q) p q hp hpq (by simp [S0]; omega) hθ.1
  obtain ⟨bA, hPA, sA⟩ := hArg
  obtain ⟨bR, hPR, sR⟩ := hRec
  obtain ⟨bO, hPO, sO⟩ := hOut
  unfold mainBis Tback
  refine Ends.seq' (Ends.mono (front_ok P hB hM hRank hDeg hVert hShift hRound hCells hAnchor
    hGroups hW hDP lim d p q hp hpq J σ hin hsp hword hdepth) le_rfl ?_)
  rintro σ1 ⟨hstd, SM, TM⟩

  refine Ends.callG (100 * (n + 1) ^ 2) _ stdE_safe hPA (by omega) (le_refl _)
    (by rw [hstd.args]
        exact sA lim (d + 1) n _ _ p q (S0 J p q) σ1.mem hok rfl hθ.1 hsp SM TM hex) ?_
  rintro l2 m2 ⟨t, ht0, htW, hte, htF, htmax, hm2⟩ h2a h2o
  have hstd2 := hstd.upd' (m := m2.mem) (by norm_num) h2o
  rw [hm2] at hstd2 ⊢
  have h28 : (⟨l2, σ1.mem⟩ : State).loc 8 = (t : ℤ) := by simp only; rw [h2a, ht0]

  refine Ends.callG (costDP n (bOf p q) (gam p q)) _ (stdE1_safe 8) hPR (by omega) (le_refl _)
    (by rw [hstd2.args1 8 _ h28]
        exact sR lim (d + 1) n _ _ p q (S0 J p q) σ1.mem t hok rfl hθ.1 hdpf hsp SM TM htW htF) ?_
  rintro l3 m3 ⟨y, ts, hts, hcons, Y, F3⟩ h3a h3o
  have hstd3 := hstd2.upd' (m := m3.mem) (by norm_num) h3o
  have SM3 := SM.frame F3 (by simp [vb, cb, upB]; omega)
  have h38 : (⟨l3, m3.mem⟩ : State).loc 8 = (t : ℤ) := by
    simp only; rw [h3o 8 (by omega)]; exact h28
  have hcard : (chosenSet (S0 J p q) y).card = t := by
    rw [consist_card (S0 J p q) (by simp [S0]; omega) hθ.1 (gam p q) hγ.1 hγ.2 y ts hcons, hts]

  refine Ends.callG (1000 * (n + 1) ^ 2) 2 (stdE1_safe 8) hPO (by omega)
    (by rw [stdE1_cost] <;> omega)
    (by rw [hstd3.args1 8 _ h38]
        exact sO lim (d + 1) n _ _ p q (S0 J p q) m3.mem y t hok rfl hθ.1 SM3 Y hcard) ?_
  rintro l4 m4 ⟨h40, X, OUT, hadj, F4⟩ h4a h4o
  refine Ends.setL (by simp) (by simp) ?_
  refine ⟨y, ts, X, hcons, by rw [hts]; exact hte, by rw [hts]; exact htmax, by rw [hts]; exact hadj,
    ?_, OUT⟩
  simp [h4a, h40]

theorem writes_of {σ : State} {S : ℕ} {X : Finset (Fin n)} {K b : ℕ}
    (h0 : σ.loc 0 = (vb n 25 : ℤ)) (hS : tbl0 n K b ≤ S)
    (hX : ArrF σ.mem (vb n 25) (fun v => bit (v ∈ X))) : Writes n S σ X := by
  refine ⟨by rw [h0]; omega, ?_, ?_⟩
  · rw [h0]; simp [vb, tbl0, upB] at hS ⊢; omega
  · intro v
    rw [h0, Int.toNat_natCast, hX v]
    simp [bit]

theorem graph_transfer {G G' : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (h : G = G') : (∀ X, cutCount G X = cutCount G' X) ∧ mc G = mc G' ∧ mb G = mb G' := by
  subst h
  refine ⟨fun X => ?_, ?_, ?_⟩ <;> congr

theorem entry_cut (P : Program) (hP0 : P[0]? = some mainCut) (hB : SpecB P) (hM : SpecM P)
    (hRank : SpecRank P)
    (hDeg : SpecDeg P) (hVert : SpecVert P) (hShift : SpecShift P) (hRound : SpecRound P)
    (hCells : SpecCells P) (hAnchor : SpecAnchor P) (hGroups : SpecGroups P) (hW : SpecW P)
    (hDP : SpecDP P) (hArg : SpecArgmax P) (hRec : SpecRecon P) (hOut : SpecOutCut P)
    (lim : Limits) (p q : ℕ) (hp : 0 < p) (hpq : p < q) {R : Type} [LinearOrder R]
    (I : Rep R n) (J : Rep ℤ n) (hIJ : SameComparisons I J)
    (hsp : tbl0 n (8 * bigM n) (bOf p q) + tableTotal (S0 J p q) (gam p q) ≤ lim.space)
    (hword : ((2 ^ 20 * (n + q + 2) ^ 4 + 4 * lim.space : ℕ) : ℤ) ≤ lim.word)
    (hdepth : 2 + 4 * n + 64 ≤ lim.depth) :
    Ends lim P 0 entry (start (encode J p q)) (2 + (Tfront n p q + Tback n p q))
      (ReportsCut I ((p : ℝ) / q) lim.space) := by
  have hθ := theta_props (rhoJ J) (bOf p q) (by have := bOf_props p q hp hpq; omega)
  unfold entry
  refine Ends.mono (Ends.call' (T := Tfront n p q + Tback n p q) (by simp) hP0 (by omega) ?_)
    (by simp) (fun _ h => h)
  refine Ends.mono (body_cut P hB hM hRank hDeg hVert hShift hRound hCells hAnchor hGroups hW hDP
    hArg hRec hOut lim 1 p q hp hpq J _ (inputAt_encode J p q) hsp hword (by omega)) le_rfl ?_
  rintro σ' ⟨y, ts, hcons, hmax, h0, OUT⟩
  refine ⟨chosenSet (S0 J p q) y, writes_of (by simp [h0]) (le_trans (Nat.le_add_right _ _) hsp) OUT, ?_⟩
  have := final_cut (S0 J p q) p q hp hpq rfl hθ.1 hθ.2 y ts hcons hmax
  have hg := graph_transfer (G := (S0 J p q).ρ.graph) (rhoJ_graph I J hIJ)
  rw [hg.1, hg.2.1] at this
  exact this

theorem entry_bis (P : Program) (hP0 : P[0]? = some mainBis) (hB : SpecB P) (hM : SpecM P)
    (hRank : SpecRank P)
    (hDeg : SpecDeg P) (hVert : SpecVert P) (hShift : SpecShift P) (hRound : SpecRound P)
    (hCells : SpecCells P) (hAnchor : SpecAnchor P) (hGroups : SpecGroups P) (hW : SpecW P)
    (hDP : SpecDP P) (hArg : SpecArgBis P) (hRec : SpecRecon P) (hOut : SpecBisOut P)
    (lim : Limits) (p q : ℕ) (hp : 0 < p) (hpq : p < q) {R : Type} [LinearOrder R]
    (I : Rep R n) (J : Rep ℤ n) (hIJ : SameComparisons I J)
    (hsp : tbl0 n (8 * bigM n) (bOf p q) + tableTotal (S0 J p q) (gam p q) ≤ lim.space)
    (hword : ((2 ^ 20 * (n + q + 2) ^ 4 + 4 * lim.space : ℕ) : ℤ) ≤ lim.word)
    (hdepth : 2 + 4 * n + 64 ≤ lim.depth) :
    Ends lim P 0 entry (start (encode J p q)) (2 + (Tfront n p q + Tback n p q))
      (ReportsBis I ((p : ℝ) / q) lim.space) := by
  have hθ := theta_props (rhoJ J) (bOf p q) (by have := bOf_props p q hp hpq; omega)
  unfold entry
  refine Ends.mono (Ends.call' (T := Tfront n p q + Tback n p q) (by simp) hP0 (by omega) ?_)
    (by simp) (fun _ h => h)
  refine Ends.mono (body_bis P hB hM hRank hDeg hVert hShift hRound hCells hAnchor hGroups hW hDP
    hArg hRec hOut lim 1 p q hp hpq J _ (inputAt_encode J p q) hsp hword (by omega)) le_rfl ?_
  rintro σ' ⟨y, ts, X, hcons, helig, hmax, hadj, h0, OUT⟩
  have := final_bis (S0 J p q) p q hp hpq rfl hθ.1 hθ.2 y ts hcons helig hmax X hadj
  have hg := graph_transfer (G := (S0 J p q).ρ.graph) (rhoJ_graph I J hIJ)
  rw [hg.1, hg.2.2] at this
  exact ⟨X, writes_of (by simp [h0]) (le_trans (Nat.le_add_right _ _) hsp) OUT, this.1, this.2⟩

end IntervalMaxCutEPTAS.Impl
end

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl

open IntervalMaxCutEPTAS.Scheme Light Classical

variable {n : ℕ}

theorem bigM_le (n : ℕ) : bigM n ≤ 4 * n + 2 := by
  unfold bigM
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := 2 * n + 1) (by omega)
  rcases Nat.eq_zero_or_pos (Nat.clog 2 (2 * n + 1)) with h0 | h0
  · rw [h0]; omega
  · have e : 2 ^ Nat.clog 2 (2 * n + 1) = 2 * 2 ^ (Nat.clog 2 (2 * n + 1)).pred := by
      rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos h0).symm
    omega

noncomputable def Om (p q : ℕ) : ℕ :=
  omegaOf (gam p q) ^ bigLam (bOf p q) * (bigLam (bOf p q) + 1) ^ 2 * (bOf p q + 1) ^ 2

theorem one_le_omega (γ : ℝ) : 1 ≤ omegaOf γ := by simp [omegaOf]

theorem time_le (p q : ℕ) :
    2 + (Tfront n p q + Tback n p q) ≤ 2 ^ 27 * Om p q * (n + 1) ^ 2 := by
  have hcd : costDP n (bOf p q) (gam p q) = 10 ^ 7 * (omegaOf (gam p q) ^ bigLam (bOf p q) *
      (bigLam (bOf p q) + 1) ^ 2) * (n + 1) ^ 2 + 10 ^ 4 * (n + bOf p q + 1) ^ 2 := by
    simp only [costDP]; ring
  have hw : 1 ≤ omegaOf (gam p q) ^ bigLam (bOf p q) := Nat.one_le_pow _ _ (one_le_omega _)
  unfold Tfront Tback Om
  rw [hcd]
  generalize omegaOf (gam p q) ^ bigLam (bOf p q) = w at *
  generalize bigLam (bOf p q) = L at *
  generalize bOf p q = b at *
  have hL : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hB : 1 ≤ (b + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hX : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hX1 : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
  have hb1 : b + 1 ≤ (b + 1) ^ 2 := by nlinarith
  have h1 : (n + b + 1) ^ 2 ≤ (b + 1) ^ 2 * (n + 1) ^ 2 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by nlinarith) 2
  have hwL : 1 ≤ w * (L + 1) ^ 2 := Nat.mul_le_mul hw hL
  have k2 : w * (L + 1) ^ 2 * (n + 1) ^ 2 ≤ w * (L + 1) ^ 2 * (b + 1) ^ 2 * (n + 1) ^ 2 := by
    have := Nat.mul_le_mul_left (w * (L + 1) ^ 2 * (n + 1) ^ 2) hB
    linarith
  have k3 : (b + 1) ^ 2 * (n + 1) ^ 2 ≤ w * (L + 1) ^ 2 * (b + 1) ^ 2 * (n + 1) ^ 2 := by
    have := Nat.mul_le_mul_left ((b + 1) ^ 2 * (n + 1) ^ 2) hwL
    linarith
  have k4 : (n + 1) ^ 2 ≤ (b + 1) ^ 2 * (n + 1) ^ 2 := by
    have := Nat.mul_le_mul_left ((n + 1) ^ 2) hB
    linarith
  have k5 : b + 1 ≤ (b + 1) ^ 2 * (n + 1) ^ 2 := by
    have := Nat.mul_le_mul_left ((b + 1) ^ 2) hX
    linarith
  linarith

theorem space_le (J : Rep ℤ n) (p q : ℕ) (hp : 0 < p) (hpq : p < q) :
    tbl0 n (8 * bigM n) (bOf p q) + tableTotal (S0 J p q) (gam p q) ≤
      2 ^ 27 * Om p q * (n + 1) ^ 2 := by
  have hbp := bOf_props p q hp hpq
  have hθ := theta_props (rhoJ J) (bOf p q) (by omega)
  have hγ := gam_pos p q hp hpq
  have ht : tableTotal (S0 J p q) (gam p q) ≤
      8 * bigM n * omegaOf (gam p q) ^ bigLam (bOf p q) * (n + 1) :=
    tableTotal_le (S0 J p q) (by simp [S0]; omega) hθ.1 (gam p q) hγ.1 hγ.2
  have hM := bigM_le n
  have hw : 1 ≤ omegaOf (gam p q) ^ bigLam (bOf p q) := Nat.one_le_pow _ _ (one_le_omega _)
  unfold Om tbl0 upB
  generalize tableTotal (S0 J p q) (gam p q) = tt at *
  generalize omegaOf (gam p q) ^ bigLam (bOf p q) = w at *
  generalize bigLam (bOf p q) = L at *
  generalize bOf p q = b at *
  generalize bigM n = M at *
  have hL : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hB : 1 ≤ (b + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hX : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hb1 : b + 1 ≤ (b + 1) ^ 2 := by nlinarith
  have hwL : 1 ≤ w * (L + 1) ^ 2 := Nat.mul_le_mul hw hL
  have ht' : tt ≤ 32 * (w * (n + 1) ^ 2) := by
    have : 8 * M * w * (n + 1) ≤ 32 * (w * (n + 1) ^ 2) := by
      have : 8 * M * (n + 1) ≤ 32 * (n + 1) ^ 2 := by nlinarith
      nlinarith
    linarith
  have k1 : w * (n + 1) ^ 2 ≤ w * (L + 1) ^ 2 * (b + 1) ^ 2 * (n + 1) ^ 2 := by
    have : 1 ≤ (L + 1) ^ 2 * (b + 1) ^ 2 := Nat.mul_le_mul hL hB
    have := Nat.mul_le_mul_left (w * (n + 1) ^ 2) this
    linarith
  have k3 : (b + 1) ^ 2 * (n + 1) ^ 2 ≤ w * (L + 1) ^ 2 * (b + 1) ^ 2 * (n + 1) ^ 2 := by
    have := Nat.mul_le_mul_left ((b + 1) ^ 2 * (n + 1) ^ 2) hwL
    linarith
  have k4 : (n + 1) ^ 2 ≤ (b + 1) ^ 2 * (n + 1) ^ 2 := by
    have := Nat.mul_le_mul_left ((n + 1) ^ 2) hB
    linarith
  have k5 : b + 1 ≤ (b + 1) ^ 2 * (n + 1) ^ 2 := by
    have := Nat.mul_le_mul_left ((b + 1) ^ 2) hX
    linarith
  nlinarith

structure CutSpecs (P : Program) : Prop where
  h0 : P[0]? = some mainCut
  hB : SpecB P
  hM : SpecM P
  hRank : SpecRank P
  hDeg : SpecDeg P
  hVert : SpecVert P
  hShift : SpecShift P
  hRound : SpecRound P
  hCells : SpecCells P
  hAnchor : SpecAnchor P
  hGroups : SpecGroups P
  hW : SpecW P
  hDP : SpecDP P
  hArg : SpecArgmax P
  hRec : SpecRecon P
  hOut : SpecOutCut P

structure BisSpecs (P : Program) : Prop where
  h0 : P[0]? = some mainBis
  hB : SpecB P
  hM : SpecM P
  hRank : SpecRank P
  hDeg : SpecDeg P
  hVert : SpecVert P
  hShift : SpecShift P
  hRound : SpecRound P
  hCells : SpecCells P
  hAnchor : SpecAnchor P
  hGroups : SpecGroups P
  hW : SpecW P
  hDP : SpecDP P
  hArg : SpecArgBis P
  hRec : SpecRecon P
  hOut : SpecBisOut P

theorem key_arith (A B S t X : ℕ) (h1 : 2 ^ 21 * B ≤ A) (h2 : X ≤ A) (ht : 1 ≤ t)
    (h3 : 8 * S ≤ X * t) : 2 ^ 20 * B + 4 * S ≤ A * t := by
  have a1 : A * 1 ≤ A * t := Nat.mul_le_mul_left _ ht
  have a2 : X * t ≤ A * t := Nat.mul_le_mul_right _ h2
  omega

theorem eps_props (p q : ℕ) (hp : 0 < p) (hpq : p < q) :
    0 < (p : ℝ) / q ∧ (p : ℝ) / q < 1 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  exact ⟨div_pos (by exact_mod_cast hp) hq, by rw [div_lt_one hq]; exact_mod_cast hpq⟩

theorem est_gen (C₀ : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (Om' : ℕ) (hΩ : (Om' : ℝ) ≤ timeF C₀ ε)
    (n N : ℕ) (hN : N ≤ 2 ^ 27 * Om' * (n + 1) ^ 2) :
    (N : ℝ) ≤ timeF (C₀ + 27) ε * ((n : ℝ) + 1) ^ 2 := by
  have h27 := timeF_two_pow 27 ε hε0 hε1
  have hmul : timeF 27 ε * timeF C₀ ε = timeF (C₀ + 27) ε := by rw [timeF_mul, add_comm]
  have hX0 : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by positivity
  have h1 : (N : ℝ) ≤ 2 ^ 27 * (Om' : ℝ) * ((n : ℝ) + 1) ^ 2 := by exact_mod_cast hN
  rw [← hmul]
  calc (N : ℝ) ≤ 2 ^ 27 * (Om' : ℝ) * ((n : ℝ) + 1) ^ 2 := h1
    _ ≤ timeF 27 ε * timeF C₀ ε * ((n : ℝ) + 1) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul h27 hΩ (by positivity) (by positivity)

theorem est_xt (C₀ : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (n S : ℕ)
    (hS : (S : ℝ) ≤ timeF (C₀ + 27) ε * ((n : ℝ) + 1) ^ 2) :
    1 ≤ ⌈timeF (C₀ + 52) ε⌉₊ ∧ 8 * S ≤ (n + 1) ^ 2 * ⌈timeF (C₀ + 52) ε⌉₊ := by
  have htτ : timeF (C₀ + 52) ε ≤ (⌈timeF (C₀ + 52) ε⌉₊ : ℝ) := Nat.le_ceil _
  have h52 : timeF (C₀ + 52) ε = timeF (C₀ + 27) ε * timeF 25 ε := by rw [timeF_mul]
  have h25 := timeF_two_pow 25 ε hε0 hε1
  have hτC := timeF_pos (C₀ + 27) ε
  have hX0 : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by positivity
  generalize ⌈timeF (C₀ + 52) ε⌉₊ = t at *
  constructor
  · have : (1 : ℝ) ≤ t := by
      have := timeF_two_pow (C₀ + 52) ε hε0 hε1
      have : (1 : ℝ) ≤ 2 ^ (C₀ + 52) := one_le_pow₀ (by norm_num)
      linarith
    exact_mod_cast this
  · have e1 : timeF (C₀ + 27) ε * 2 ^ 25 ≤ (t : ℝ) := by
      rw [h52] at htτ
      calc timeF (C₀ + 27) ε * 2 ^ 25 ≤ timeF (C₀ + 27) ε * timeF 25 ε :=
            mul_le_mul_of_nonneg_left h25 hτC.le
        _ ≤ t := htτ
    have : (S : ℝ) * 2 ^ 25 ≤ ((n : ℝ) + 1) ^ 2 * t := by
      calc (S : ℝ) * 2 ^ 25 ≤ timeF (C₀ + 27) ε * ((n : ℝ) + 1) ^ 2 * 2 ^ 25 := by
            apply mul_le_mul_of_nonneg_right hS (by norm_num)
        _ = ((n : ℝ) + 1) ^ 2 * (timeF (C₀ + 27) ε * 2 ^ 25) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left e1 hX0
    have hS0 : (0 : ℝ) ≤ S := by positivity
    have : (8 * S : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * t := by nlinarith
    exact_mod_cast this

theorem est_word (C₀ n q t S : ℕ) (hq : 1 ≤ q) (ht1 : 1 ≤ t) (hXt : 8 * S ≤ (n + 1) ^ 2 * t) :
    2 ^ 20 * (n + q + 2) ^ 4 + 4 * S ≤ (n + q + 2) ^ (C₀ + 52) * t := by
  have hN2 : 2 ≤ n + q + 2 := by omega
  have hnN : n + 1 ≤ n + q + 2 := by omega
  generalize n + q + 2 = N at *
  have hNc1 : 2 ^ 21 * N ^ 4 ≤ N ^ (C₀ + 52) := by
    have h1 : 2 ^ 21 ≤ N ^ (C₀ + 48) :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.pow_le_pow_left hN2 _)
    calc 2 ^ 21 * N ^ 4 ≤ N ^ (C₀ + 48) * N ^ 4 := Nat.mul_le_mul_right _ h1
      _ = N ^ (C₀ + 52) := by ring
  have hNc2 : (n + 1) ^ 2 ≤ N ^ (C₀ + 52) :=
    le_trans (Nat.pow_le_pow_left hnN 2) (Nat.pow_le_pow_right (by omega) (by omega))
  exact key_arith _ _ _ _ _ hNc1 hNc2 ht1 hXt

theorem depth_le (p q : ℕ) : 2 + 4 * n + 64 ≤ 2 + (Tfront n p q + Tback n p q) := by
  have : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  unfold Tfront
  omega

theorem main_abstract (P₁ P₂ : Program) (hc : CutSpecs P₁) (hb : BisSpecs P₂) :
    ∃ (C c : ℕ), ∀ (n p q : ℕ), 0 < p → p < q →
      ∀ {R : Type} [LinearOrder R] (I : Rep R n) (J : Rep ℤ n), SameComparisons I J →
        (∃ T S : ℕ,
            (T : ℝ) ≤ timeF C ((p : ℝ) / q) * ((n : ℝ) + 1) ^ 2 ∧
            (S : ℝ) ≤ timeF C ((p : ℝ) / q) * ((n : ℝ) + 1) ^ 2 ∧
            Light.Ends ⟨(((n + q + 2) ^ c : ℕ) : ℤ) * (⌈timeF c ((p : ℝ) / q)⌉₊ : ℤ), S, T⟩
              P₁ 0 entry (start (encode J p q)) T (ReportsCut I ((p : ℝ) / q) S)) ∧
        (∃ T S : ℕ,
            (T : ℝ) ≤ timeF C ((p : ℝ) / q) * ((n : ℝ) + 1) ^ 2 ∧
            (S : ℝ) ≤ timeF C ((p : ℝ) / q) * ((n : ℝ) + 1) ^ 2 ∧
            Light.Ends ⟨(((n + q + 2) ^ c : ℕ) : ℤ) * (⌈timeF c ((p : ℝ) / q)⌉₊ : ℤ), S, T⟩
              P₂ 0 entry (start (encode J p q)) T (ReportsBis I ((p : ℝ) / q) S)) := by
  obtain ⟨C₀, hC₀⟩ := time_aux
  refine ⟨C₀ + 27, C₀ + 52, ?_⟩
  intro n p q hp hpq R _ I J hIJ
  obtain ⟨hε0, hε1⟩ := eps_props p q hp hpq
  have hΩ : (Om p q : ℝ) ≤ timeF C₀ ((p : ℝ) / q) := hC₀ p q hp hpq
  have hT := est_gen C₀ _ hε0 hε1 _ hΩ n _ (time_le (n := n) p q)
  have hS := est_gen C₀ _ hε0 hε1 _ hΩ n _ (space_le J p q hp hpq)
  obtain ⟨ht1, hXt⟩ := est_xt C₀ _ hε0 hε1 n _ hS
  have hW := est_word C₀ n q _ _ (by omega) ht1 hXt
  have hWz : ((2 ^ 20 * (n + q + 2) ^ 4 + 4 * (tbl0 n (8 * bigM n) (bOf p q) +
      tableTotal (S0 J p q) (gam p q)) : ℕ) : ℤ) ≤
      (((n + q + 2) ^ (C₀ + 52) : ℕ) : ℤ) * (⌈timeF (C₀ + 52) ((p : ℝ) / q)⌉₊ : ℤ) := by
    exact_mod_cast hW
  have hdepth := depth_le (n := n) p q
  exact ⟨⟨_, _, hT, hS, entry_cut P₁ hc.h0 hc.hB hc.hM hc.hRank hc.hDeg hc.hVert hc.hShift
      hc.hRound hc.hCells hc.hAnchor hc.hGroups hc.hW hc.hDP hc.hArg hc.hRec hc.hOut
      ⟨_, _, 2 + (Tfront n p q + Tback n p q)⟩ p q hp hpq I J hIJ le_rfl hWz hdepth⟩,
    ⟨_, _, hT, hS, entry_bis P₂ hb.h0 hb.hB hb.hM hb.hRank hb.hDeg hb.hVert hb.hShift
      hb.hRound hb.hCells hb.hAnchor hb.hGroups hb.hW hb.hDP hb.hArg hb.hRec hb.hOut
      ⟨_, _, 2 + (Tfront n p q + Tback n p q)⟩ p q hp hpq I J hIJ le_rfl hWz hdepth⟩⟩

end IntervalMaxCutEPTAS.Impl
end


