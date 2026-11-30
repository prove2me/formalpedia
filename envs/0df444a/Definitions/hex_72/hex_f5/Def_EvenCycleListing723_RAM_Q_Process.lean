-- Prove2me | Definitions.hex_72.hex_f5.Def_EvenCycleListing723_RAM_Q_Process
-- name    : EvenCycleListing723_RAM_Q_Process
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T07:57:05.910635+00:00
-- url     : https://prove2.me/theorems/72f50894-1235-46d4-a2cc-077a7fc49fa8
-- title:
--   Proof: processing one root
-- statement:
--   Breadth-first search followed by all rows of the family and clearing; outputs the union over rows.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Definitions.hex_98.hex_ef.Def_EvenCycleListing723_RAM_Q_OneCol

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ECL
open Light EvenCycleListing723.Main M
open Classical

theorem process_ok (c : Ctx) (G : SimpleGraph (Fin c.n)) (F : ℕ → ℕ → ℕ) (A : Finset (Fin c.n))
    (u : Fin c.n) (hbfs : S_bfs c G A u) (hone : ∀ ci O, S_oneCol c G F A u ci O)
    (hcb : S_clearBall c) : ∀ O, S_process c G F A u O := by
  intro O hargs d m hd hstd hpre
  obtain ⟨hIn, hAdj, huA, hCl, hFam, hFs, hNF, hout, hroom⟩ := hpre
  have hB0 := c.B_nonneg
  have hu : (0:ℤ) ≤ u.val ∧ (u.val : ℤ) ≤ c.B := hargs _ (by simp)
  have hNFB : (NFof c.kk c.n : ℤ) ≤ c.B := by
    have := (hstd.1 (cell c.n 13 1)).2; simp only [ar] at hNF; omega
  unfold processB
  obtain ⟨X, hX⟩ : ∃ X, X = Xr G c.kk A u := ⟨_, rfl⟩
  set NF := NFof c.kk c.n with hNFdef
  obtain ⟨SC, hSC⟩ : ∃ SC, SC = ∑ ci ∈ Finset.range NF, (oneColCost c G F A u ci + 100) := ⟨_, rfl⟩
  have hT : (4 + K * (c.kk + 1) * (c.n + 1 + X)) + (40 + (40 + ((2 + SC + 4) + (3 + K * (c.n + 1)))))
      ≤ processCost c G F A u := by
    unfold processCost; rw [← hX, ← hNFdef, ← hSC]; omega
  refine Ends.seq' (4 + K * (c.kk + 1) * (c.n + 1 + X)) _ ?_ hT
  -- 1. bfs
  refine SpecP.call hbfs (by rfl) (by omega) (by omega) (by simp [V, Expr.Safe])
    (by simp [V, Expr.val]) hargs hstd ⟨hAdj, huA, fun v hv => (hCl v hv).1⟩ ?_
    (by simp only [V, List.map, Expr.cost, List.sum_cons, List.sum_nil, hX]; omega)
  intro m1 r1 hstd1 _ _ ⟨hsame1, hbfs1⟩
  set σ1 : State := ⟨Function.update (frame (0 :: [(u.val : ℤ)])) 0 r1, m1⟩ with hσ1
  have hloc1 : ∀ x, 0 ≤ σ1.loc x ∧ σ1.loc x ≤ c.B := by
    apply locs_update (frame_bnd _ (by
      intro a ha; simp at ha; rcases ha with rfl | rfl
      · exact ⟨le_rfl, hB0⟩
      · exact hu) hB0) 0 (by assumption) (by assumption)
  have hl1 : σ1.loc 1 = u.val := by simp [σ1]
  have hPB1 : PB c.B σ1 := ⟨hloc1, hstd1.1⟩
  -- 2. path[0] := u
  refine Ends.seq' 40 _ ?_ le_rfl
  have ha12 : (ECL.A 12 (C 0)).val σ1 = (cell c.n 12 0 : ℤ) := val_A_nat (σ := σ1) hstd1.2 12 (C 0) 0 (by simp)
  unfold wr
  refine Ends.store' (Expr.safe hPB1 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (Expr.safe hPB1 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))))
    (by rw [ha12]; exact c.addr (by norm_num) (by simpa using hB0)) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
  rw [ha12]
  simp only [Int.toNat_natCast, val_V, hl1]
  set m2 := Function.update m1 (cell c.n 12 0) (u.val : ℤ) with hm2
  have hstd2 : Std c m2 := Std.store hstd1 hu.1 hu.2
  have hsame2 : Same c.n [12] m1 m2 := Same.store (by simp) (by norm_num) _ _
  have hp2 : ar c.n m2 12 0 = u.val := ar_update_same _ _
  set σ2 : State := ⟨σ1.loc, m2⟩
  have hPB2 : PB c.B σ2 := ⟨hloc1, hstd2.1⟩
  -- 3. loc 3 := NF
  refine Ends.seq' 40 _ ?_ le_rfl
  have hNF2 : ar c.n m2 13 1 = NF := by
    rw [hsame2.ar (by norm_num) (by simp), hsame1.ar (by norm_num) (by simp), hNF]
  refine Ends.set' (Expr.safe hPB2 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
  rw [val_rdE hstd2.2 13 (C 1) 1 (by simp)]
  simp only [arr_eq_ar]
  rw [hNF2]
  set σ3 : State := ⟨Function.update σ1.loc 3 (NF : ℤ), m2⟩ with hσ3
  have hloc3 : ∀ x, 0 ≤ σ3.loc x ∧ σ3.loc x ≤ c.B := locs_update hloc1 3 (by positivity) hNFB
  have hS12 : Same c.n [4, 12] m m2 :=
    Same.comp (rs1 := [4]) (rs2 := [12]) hsame1 hsame2 (by simp) (by simp)
  have hR2 : RoundPre c G F A u m2 :=
    ⟨hIn.of_same hS12, hAdj.of_same hS12 (by simp) (by simp) (by simp) (by simp), huA,
      hbfs1.of_same hsame2 (by simp), hFam.of_same hS12 (by simp), hFs, hp2⟩
  have hcc2 : CleanCol c.n m2 := fun v hv => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [hS12.ar (by norm_num) (by simp)]
    exacts [(hCl v hv).2.1, (hCl v hv).2.2.1, (hCl v hv).2.2.2]
  have hO2 : OutOK m2 c.kk O := hout.of_same hS12 (by simp) (by simp)
  let I : ℕ → State → Prop := fun ci σ =>
    σ.loc 1 = u.val ∧ σ.loc 2 = ci ∧ σ.loc 3 = NF ∧ (∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B) ∧
      Std c σ.mem ∧ Same c.n [4, 6, 7, 8, 9, 12, 13, 14] m σ.mem ∧
      (∀ i, i ≠ 2 → ar c.n σ.mem 13 i = ar c.n m 13 i) ∧ RoundPre c G F A u σ.mem ∧
      CleanCol c.n σ.mem ∧ ∃ Oa : List (List (Fin c.n)), OutOK σ.mem c.kk (O ++ Oa) ∧
        Multiset.ofList Oa = ∑ c' ∈ Finset.range ci, (emCol G c.kk F c' A u).val
  refine Ends.seq' (2 + SC + 4) _ ?_ le_rfl
  refine Ends.forL' 0 NF (Nat.zero_le _) I (fun ci => 5 + oneColCost c G F A u ci + 4)
    (by simp [C, Expr.Safe]; have := c.B4; have := c.B_ge; omega) (by simp [C]) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨by simp [σ3, hl1], by simp, by simp [σ3], locs_update hloc3 2 le_rfl hB0, hstd2,
      Same.comp (rs1 := [4, 12]) (rs2 := []) hS12 (Same.refl _ _ _) (by simp) (by simp), fun i hi => ?_,
      hR2, hcc2, [], by simpa using hO2, by simp⟩
    rw [hS12.ar (by norm_num) (by simp)]
  · intro j σ _ _ hI
    exact ⟨hI.2.1, trivial, by simp [V, hI.2.2.1]⟩
  · intro j σ _ hj _
    exact c.small_word (by push_cast; omega)
  · intro j σ _ hj hI
    obtain ⟨h1, h2, h3, hloc, hst, hsame, hscal, hR, hcc, Oa, hOa, hOa'⟩ := hI
    have hjB : (j : ℤ) ≤ c.B := by omega
    have hlen : (O ++ Oa).length = O.length + ∑ c' ∈ Finset.range j, (emCol G c.kk F c' A u).card := by
      rw [List.length_append]
      have := congrArg Multiset.card hOa'
      simp only [Multiset.coe_card, Multiset.card_sum, Finset.card_val] at this
      omega
    have hsub : ∑ c' ∈ Finset.range j, (emCol G c.kk F c' A u).card + (emCol G c.kk F j A u).card ≤
        ∑ c' ∈ Finset.range NF, (emCol G c.kk F c' A u).card := by
      rw [← Finset.sum_range_succ]
      exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
    refine SpecP.call (hone j (O ++ Oa)) (by rfl) (by omega) (by omega) (by simp [V, Expr.Safe])
      (by simp [V, Expr.val, h1, h2]) (by
        intro a ha; simp at ha; rcases ha with rfl | rfl
        · exact hu
        · exact ⟨by positivity, hjB⟩) hst ⟨hR, hj, hcc, hOa, ?_⟩ ?_
      (by simp only [V, List.map, Expr.cost, List.sum_cons, List.sum_nil]; omega)
    · unfold RoomOK at hroom ⊢
      rw [hlen]
      have : ((O.length + ∑ c' ∈ Finset.range j, (emCol G c.kk F c' A u).card +
          (emCol G c.kk F j A u).card : ℕ) : ℤ) ≤
          ((O.length + ∑ ci ∈ Finset.range NF, (emCol G c.kk F ci A u).card : ℕ) : ℤ) := by
        exact_mod_cast (by omega)
      have hk0 : (0:ℤ) ≤ 2 * c.kk := by positivity
      nlinarith
    · intro m' r hst' hr0 hrB ⟨hsame', hscal', hp', hcc', O', hO', hO''⟩
      refine ⟨by simp [h2], by simp [h1], by simp, by simp [h3], ?_, hst', ?_, ?_, ?_, hcc', Oa ++ O', ?_, ?_⟩
      · exact locs_update (locs_update hloc 0 hr0 hrB) 2 (by positivity) (by push_cast; omega)
      · exact Same.comp (rs1 := [4, 6, 7, 8, 9, 12, 13, 14]) (rs2 := [6, 7, 8, 9, 12, 13, 14]) hsame hsame'
          (by simp) (by simp)
      · intro i hi; rw [hscal' i hi, hscal i hi]
      · exact hR.of_same hsame' (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) hp'
      · simpa using hO'
      · rw [← Multiset.coe_add, hOa', hO'', Finset.sum_range_succ]
  · intro σ hI
    obtain ⟨h1, h2, h3, hloc, hst, hsame, hscal, hR, hcc, Oa, hOa, hOa'⟩ := hI
    refine SpecP.call hcb (by rfl) (by omega) (by omega) (by simp) (by simp) (by simp) hst trivial ?_
      (by simp only [List.map, List.sum_nil]; omega)
    intro m' r hst' hr0 hrB ⟨hsame', hmk⟩
    refine ⟨hst', by simp [hr0], by simpa using hrB, ?_, ?_, ?_, Oa, ?_, hOa'⟩
    · exact Same.comp (rs1 := [4, 6, 7, 8, 9, 12, 13, 14]) (rs2 := [4]) hsame hsame' (by simp) (by simp)
    · intro i hi; rw [hsame'.ar (by norm_num) (by simp), hscal i hi]
    · intro v hv
      refine ⟨hmk v hv, ?_, ?_, ?_⟩ <;> rw [hsame'.ar (by norm_num) (by simp)]
      exacts [(hcc v hv).1, (hcc v hv).2.1, (hcc v hv).2.2]
    · exact hOa.of_same hsame' (by simp) (by simp)
  · simp only [V, Expr.cost, C]
    rw [← Finset.range_eq_Ico]
    have : ∑ j ∈ Finset.range NF, (1 + 3 + (5 + oneColCost c G F A u j + 4 + 4)) ≤ SC := by
      rw [hSC]; exact Finset.sum_le_sum (fun j _ => by omega)
    omega

end ECL


