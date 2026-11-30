-- Prove2me | Definitions.hex_79.hex_0d.Def_CountingLLL_DetCount_CL_Enum
-- name    : CountingLLL_DetCount_CL_Enum
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:19:36.927841+00:00
-- url     : https://prove2.me/theorems/790d7935-ace2-59a6-b67d-c88bb04aec63
-- title:
--   Counting LLL II, Theorem 1.2 program verification: Enum
-- statement:
--   Library unit `Enum` of the machine-checked proof of Theorem 1.2 (deterministic approximate counting) of *A Counting and Sampling Lovász Local Lemma II*: a structured program language compiled to the bit-cost oracle RAM, the counting program (truncated 2-tree expansion estimator of Section 4, computed by a depth-first search over the decisions of Algorithm 1), its specifications, and fully proved correctness and cost lemmas. The unit consists of definitions and proved supporting lemmas only; it states no open problems.
-- source:
--   A Counting and Sampling Lovász Local Lemma II, Section 4 (Algorithm 1, Lemmas 4.1-4.3, Proof of Theorem 1.2)

import Definitions.hex_0c.hex_6e.Def_CountingLLL_DetCount_CL_EnumA
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CountingLLL.DetCount.HL
open CountingLLL.DetCount CSP
def accHL : Stmt := seqs [.add 22 17 21, .astore ATS 22 VO, inc VT, .call PENUM,
                         .add 22 17 21, .astore ATS 22 VZ, .sub VT VT VO]
theorem d_pos {Φ : CSP} {T R : Finset (Fin Φ.m)} (hTR : Disjoint T R) (c : Fin Φ.m) (cT : c ∉ T)
    (cR : c ∉ R) : T.card + R.card + 1 ≤ Φ.m := by
  have h1 : (insert c (T ∪ R)).card = T.card + R.card + 1 := by
    rw [Finset.card_insert_of_notMem (by simp [cT, cR]), Finset.card_union_of_disjoint hTR]
  have h2 : (insert c (T ∪ R)).card ≤ Φ.m := by
    have := Finset.card_le_univ (insert c (T ∪ R)); simpa using this
  omega
theorem acc_part {Φ : CSP} {W Lt Lb : ℕ} {E T R : Finset (Fin Φ.m)} {c₀ : Fin Φ.m}
    {lev h d : ℕ} {s : St}
    (hN : NS Φ W Lt Lb E T R c₀ lev h s) (hd : Φ.m - T.card - R.card = d)
    (hne : (candSet Φ E T R).Nonempty) (c : Fin Φ.m) (hc : (candSet Φ E T R).min' hne = c)
    (h21 : s.loc 21 = c.val)
    (hbits : h + (∑ T' ∈ Below Φ E c₀ Lb (insert c T) R, leafCost Φ Lb E c₀ T') + 2 ≤ W)
    (hdep : s.depth + d + (Lb + 2) * DP Φ < 2 ^ W)
    (hIH : ECl Φ W Lt Lb (d - 1)) :
    ∃ s', Exec Φ W procsHL (.ite VT VL accHL .skip) s s' ∧
      SPost Φ Lb lev E c₀ (Below Φ E c₀ Lb (insert c T) R) h 7 d s s' ∧
      (∀ i, NR ≤ i → i ≠ 22 → s'.loc i = s.loc i) ∧ s'.depth = s.depth := by
  have hinv := reach_inv Φ hN.c0E hN.Lb1 hN.reach
  have hcC : c ∈ candSet Φ E T R := hc ▸ Finset.min'_mem _ hne
  obtain ⟨cE, cR, cT, -, -⟩ := (cand_iff' hinv.1 c).1 hcC
  have hTRc := d_pos hinv.2.2.1 c cT cR
  have hd1 : 1 ≤ d := by omega
  have hm := hN.lay.m
  have hz := hN.lay.z
  have ho := hN.lay.o
  have hvt := hN.vt
  have hvl := hN.vl
  have h17 := hN.l17
  simp only [VM, VZ, VO, VT, VL] at hm hz ho hvt hvl
  have hW := hN.cap
  have bidx : lev * Φ.m + c.val ≤ idxB Φ Lt := idx_le (by have := hN.levLb; omega) c.isLt.le
  by_cases hTL : T.card < Lb
  · refine iteT' (by decide) (by decide) (by simp only [VT, VL]; rw [hvt, hvl]; exact_mod_cast hTL) ?_
    have bT : T.card + 1 ≤ idxB Φ Lt := by
      have := idx_le (Φ := Φ) (Lt := Lt) (a := 0) (b := 0) (by omega) (Nat.zero_le _)
      unfold idxB at this ⊢
      have : 1 ≤ (Φ.m + Φ.n + 4) ^ 4 := Nat.one_le_pow _ _ (by omega)
      have := hN.levLb
      nlinarith
    simp only [accHL, seqs_cons_cons, seqs_single, inc, ATS, VO, VZ, VT]
    set idx : ℕ := lev * Φ.m + c.val with hidx
    refine stp _ (xadd s (idx : ℤ) (by rw [h17, h21, hidx]; push_cast; ring)
      (blB hW _ (by positivity) (by exact_mod_cast bidx))) ?_
    refine stp _ (xastore _ idx 1 (by simp) (by simp [ho])) ?_
    refine stp _ (xadd _ ((T.card + 1 : ℕ) : ℤ) (by simp [hvt, ho])
      (blB hW _ (by positivity) (by exact_mod_cast bT))) ?_
    set sB := (((((s.setLoc 22 idx).tick).setArr 7 idx 1).tick).setLoc 9
      ((T.card + 1 : ℕ) : ℤ)).tick with hsB
    have hcard : (insert c T).card = T.card + 1 := Finset.card_insert_of_notMem cT
    have pre : EnumPre Φ W Lt Lb E (insert c T) R c₀ lev h sB := by
      refine ⟨?_, ?_, ?_, ?_, ?_, hN.c0E, hN.Lb1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hN.levLb, hW, hbits, ?_⟩
      · exact lay_tick (lay_setLoc (lay_tick (lay_store (lay_tick (lay_setLoc hN.lay 22 _
          (by decide))) 7 idx 1 (Or.inl rfl))) 9 _ (by decide))
      · exact setAt_of (setAt_other (s := (s.setLoc 22 idx).tick) (j' := 7) (i := idx) (z := 1) hN.fam (by decide)) rfl
      · exact setAt_of (setAt_set (s := (s.setLoc 22 idx).tick) hN.ts c cT) rfl
      · exact setAt_of (setAt_other (s := (s.setLoc 22 idx).tick) (j' := 7) (i := idx) (z := 1) hN.rs (by decide)) rfl
      · rw [← hc]; exact Reach.acc T R hne hN.reach hTL
      · have := hN.vlev; simp only [VLEV] at this ⊢; simp [hsB, this]
      · have := hN.vc0; simp only [VC0] at this ⊢; simp [hsB, this]
      · simp only [VL]; simp [hsB, hvl]
      · simp only [VT]; simp [hsB, hcard]
      · simpa [hsB, R1] using hN.r1
      · simpa [hsB, R0] using hN.r0b
      · simpa [hsB, R1] using hN.r1b
      · simp only [hsB, tick_depth, setLoc_depth, setArr_depth, hcard]
        have : Φ.m - (T.card + 1) - R.card + 1 = d := by omega
        omega
    obtain ⟨sC, eC, pC, lC, dC⟩ := hIH E (insert c T) R c₀ lev h sB (by rw [hcard]; omega) pre
    refine stp _ eC ?_
    have c17 : sC.loc 17 = lev * Φ.m := by rw [lC 17 (by decide)]; simp [hsB, h17]
    have c21 : sC.loc 21 = c.val := by rw [lC 21 (by decide)]; simp [hsB, h21]
    have c9 : sC.loc 9 = ((T.card + 1 : ℕ) : ℤ) := by rw [lC 9 (by decide)]; simp [hsB]
    have c10 : sC.loc 10 = 0 := by rw [lC 10 (by decide)]; simp [hsB, hz]
    have c11 : sC.loc 11 = 1 := by rw [lC 11 (by decide)]; simp [hsB, ho]
    refine stp _ (xadd sC (idx : ℤ) (by rw [c17, c21, hidx]; push_cast; ring)
      (blB hW _ (by positivity) (by exact_mod_cast bidx))) ?_
    refine stp _ (xastore _ idx 0 (by simp) (by simp [c10])) ?_
    refine ⟨_, xsub _ (T.card : ℤ) (by simp [c9, c11]) (blB hW _ (by positivity)
      (by exact_mod_cast (Nat.le_succ _).trans bT)), ?_⟩
    obtain ⟨p1, r1, a1, b1, l1, ar1, o1, q1⟩ := pC
    rw [show d - 1 + 1 = d by omega] at o1
    have s0B : sB.loc 0 = s.loc 0 := by simp [hsB]
    have s1B : sB.loc 1 = s.loc 1 := by simp [hsB]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · simpa [R1] using p1
    · simp only [R0, R1] at r1 ⊢
      simp only [tick_loc, setLoc_loc, setArr_loc, Function.update_apply]
      simp only [show (0 : ℕ) ≠ 9 by decide, show (0 : ℕ) ≠ 22 by decide,
        show (1 : ℕ) ≠ 9 by decide, show (1 : ℕ) ≠ 22 by decide, if_false]
      rw [r1, s0B, s1B]
    · simpa [R0] using a1
    · simpa [R1] using b1
    · exact lay_tick (lay_tick (lay_setLoc (lay_tick (lay_store (lay_tick (lay_setLoc l1 22 _
          (by decide))) 7 idx 0 (Or.inl rfl))) 9 _ (by decide)))
    · intro i hi
      obtain ⟨x1, y1, z1⟩ := ar1 i hi
      simp only [AFAM, ATS, ARS] at x1 y1 z1 ⊢
      simp only [tick_arr, setLoc_arr, setArr_arr]
      refine ⟨?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by decide), x1]; simp [hsB]
      · rw [Function.update_self]
        by_cases hii : i = idx
        · subst hii
          have := hN.ts c
          simp only [ATS, cT, if_false] at this
          simp only [Function.update_self, hidx]; exact this.symm
        · rw [Function.update_of_ne hii, y1]; simp [hsB, Function.update_of_ne hii]
      · rw [Function.update_of_ne (by decide), z1]; simp [hsB]
    · simp only [tick_ops, setLoc_ops, setArr_ops] at o1 ⊢
      simp only [hsB, tick_ops, setLoc_ops, setArr_ops] at o1
      omega
    · simpa [hsB] using q1
    · intro i hi h22
      simp only [tick_loc, setLoc_loc, setArr_loc, Function.update_apply, h22, if_false]
      by_cases h9 : i = 9
      · subst h9; simp [hvt]
      · rw [if_neg h9, lC i hi]
        simp [hsB, Function.update_apply, h9, h22]
    · simp [dC, hsB]
  · refine iteF' (by decide) (by decide) (by simp only [VT, VL]; rw [hvt, hvl]; exact_mod_cast hTL) ?_
    have hBe : Below Φ E c₀ Lb (insert c T) R = ∅ := below_acc_empty Φ E c₀ Lb T R c cT (by omega)
    refine ⟨_, .skip _, ?_, fun i _ _ => rfl, rfl⟩
    rw [hBe]
    refine ⟨hN.r1, by simp, by simpa using hN.r0b, by simpa using hN.r1b, lay_tick hN.lay,
      fun i _ => ⟨rfl, rfl, rfl⟩, by simp, by simp⟩
def rejHL : Stmt := seqs [.add 22 17 21, .astore ARS 22 VO, .call PENUM, .add 22 17 21,
  .astore ARS 22 VZ]
theorem rej_part {Φ : CSP} {W Lt Lb : ℕ} {E T R : Finset (Fin Φ.m)} {c₀ : Fin Φ.m}
    {lev h d : ℕ} {s : St}
    (hN : NS Φ W Lt Lb E T R c₀ lev h s) (hd : Φ.m - T.card - R.card = d)
    (hne : (candSet Φ E T R).Nonempty) (c : Fin Φ.m) (hc : (candSet Φ E T R).min' hne = c)
    (h21 : s.loc 21 = c.val)
    (hbits : h + (∑ T' ∈ Below Φ E c₀ Lb T (insert c R), leafCost Φ Lb E c₀ T') + 2 ≤ W)
    (hdep : s.depth + d + (Lb + 2) * DP Φ < 2 ^ W)
    (hIH : ECl Φ W Lt Lb (d - 1)) :
    ∃ s', Exec Φ W procsHL rejHL s s' ∧
      SPost Φ Lb lev E c₀ (Below Φ E c₀ Lb T (insert c R)) h 4 d s s' ∧
      (∀ i, NR ≤ i → i ≠ 22 → s'.loc i = s.loc i) ∧ s'.depth = s.depth := by
  have hinv := reach_inv Φ hN.c0E hN.Lb1 hN.reach
  have hcC : c ∈ candSet Φ E T R := hc ▸ Finset.min'_mem _ hne
  obtain ⟨cE, cR, cT, -, -⟩ := (cand_iff' hinv.1 c).1 hcC
  have hTRc := d_pos hinv.2.2.1 c cT cR
  have hd1 : 1 ≤ d := by omega
  have hm := hN.lay.m
  have hz := hN.lay.z
  have ho := hN.lay.o
  have hvt := hN.vt
  have hvl := hN.vl
  have h17 := hN.l17
  simp only [VM, VZ, VO, VT, VL] at hm hz ho hvt hvl
  have hW := hN.cap
  have bidx : lev * Φ.m + c.val ≤ idxB Φ Lt := idx_le (by have := hN.levLb; omega) c.isLt.le
  simp only [rejHL, seqs_cons_cons, seqs_single, ARS, VO, VZ]
  set idx : ℕ := lev * Φ.m + c.val with hidx
  refine stp _ (xadd s (idx : ℤ) (by rw [h17, h21, hidx]; push_cast; ring)
    (blB hW _ (by positivity) (by exact_mod_cast bidx))) ?_
  refine stp _ (xastore _ idx 1 (by simp) (by simp [ho])) ?_
  set sB := ((((s.setLoc 22 idx).tick).setArr 8 idx 1).tick) with hsB
  have hcard : (insert c R).card = R.card + 1 := Finset.card_insert_of_notMem cR
  have pre : EnumPre Φ W Lt Lb E T (insert c R) c₀ lev h sB := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hN.c0E, hN.Lb1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hN.levLb, hW, hbits, ?_⟩
    · exact lay_tick (lay_store (lay_tick (lay_setLoc hN.lay 22 _ (by decide))) 8 idx 1 (Or.inr rfl))
    · exact setAt_of (setAt_other (s := (s.setLoc 22 idx).tick) (j' := 8) (i := idx) (z := 1)
        hN.fam (by decide)) rfl
    · exact setAt_of (setAt_other (s := (s.setLoc 22 idx).tick) (j' := 8) (i := idx) (z := 1)
        hN.ts (by decide)) rfl
    · exact setAt_of (setAt_set (s := (s.setLoc 22 idx).tick) hN.rs c cR) rfl
    · rw [← hc]; exact Reach.rej T R hne hN.reach
    · have := hN.vlev; simp only [VLEV] at this ⊢; simp [hsB, this]
    · have := hN.vc0; simp only [VC0] at this ⊢; simp [hsB, this]
    · simp only [VL]; simp [hsB, hvl]
    · simp only [VT]; simp [hsB, hvt]
    · simpa [hsB, R1] using hN.r1
    · simpa [hsB, R0] using hN.r0b
    · simpa [hsB, R1] using hN.r1b
    · simp only [hsB, tick_depth, setLoc_depth, setArr_depth, hcard]
      have : Φ.m - T.card - (R.card + 1) + 1 = d := by omega
      omega
  obtain ⟨sC, eC, pC, lC, dC⟩ := hIH E T (insert c R) c₀ lev h sB (by rw [hcard]; omega) pre
  refine stp _ eC ?_
  have c17 : sC.loc 17 = lev * Φ.m := by rw [lC 17 (by decide)]; simp [hsB, h17]
  have c21 : sC.loc 21 = c.val := by rw [lC 21 (by decide)]; simp [hsB, h21]
  have c10 : sC.loc 10 = 0 := by rw [lC 10 (by decide)]; simp [hsB, hz]
  refine stp _ (xadd sC (idx : ℤ) (by rw [c17, c21, hidx]; push_cast; ring)
    (blB hW _ (by positivity) (by exact_mod_cast bidx))) ?_
  refine ⟨_, xastore _ idx 0 (by simp) (by simp [c10]), ?_⟩
  obtain ⟨p1, r1, a1, b1, l1, ar1, o1, q1⟩ := pC
  rw [show d - 1 + 1 = d by omega] at o1
  have s0B : sB.loc 0 = s.loc 0 := by simp [hsB]
  have s1B : sB.loc 1 = s.loc 1 := by simp [hsB]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa [R1] using p1
  · simp only [R0, R1] at r1 ⊢
    simp only [tick_loc, setLoc_loc, setArr_loc, Function.update_apply]
    simp only [show (0 : ℕ) ≠ 22 by decide, show (1 : ℕ) ≠ 22 by decide, if_false]
    rw [r1, s0B, s1B]
  · simpa [R0] using a1
  · simpa [R1] using b1
  · exact lay_tick (lay_store (lay_tick (lay_setLoc l1 22 _ (by decide))) 8 idx 0 (Or.inr rfl))
  · intro i hi
    obtain ⟨x1, y1, z1⟩ := ar1 i hi
    simp only [AFAM, ATS, ARS] at x1 y1 z1 ⊢
    simp only [tick_arr, setLoc_arr, setArr_arr]
    refine ⟨?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by decide), x1]; simp [hsB]
    · rw [Function.update_of_ne (by decide), y1]; simp [hsB]
    · rw [Function.update_self]
      by_cases hii : i = idx
      · subst hii
        have := hN.rs c
        simp only [ARS, cR, if_false] at this
        simp only [Function.update_self, hidx]; exact this.symm
      · rw [Function.update_of_ne hii, z1]; simp [hsB, Function.update_of_ne hii]
  · simp only [tick_ops, setLoc_ops, setArr_ops] at o1 ⊢
    simp only [hsB, tick_ops, setLoc_ops, setArr_ops] at o1
    omega
  · simpa [hsB] using q1
  · intro i hi h22
    simp only [tick_loc, setLoc_loc, setArr_loc, Function.update_apply, h22, if_false]
    rw [lC i hi]
    simp [hsB, Function.update_apply, h22]
  · simp [dC, hsB]
theorem spost_final {Φ : CSP} {Lb lev : ℕ} {E : Finset (Fin Φ.m)} {c₀ : Fin Φ.m}
    {B : Finset (Finset (Fin Φ.m))} {h cst d p q : ℕ} {s sA sG sF : St}
    (hS : SPost Φ Lb lev E c₀ B h cst d sA sG)
    (e0 : sA.loc R0 = s.loc R0) (e1 : sA.loc R1 = s.loc R1) (ea : sA.arr = s.arr)
    (eo : sA.ops ≤ s.ops + p) (eq : sA.oracle = s.oracle)
    (f0 : sF.loc R0 = sG.loc R0) (f1 : sF.loc R1 = sG.loc R1) (fa : sF.arr = sG.arr)
    (fo : sF.ops = sG.ops + q) (fq : sF.oracle = sG.oracle) (fl : Lay Φ sF)
    (hc : p + cst + q ≤ Nn Φ) (hB : 1 ≤ B.card) : SPost Φ Lb lev E c₀ B h 0 (d + 1) s sF := by
  obtain ⟨p1, r1, a1, b1, _, ar1, o1, q1⟩ := hS
  refine ⟨f1 ▸ p1, by rw [f0, f1, r1, e0, e1], f0 ▸ a1, f1 ▸ b1, fl, fun i hi => ?_, ?_, ?_⟩
  · rw [fa, ← ea]; exact ar1 i hi
  · have e : (d + 1) * B.card * Nn Φ = d * B.card * Nn Φ + B.card * Nn Φ := by ring
    have hBN : Nn Φ ≤ B.card * Nn Φ := Nat.le_mul_of_pos_left _ hB
    rw [e]
    generalize B.card * NX Φ = x at o1 ⊢
    generalize d * B.card * Nn Φ = y at o1 ⊢
    generalize B.card * Nn Φ = z at hBN ⊢
    omega
  · omega
theorem enum_step {Φ : CSP} {W Lt Lb : ℕ} (hLeaf : LeafSpec Φ W Lt Lb) (d : ℕ)
    (hIH : ∀ d' < d, ECl Φ W Lt Lb d') : ECl Φ W Lt Lb d := by
  intro E T R c₀ lev h s hd pre
  obtain ⟨lay, fam, ts, rs, reach, c0E, Lb1, vlev, vc0, vl, vt, r1, r0b, r1b, levLb, cap, bits,
    dep⟩ := pre
  have hinv := reach_inv Φ c0E Lb1 reach
  have hBne := below_nonempty Φ c0E Lb1 reach
  have hm := lay.m
  simp only [VM] at hm
  have vlev' := vlev
  simp only [VLEV] at vlev'
  have bl17 : lev * Φ.m ≤ idxB Φ Lt := by
    have := idx_le (Φ := Φ) (Lt := Lt) (a := lev) (b := 0) (by omega) (Nat.zero_le _)
    simpa using this
  set s1 : St := { s with depth := s.depth + 1 } with hs1
  have lay1 : Lay Φ s1 := lay_of' lay (fun _ _ => rfl) (fun _ _ => rfl)
  have body : ∃ sF, Exec Φ W procsHL enumHL s1 sF ∧
      SPost Φ Lb lev E c₀ (Below Φ E c₀ Lb T R) h 0 (d + 1) s sF.tick ∧ sF.depth = s1.depth := by
    simp only [enumHL, seqs_cons_cons, seqs_single, ifPos, VZ, VLEV, VM]
    refine stp _ (xmul s1 ((lev * Φ.m : ℕ) : ℤ) (by simp [hs1, vlev', hm])
      (blB cap _ (by positivity) (by exact_mod_cast bl17))) ?_
    set sM := (s1.setLoc 17 ((lev * Φ.m : ℕ) : ℤ)).tick with hsM
    have frM : Fr s1 sM [17] := fr_set _ _ _
    obtain ⟨sA, eA, frA, fA, nA, oA⟩ := search_spec (E := E) (T := T) (R := R) cap
      (by omega) sM (lay_fr lay1 frM (by decide)) (setAt_of fam rfl) (setAt_of ts rfl)
      (setAt_of rs rfl) hinv.1 (by simp [hsM])
    refine stp _ eA ?_
    have fl := frA.2.2.2.2
    have a18 : ∀ i, i < 18 → i ≠ 17 → sA.loc i = s.loc i := by
      intro i hi h17
      rw [fl i (by simp [LS]; omega)]
      simp [hsM, hs1, Function.update_apply, h17]
    have aArr : sA.arr = s.arr := by rw [frA.2.1]; simp [hsM, hs1]
    have aOps : sA.ops ≤ s.ops + (1 + 64 * (Φ.m + 1) ^ 3) := by
      have : sM.ops = s.ops + 1 := by simp [hsM, hs1]
      omega
    have aOr : sA.oracle = s.oracle := by rw [frA.2.2.2.1]; simp [hsM, hs1]
    have aDep : sA.depth = s.depth + 1 := by rw [frA.2.2.1]; simp [hsM, hs1]
    have a17 : sA.loc 17 = lev * Φ.m := by rw [fl 17 (by simp [LS])]; simp [hsM]
    have layA : Lay Φ sA := lay_of' lay (fun j _ => by rw [aArr])
      (fun i hi => by rcases hi with rfl | rfl | rfl | rfl <;> exact a18 _ (by decide) (by decide))
    have nsA : NS Φ W Lt Lb E T R c₀ lev h sA :=
      ⟨layA, setAt_of fam aArr, setAt_of ts aArr, setAt_of rs aArr, reach, c0E, Lb1,
        by rw [a18 _ (by decide) (by decide)]; exact vlev,
        by rw [a18 _ (by decide) (by decide)]; exact vc0,
        by rw [a18 _ (by decide) (by decide)]; exact vl,
        by rw [a18 _ (by decide) (by decide)]; exact vt,
        by rw [a18 _ (by decide) (by decide)]; exact r1,
        by rw [a18 _ (by decide) (by decide)]; exact r0b,
        by rw [a18 _ (by decide) (by decide)]; exact r1b, levLb, cap, a17⟩
    have hz := lay.z
    simp only [VZ] at hz
    have aZ : sA.loc 10 = 0 := by rw [a18 _ (by decide) (by decide)]; exact hz
    by_cases hne : (candSet Φ E T R).Nonempty
    · obtain ⟨f18, f21⟩ := fA hne
      set c := (candSet Φ E T R).min' hne with hc
      refine iteT' (by decide) (by decide) (by rw [aZ, f18]; norm_num) ?_
      obtain ⟨hsplit, hdisj⟩ := below_split Φ E c₀ Lb T R c
      have hsum := Finset.sum_union hdisj (f := fun T' => leafCost Φ Lb E c₀ T')
      rw [← hsplit] at hsum
      have hdep' : sA.depth + d + (Lb + 2) * DP Φ < 2 ^ W := by rw [aDep]; omega
      have hcC := (cand_iff' (R := R) hinv.1 c).1 (Finset.min'_mem _ hne)
      have hTRc := d_pos hinv.2.2.1 c hcC.2.2.1 hcC.2.1
      have hd1 : d - 1 < d := by omega
      obtain ⟨sD, eD, pD, lD, dD⟩ := acc_part nsA hd hne c rfl f21 (by omega) hdep'
        (hIH (d - 1) hd1)
      refine stp _ eD ?_
      have arD := pD.2.2.2.2.2.1
      have nsD : NS Φ W Lt Lb E T R c₀ lev (h + ∑ T' ∈ Below Φ E c₀ Lb (insert c T) R,
          leafCost Φ Lb E c₀ T') sD :=
        ⟨pD.2.2.2.2.1, setAt_low nsA.fam (fun i hi => (arD i hi).1),
          setAt_low nsA.ts (fun i hi => (arD i hi).2.1),
          setAt_low nsA.rs (fun i hi => (arD i hi).2.2), reach, c0E, Lb1,
          by rw [lD _ (by decide) (by decide)]; exact nsA.vlev,
          by rw [lD _ (by decide) (by decide)]; exact nsA.vc0,
          by rw [lD _ (by decide) (by decide)]; exact nsA.vl,
          by rw [lD _ (by decide) (by decide)]; exact nsA.vt,
          pD.1, pD.2.2.1, pD.2.2.2.1, levLb, cap,
          by rw [lD _ (by decide) (by decide)]; exact a17⟩
      obtain ⟨sG, eG, pG, lG, dG⟩ := rej_part nsD hd hne c rfl
        (by rw [lD _ (by decide) (by decide)]; exact f21) (by omega) (by rw [dD]; exact hdep')
        (hIH (d - 1) hd1)
      refine ⟨_, eG, ?_, ?_⟩
      · have comp := spost_comp pD pG hdisj
        rw [← hsplit] at comp
        refine spost_final (p := 1 + 64 * (Φ.m + 1) ^ 3) (q := 2) comp
          (a18 _ (by decide) (by decide)) (a18 _ (by decide) (by decide)) aArr aOps aOr
          rfl rfl rfl rfl rfl (lay_tick (lay_tick pG.2.2.2.2.1)) (by simp [Nn]; omega)
          (Finset.card_pos.2 hBne)
      · simp [dG, dD, aDep, hs1]
    · have hemp : candSet Φ E T R = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
      have f18 := nA hemp
      refine iteF' (by decide) (by decide) (by rw [aZ, f18]; norm_num) ?_
      obtain ⟨hBT, hT2, hrej⟩ := below_leaf Φ c0E Lb1 reach hemp
      have bitsT : h + leafCost Φ Lb E c₀ T + 2 ≤ W := by
        rw [hBT, Finset.sum_singleton] at bits; exact bits
      have preL : LeafPre Φ W Lt Lb E T c₀ lev h sA :=
        ⟨layA, nsA.fam, nsA.ts, by rw [hrej]; exact nsA.rs, hT2, hinv.2.2.2.2, c0E, Lb1,
          nsA.vlev, nsA.vc0, nsA.vl, nsA.vt, a17, nsA.r1, nsA.r0b, nsA.r1b, levLb, cap, bitsT,
          by rw [aDep]; omega⟩
      obtain ⟨sL, eL, p1, r1L, a1, b1, l1, ar1, d1, o1, q1⟩ := hLeaf E T c₀ lev h sA preL
      refine ⟨_, eL, ?_, ?_⟩
      · have sp : SPost Φ Lb lev E c₀ {T} h 0 d sA sL := by
          refine ⟨p1, by rw [Finset.sum_singleton]; exact r1L, by rw [Finset.sum_singleton]; exact a1,
            by rw [Finset.sum_singleton]; exact b1, l1, ar1, ?_, by rw [Finset.sum_singleton]; exact q1⟩
          simp only [Finset.card_singleton, Finset.sum_singleton, one_mul, mul_one, NX]
          omega
        rw [hBT]
        refine spost_final (p := 1 + 64 * (Φ.m + 1) ^ 3) (q := 2) sp
          (a18 _ (by decide) (by decide)) (a18 _ (by decide) (by decide)) aArr aOps aOr
          rfl rfl rfl rfl rfl (lay_tick (lay_tick l1)) (by simp [Nn]; omega) (by simp)
      · simp [d1, aDep, hs1]
  obtain ⟨sF, eF, pF, dF⟩ := body
  refine ⟨retSt s sF, Exec.call PENUM enumHL s sF procs_enum (by omega) eF, ?_, ?_, ?_⟩
  · obtain ⟨p1, r1', a1, b1, l1, ar1, o1, q1⟩ := pF
    refine ⟨by simpa [retSt_loc, R1, NR] using p1, ?_, by simpa [retSt_loc, R0, NR] using a1,
      by simpa [retSt_loc, R1, NR] using b1, ?_, fun i hi => ar1 i hi, ?_, by simpa using q1⟩
    · simp only [retSt_loc, R0, R1, NR] at r1' ⊢
      simpa using r1'
    · refine lay_of' l1 (fun _ _ => rfl) (fun i hi => ?_)
      have hl := lay
      have hm' := l1.m; have hn' := l1.n; have hz' := l1.z; have ho' := l1.o
      rcases hi with rfl | rfl | rfl | rfl
      · rw [retSt_loc, if_neg (by decide)]; rw [hl.m]; exact hm'.symm
      · rw [retSt_loc, if_neg (by decide)]; rw [hl.n]; exact hn'.symm
      · rw [retSt_loc, if_neg (by decide)]; rw [hl.z]; exact hz'.symm
      · rw [retSt_loc, if_neg (by decide)]; rw [hl.o]; exact ho'.symm
    · simp only [retSt_ops]; simp only [tick_ops] at o1; omega
  · intro i hi; rw [retSt_loc, if_neg (by omega)]
  · rfl
theorem ecl_all {Φ : CSP} {W Lt Lb : ℕ} (hLeaf : LeafSpec Φ W Lt Lb) (d : ℕ) :
    ECl Φ W Lt Lb d := by
  induction d using Nat.strong_induction_on with
  | _ d ih => exact enum_step hLeaf d ih
theorem nn_le {Φ : CSP} {d : ℕ} (hd : d ≤ Φ.m) : (d + 1) * Nn Φ ≤ NX Φ := by
  unfold Nn NX
  have h1 : (d + 1) * (64 * (Φ.m + 1) ^ 3 + 16) ≤ (Φ.m + 1) * (64 * (Φ.m + 1) ^ 3 + 16) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : (Φ.m + 1) ^ 4 ≤ (Φ.m + Φ.n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h3 : 1 ≤ (Φ.m + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h4 : (Φ.m + 1) * (64 * (Φ.m + 1) ^ 3 + 16) ≤ 128 * (Φ.m + 1) ^ 4 := by
    have : (Φ.m + 1) ^ 4 = (Φ.m + 1) * (Φ.m + 1) ^ 3 := by ring
    rw [this]; nlinarith
  omega
theorem enum_of_leaf (Φ : CSP) (W Lt Lb : ℕ) (hLeaf : LeafSpec Φ W Lt Lb) : EnumSpec Φ W Lt Lb := by
  intro E T R c₀ lev h s pre
  obtain ⟨s', e, sp, hl, hd⟩ := ecl_all hLeaf (Φ.m - T.card - R.card) E T R c₀ lev h s rfl pre
  obtain ⟨p1, r1, a1, b1, l1, ar1, o1, q1⟩ := sp
  refine ⟨s', e, p1, r1, a1, b1, l1, ar1, hl, hd, ?_, q1⟩
  have hk := nn_le (Φ := Φ) (d := Φ.m - T.card - R.card) (by omega)
  have : (Φ.m - T.card - R.card + 1) * (Below Φ E c₀ Lb T R).card * Nn Φ ≤
      (Below Φ E c₀ Lb T R).card * NX Φ := by
    calc (Φ.m - T.card - R.card + 1) * (Below Φ E c₀ Lb T R).card * Nn Φ
        = (Below Φ E c₀ Lb T R).card * ((Φ.m - T.card - R.card + 1) * Nn Φ) := by ring
      _ ≤ (Below Φ E c₀ Lb T R).card * NX Φ := Nat.mul_le_mul_left _ hk
  omega
end CountingLLL.DetCount.HL
end


