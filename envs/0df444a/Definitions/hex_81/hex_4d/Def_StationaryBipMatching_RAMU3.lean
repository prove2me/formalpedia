-- Prove2me | Definitions.hex_81.hex_4d.Def_StationaryBipMatching_RAMU3
-- name    : StationaryBipMatching_RAMU3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T05:54:54.935396+00:00
-- url     : https://prove2.me/theorems/814d9437-0f89-5b5d-b2a0-e7d83d0b79fa
-- title:
--   Real-RAM library for Algorithm 3, part 3: proposal probabilities, proposal order, pivotal sampling, decision run
-- statement:
--   Library, part 3 of 3, for the real-RAM implementation of Algorithm 3 (AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Appendix E.1, p. 43).
--
--   After the oracle returns an optimal (TLPoff) solution $x$, the decision program computes
--   $$p_{i,j}=\frac{x_{i,j}/\gamma_j}{1-e^{-\lambda_i/\mu_i}}$$
--   for the arriving type $j$, sorts the available nodes in proposal order by computing ranks (number of nodes strictly before a node), runs sequential pivotal sampling exactly (the steps `psStep`/`psSettle` and the final pivot coin), keeping only the minimum selected position, and outputs the first proposer. The file proves the step-by-step correspondence of these loops with `pivotalSample` and `proposalOrder`, and the resulting run lemma: for every decision input the program halts within a polynomial number of steps, and on identity-sorted lists of available nodes its output is `proposalRule (pOff x)`.
--
--   **Formalization Note** Namespace `SBMRam`; imports part 2.
-- source:
--   AmaniHamedani-Aouad-Pollner-Saberi, arXiv:2411.08218v1, Appendix E.1 (Algorithm 3, p. 43), Section 2.2 (pivotal sampling, p. 6)

import Definitions.hex_df.hex_2a.Def_StationaryBipMatching_RAMU2
namespace SBMRam
open StationaryBipMatching
def insC : Cmd := .condN 34 2 (block [.natConst 34 1, .natCopy 35 37])
  (.condN 35 37 .skip (.atom (.natCopy 35 37)))
def ChosenRel (C : Finset ℕ) (t : Mem) : Prop :=
  if h : C.Nonempty then t.nat 34 = 1 ∧ t.nat 35 = C.min' h else t.nat 34 = 0
def PivRel : Option (ℕ × ℝ) → Mem → Prop
  | none, t => t.nat 32 = 0
  | some (i, a), t => t.nat 32 = 1 ∧ t.nat 33 = i ∧ t.real 25 = a
def PSRel (s : PSState) (t : Mem) : Prop := PivRel s.pivot t ∧ ChosenRel s.chosen t
lemma insert_spec (C : Finset ℕ) (i : ℕ) (t : Mem) (h2 : t.nat 2 = 0) (hC : ChosenRel C t)
    (h37 : t.nat 37 = i) :
    ∃ t', Ev insC t t' 4 ∧ ChosenRel (insert i C) t' ∧ (∀ r, r ≠ 34 → r ≠ 35 → t'.nat r = t.nat r) ∧
      t'.real = t.real := by
  unfold ChosenRel at hC
  by_cases hne : C.Nonempty
  · rw [dif_pos hne] at hC
    have hno : ¬ t.nat 34 ≤ t.nat 2 := by rw [hC.1, h2]; omega
    by_cases hle : t.nat 35 ≤ t.nat 37
    · refine ⟨t, Ev.mono (Ev.noN hno (Ev.yesN hle Ev.skip)) (by norm_num), ?_, fun _ _ _ => rfl, rfl⟩
      rw [ChosenRel, dif_pos (Finset.insert_nonempty _ _), Finset.min'_insert _ _ hne]
      refine ⟨hC.1, ?_⟩
      rw [← hC.2, ← h37, min_eq_right hle]
    · refine ⟨exec (.natCopy 35 37) t, Ev.mono (Ev.noN hno (Ev.noN hle (Ev.atom trivial))) (by norm_num),
        ?_, ?_, rfl⟩
      · rw [ChosenRel, dif_pos (Finset.insert_nonempty _ _), Finset.min'_insert _ _ hne]
        simp only [exec, Mem.N_nat, Function.update_self, ne_eq, OfNat.ofNat_ne_one, not_false_eq_true,
          Function.update_of_ne, Nat.reduceEqDiff]
        refine ⟨hC.1, ?_⟩
        rw [← hC.2, ← h37, min_eq_left (by omega)]
      · intro r a b; simp [exec, Function.update_apply, b]
  · rw [dif_neg hne] at hC
    have hyes : t.nat 34 ≤ t.nat 2 := by rw [hC, h2]
    obtain rfl : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    refine ⟨execList [.natConst 34 1, .natCopy 35 37] t, Ev.mono (Ev.yesN hyes (Ev.blk (by decide) t))
      (by norm_num), ?_, ?_, rfl⟩
    · rw [ChosenRel, dif_pos (Finset.insert_nonempty _ _)]
      simp [execList, exec, Function.update_apply, h37]
    · intro r a b; simp [execList, exec, Function.update_apply, a, b]
def selC : Cmd := .seq (.atom (.natCopy 37 36)) (.seq insC (.atom (.natConst 32 0)))
def dropC : Cmd := .atom (.natConst 32 0)
def pivC : Cmd := block [.natConst 32 1, .natCopy 33 36, .realCopy 25 28]
def zchk : Cmd := .condR 28 19 (.condR 19 28 dropC pivC) pivC
def setC : Cmd := .condR 28 29 (.condR 29 28 selC zchk) zchk
lemma piv_spec (C : Finset ℕ) (i : ℕ) (a : ℝ) (t : Mem) (hC : ChosenRel C t) (h36 : t.nat 36 = i)
    (h28 : t.real 28 = a) :
    PSRel ⟨some (i, a), C⟩ (execList [.natConst 32 1, .natCopy 33 36, .realCopy 25 28] t) ∧
    (∀ r, r ≠ 32 → r ≠ 33 → (execList [.natConst 32 1, .natCopy 33 36, .realCopy 25 28] t).nat r = t.nat r) ∧
    (∀ r, r ≠ 25 → (execList [.natConst 32 1, .natCopy 33 36, .realCopy 25 28] t).real r = t.real r) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp [PivRel, execList, exec, Function.update_apply, h36, h28]
  · unfold ChosenRel at hC ⊢
    split_ifs at hC ⊢ <;> simp_all [execList, exec, Function.update_apply]
  · intro r a b; simp [execList, exec, Function.update_apply, a, b]
  · intro r a; simp [execList, exec, Function.update_apply, a]
lemma zchk_spec (C : Finset ℕ) (i : ℕ) (a : ℝ) (t : Mem) (h19 : t.real 19 = 0) (hC : ChosenRel C t)
    (h36 : t.nat 36 = i) (h28 : t.real 28 = a) (ha : a ≠ 1) :
    ∃ t', Ev zchk t t' 7 ∧ PSRel (psSettle C i a) t' ∧
      (∀ r, r ≠ 32 → r ≠ 33 → t'.nat r = t.nat r) ∧ (∀ r, r ≠ 25 → t'.real r = t.real r) := by
  by_cases h0 : a = 0
  · subst h0
    have e : psSettle C i 0 = ⟨none, C⟩ := by simp [psSettle]
    rw [e]
    refine ⟨exec (.natConst 32 0) t, Ev.mono (Ev.yesR (by rw [h28, h19]) (Ev.yesR (by rw [h28, h19])
      (Ev.atom trivial))) (by norm_num), ⟨?_, ?_⟩, ?_, ?_⟩
    · simp [PivRel, exec]
    · unfold ChosenRel at hC ⊢
      split_ifs at hC ⊢ <;> simp_all [exec, Function.update_apply]
    · intro r a b; simp [exec, Function.update_apply, a]
    · intro r _; rfl
  · have e : psSettle C i a = ⟨some (i, a), C⟩ := by simp [psSettle, ha, h0]
    rw [e]
    obtain ⟨p1, p2, p3⟩ := piv_spec C i a t hC h36 h28
    refine ⟨_, ?_, p1, p2, p3⟩
    by_cases hle : t.real 28 ≤ t.real 19
    · have hlt : ¬ t.real 19 ≤ t.real 28 := by
        rw [h28, h19] at hle ⊢; intro h; exact h0 (le_antisymm hle h)
      exact Ev.mono (Ev.yesR hle (Ev.noR hlt (Ev.blk (by decide) t))) (by norm_num)
    · exact Ev.mono (Ev.noR hle (Ev.blk (by decide) t)) (by norm_num)
lemma settle_spec (C : Finset ℕ) (i : ℕ) (a : ℝ) (t : Mem) (h2 : t.nat 2 = 0) (h29 : t.real 29 = 1)
    (h19 : t.real 19 = 0) (hC : ChosenRel C t) (h36 : t.nat 36 = i) (h28 : t.real 28 = a) :
    ∃ t', Ev setC t t' 12 ∧ PSRel (psSettle C i a) t' ∧
      (∀ r, r ≠ 32 → r ≠ 33 → r ≠ 34 → r ≠ 35 → r ≠ 37 → t'.nat r = t.nat r) ∧
      (∀ r, r ≠ 25 → t'.real r = t.real r) := by
  by_cases h1 : a = 1
  · subst h1
    have e : psSettle C i 1 = ⟨none, insert i C⟩ := by simp [psSettle]
    rw [e]
    set t1 := exec (.natCopy 37 36) t with ht1
    obtain ⟨t2, e2, c2, f2, r2⟩ := insert_spec C i t1 (by simp [t1, exec, h2])
      (by unfold ChosenRel at hC ⊢; split_ifs at hC ⊢ <;> simp_all [t1, exec, Function.update_apply])
      (by simp [t1, exec, h36])
    refine ⟨exec (.natConst 32 0) t2, Ev.mono (Ev.yesR (by rw [h28, h29]) (Ev.yesR (by rw [h28, h29])
      (Ev.seq (Ev.atom trivial) (Ev.seq e2 (Ev.atom trivial))))) (by norm_num), ⟨?_, ?_⟩, ?_, ?_⟩
    · simp [PivRel, exec]
    · unfold ChosenRel at c2 ⊢
      split_ifs at c2 ⊢ <;> simp_all [exec, Function.update_apply]
    · intro r a b c d e
      simp only [exec, Mem.N_nat, Function.update_of_ne a]
      rw [f2 r c d]; simp [t1, exec, Function.update_apply, e]
    · intro r _; simp [exec, r2, t1]
  · obtain ⟨t', e', p', f', r'⟩ := zchk_spec C i a t h19 hC h36 h28 h1
    refine ⟨t', ?_, p', fun r a b _ _ _ => f' r a b, r'⟩
    by_cases hle : t.real 28 ≤ t.real 29
    · have hlt : ¬ t.real 29 ≤ t.real 28 := by
        rw [h28, h29] at hle ⊢; intro h; exact h1 (le_antisymm hle h)
      exact Ev.mono (Ev.yesR hle (Ev.noR hlt e')) (by norm_num)
    · exact Ev.mono (Ev.noR hle e') (by norm_num)
lemma ChosenRel.congr {C : Finset ℕ} {t t' : Mem} (h : ChosenRel C t) (h34 : t'.nat 34 = t.nat 34)
    (h35 : t'.nat 35 = t.nat 35) : ChosenRel C t' := by
  unfold ChosenRel at h ⊢; rw [h34, h35]; exact h
lemma argset_spec (C : Finset ℕ) (i : ℕ) (a : ℝ) (X Y : ℕ) (t : Mem) (hY : Y ≠ 28) (h2 : t.nat 2 = 0)
    (h29 : t.real 29 = 1) (h19 : t.real 19 = 0) (hC : ChosenRel C t) (hX : t.nat X = i) (hYv : t.real Y = a) :
    ∃ t', Ev (.seq (block [.natCopy 36 X, .realCopy 28 Y]) setC) t t' 14 ∧ PSRel (psSettle C i a) t' ∧
      (∀ r, r ≠ 32 → r ≠ 33 → r ≠ 34 → r ≠ 35 → r ≠ 36 → r ≠ 37 → t'.nat r = t.nat r) ∧
      (∀ r, r ≠ 25 → r ≠ 28 → t'.real r = t.real r) := by
  set t1 := execList [.natCopy 36 X, .realCopy 28 Y] t with ht1
  have n1 : ∀ r, r ≠ 36 → t1.nat r = t.nat r := fun r hr => by simp [t1, execList, exec, Function.update_apply, hr]
  have r1 : ∀ r, r ≠ 28 → t1.real r = t.real r := fun r hr => by
    simp [t1, execList, exec, Function.update_apply, hr]
  obtain ⟨t', e', p', f', g'⟩ := settle_spec C i a t1 (by rw [n1 2 (by decide), h2])
    (by rw [r1 29 (by decide), h29]) (by rw [r1 19 (by decide), h19])
    (hC.congr (n1 34 (by decide)) (n1 35 (by decide))) (by simp [t1, execList, exec, hX])
    (by simp [t1, execList, exec, hYv])
  refine ⟨t', Ev.mono (Ev.seq (Ev.blk (by rfl) t) e') (by norm_num), p', ?_, ?_⟩
  · intro r a b c d e f; rw [f' r a b c d f, n1 r e]
  · intro r a b; rw [g' r a, r1 r b]
def lowC : Cmd := .seq (.atom (.realDiv 22 25 24))
  (.condR 22 27 (.seq (block [.natCopy 36 20, .realCopy 28 24]) setC) (.seq (block [.natCopy 36 33, .realCopy 28 24]) setC))
def highC : Cmd := .seq (block [.realSub 21 23 26, .realConst 20 2, .realSub 20 20 25, .realSub 20 20 26,
    .realDiv 22 21 20, .realSub 24 24 23])
  (.condR 22 27 (.seq (.atom (.natCopy 37 20)) (.seq insC (.seq (block [.natCopy 36 33, .realCopy 28 24]) setC)))
    (.seq (.atom (.natCopy 37 33)) (.seq insC (.seq (block [.natCopy 36 20, .realCopy 28 24]) setC))))
def pivotC : Cmd := .seq (block [.realAdd 24 25 26, .realConst 23 1]) (.condR 24 23 lowC highC)
def stepC : Cmd := .condN 32 2 (.seq (block [.natCopy 36 20, .realCopy 28 26]) setC) pivotC
lemma ins_then (C D : Finset ℕ) (i : ℕ) (a : ℝ) (X Y Z : ℕ) (t : Mem) (hY : Y ≠ 28) (hZ : Z ≠ 37)
    (hX37 : X ≠ 37) (h2 : t.nat 2 = 0) (h29 : t.real 29 = 1) (h19 : t.real 19 = 0) (hC : ChosenRel C t)
    (hD : D = insert (t.nat Z) C) (hX : t.nat X = i) (hYv : t.real Y = a)
    (hX34 : X ≠ 34) (hX35 : X ≠ 35) :
    ∃ t', Ev (.seq (.atom (.natCopy 37 Z)) (.seq insC (.seq (block [.natCopy 36 X, .realCopy 28 Y]) setC)))
      t t' 19 ∧ PSRel (psSettle D i a) t' ∧
      (∀ r, r ≠ 32 → r ≠ 33 → r ≠ 34 → r ≠ 35 → r ≠ 36 → r ≠ 37 → t'.nat r = t.nat r) ∧
      (∀ r, r ≠ 25 → r ≠ 28 → t'.real r = t.real r) := by
  set t1 := exec (.natCopy 37 Z) t with ht1
  have n1 : ∀ r, r ≠ 37 → t1.nat r = t.nat r := fun r hr => by simp [t1, exec, Function.update_apply, hr]
  obtain ⟨t2, e2, c2, f2, r2⟩ := insert_spec C (t.nat Z) t1 (by rw [n1 2 (by decide), h2])
    (hC.congr (n1 34 (by decide)) (n1 35 (by decide))) (by simp [t1, exec])
  obtain ⟨t', e', p', f', g'⟩ := argset_spec D i a X Y t2 hY (by rw [f2 2 (by decide) (by decide), n1 2 (by decide), h2])
    (by rw [r2]; exact h29) (by rw [r2]; exact h19) (hD ▸ c2)
    (by rw [f2 X hX34 hX35, n1 X hX37, hX]) (by rw [r2]; exact hYv)
  refine ⟨t', Ev.mono (Ev.seq (Ev.atom trivial) (Ev.seq e2 e')) (by norm_num), p', ?_, ?_⟩
  · intro r a b c d e f; rw [f' r a b c d e f, f2 r c d, n1 r f]
  · intro r a b; rw [g' r a b, r2]; simp [t1, exec]
lemma step_spec (s : PSState) (l : ℕ) (v u : ℝ) (t : Mem) (h2 : t.nat 2 = 0) (h29 : t.real 29 = 1)
    (h19 : t.real 19 = 0) (hl : t.nat 20 = l) (hv : t.real 26 = v) (hu : t.real 27 = u) (hR : PSRel s t) :
    ∃ t', Ev stepC t t' 40 ∧ PSRel (psStep s l v u) t' ∧ (∀ r, (r < 32 ∨ 38 ≤ r) → t'.nat r = t.nat r) ∧
      (∀ r, (r < 20 ∨ 29 ≤ r) → t'.real r = t.real r) := by
  obtain ⟨hP, hC⟩ := hR
  rcases hpv : s.pivot with _ | ⟨i, a⟩
  · rw [hpv] at hP
    have e : psStep s l v u = psSettle s.chosen l v := by simp [psStep, hpv]
    rw [e]
    obtain ⟨t', e', p', f', g'⟩ := argset_spec s.chosen l v 20 26 t (by decide) h2 h29 h19 hC hl hv
    refine ⟨t', Ev.mono (Ev.yesN (by simp only [PivRel] at hP; rw [hP, h2]) e') (by norm_num), p', ?_, ?_⟩
    · intro r hr; exact f' r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · intro r hr; exact g' r (by omega) (by omega)
  · rw [hpv] at hP
    obtain ⟨h32, h33, h25⟩ := hP
    have hno : ¬ t.nat 32 ≤ t.nat 2 := by rw [h32, h2]; omega
    set t1 := execList [.realAdd 24 25 26, .realConst 23 1] t with ht1
    have n1 : t1.nat = t.nat := by simp [t1, execList, exec]
    have r1 : ∀ r, r ≠ 23 → r ≠ 24 → t1.real r = t.real r := fun r a b => by
      simp [t1, execList, exec, Function.update_apply, a, b]
    have t24 : t1.real 24 = a + v := by simp [t1, execList, exec, h25, hv]
    have t23 : t1.real 23 = 1 := by simp [t1, execList, exec]
    have c1 : ChosenRel s.chosen t1 := hC.congr (by rw [n1]) (by rw [n1])
    have e1 := Ev.blk (l := [.realAdd 24 25 26, .realConst 23 1]) (by decide) t
    by_cases hlo : a + v ≤ 1
    · set t2 := exec (.realDiv 22 25 24) t1 with ht2
      have n2 : t2.nat = t.nat := by simp [t2, exec, n1]
      have r2 : ∀ r, r ≠ 22 → r ≠ 23 → r ≠ 24 → t2.real r = t.real r := fun r a b c => by
        simp [t2, exec, Function.update_apply, a]; exact r1 r b c
      have t22 : t2.real 22 = a / (a + v) := by
        simp [t2, exec, t24]; rw [r1 25 (by decide) (by decide), h25]
      have c2 : ChosenRel s.chosen t2 := hC.congr (by rw [n2]) (by rw [n2])
      have t2_24 : t2.real 24 = a + v := by simp [t2, exec, Function.update_apply, t24]
      have h2' : t2.nat 2 = 0 := by rw [n2, h2]
      have h29' : t2.real 29 = 1 := by rw [r2 29 (by decide) (by decide) (by decide), h29]
      have h19' : t2.real 19 = 0 := by rw [r2 19 (by decide) (by decide) (by decide), h19]
      by_cases hq : t2.real 22 ≤ t2.real 27
      · have hq' : ¬ u < a / (a + v) := by
          rw [t22, r2 27 (by decide) (by decide) (by decide), hu] at hq; exact not_lt.mpr hq
        have e : psStep s l v u = psSettle s.chosen l (a + v) := by simp [psStep, hpv, hlo, hq']
        rw [e]
        obtain ⟨t', e', p', f', g'⟩ := argset_spec s.chosen l (a+v) 20 24 t2 (by decide) h2' h29' h19' c2
          (by rw [n2, hl]) t2_24
        refine ⟨t', Ev.mono (Ev.noN hno (Ev.seq e1 (Ev.yesR (by rw [t24, t23]; exact hlo)
          (Ev.seq (Ev.atom trivial) (Ev.yesR hq e'))))) (by norm_num), p', ?_, ?_⟩
        · intro r hr; rw [f' r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), n2]
        · intro r hr; rw [g' r (by omega) (by omega), r2 r (by omega) (by omega) (by omega)]
      · have hq' : u < a / (a + v) := by
          rw [t22, r2 27 (by decide) (by decide) (by decide), hu] at hq; exact not_le.mp hq
        have e : psStep s l v u = psSettle s.chosen i (a + v) := by simp [psStep, hpv, hlo, hq']
        rw [e]
        obtain ⟨t', e', p', f', g'⟩ := argset_spec s.chosen i (a+v) 33 24 t2 (by decide) h2' h29' h19' c2
          (by rw [n2, h33]) t2_24
        refine ⟨t', Ev.mono (Ev.noN hno (Ev.seq e1 (Ev.yesR (by rw [t24, t23]; exact hlo)
          (Ev.seq (Ev.atom trivial) (Ev.noR hq e'))))) (by norm_num), p', ?_, ?_⟩
        · intro r hr; rw [f' r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), n2]
        · intro r hr; rw [g' r (by omega) (by omega), r2 r (by omega) (by omega) (by omega)]
    · set L6 : List Instr := [.realSub 21 23 26, .realConst 20 2, .realSub 20 20 25, .realSub 20 20 26,
        .realDiv 22 21 20, .realSub 24 24 23] with hL6
      set t2 := execList L6 t1 with ht2
      have n2 : t2.nat = t.nat := by simp [t2, L6, execList, exec, n1]
      have r2 : ∀ r, r < 20 ∨ 25 ≤ r → t2.real r = t.real r := fun r hr => by
        simp (disch := omega) only [t2, L6, execList, exec, Mem.R_real, Mem.R_nat, Function.update_of_ne]
        exact r1 r (by omega) (by omega)
      have t22 : t2.real 22 = (1 - v) / (2 - a - v) := by
        simp [t2, L6, execList, exec, Function.update_apply, t23, r1 26 (by decide) (by decide),
          r1 25 (by decide) (by decide), hv, h25]
      have t2_24 : t2.real 24 = a + v - 1 := by
        simp [t2, L6, execList, exec, Function.update_apply, t23, t24]
      have c2 : ChosenRel s.chosen t2 := hC.congr (by rw [n2]) (by rw [n2])
      have h2' : t2.nat 2 = 0 := by rw [n2, h2]
      have h29' : t2.real 29 = 1 := by rw [r2 29 (by omega), h29]
      have h19' : t2.real 19 = 0 := by rw [r2 19 (by omega), h19]
      have e2 := Ev.blk (l := L6) (by decide) t1
      by_cases hq : t2.real 22 ≤ t2.real 27
      · have hq' : ¬ u < (1 - v) / (2 - a - v) := by
          rw [t22, r2 27 (by omega), hu] at hq; exact not_lt.mpr hq
        have e : psStep s l v u = psSettle (insert l s.chosen) i (a + v - 1) := by
          simp [psStep, hpv, hlo, hq']
        rw [e]
        obtain ⟨t', e', p', f', g'⟩ := ins_then s.chosen (insert l s.chosen) i (a+v-1) 33 24 20 t2 (by decide)
          (by decide) (by decide) h2' h29' h19' c2 (by rw [n2, hl]) (by rw [n2, h33]) t2_24 (by decide) (by decide)
        refine ⟨t', Ev.mono (Ev.noN hno (Ev.seq e1 (Ev.noR (by rw [t24, t23]; exact hlo)
          (Ev.seq e2 (Ev.yesR hq e'))))) (by simp [hL6]), p', ?_, ?_⟩
        · intro r hr; rw [f' r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), n2]
        · intro r hr; rw [g' r (by omega) (by omega), r2 r (by omega)]
      · have hq' : u < (1 - v) / (2 - a - v) := by
          rw [t22, r2 27 (by omega), hu] at hq; exact not_le.mp hq
        have e : psStep s l v u = psSettle (insert i s.chosen) l (a + v - 1) := by
          simp [psStep, hpv, hlo, hq']
        rw [e]
        obtain ⟨t', e', p', f', g'⟩ := ins_then s.chosen (insert i s.chosen) l (a+v-1) 20 24 33 t2 (by decide)
          (by decide) (by decide) h2' h29' h19' c2 (by rw [n2, h33]) (by rw [n2, hl]) t2_24 (by decide) (by decide)
        refine ⟨t', Ev.mono (Ev.noN hno (Ev.seq e1 (Ev.noR (by rw [t24, t23]; exact hlo)
          (Ev.seq e2 (Ev.noR hq e'))))) (by simp [hL6]), p', ?_, ?_⟩
        · intro r hr; rw [f' r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), n2]
        · intro r hr; rw [g' r (by omega) (by omega), r2 r (by omega)]
lemma PSRel.congr {s : PSState} {t t' : Mem} (h : PSRel s t) (h32 : t'.nat 32 = t.nat 32)
    (h33 : t'.nat 33 = t.nat 33) (h34 : t'.nat 34 = t.nat 34) (h35 : t'.nat 35 = t.nat 35)
    (h25 : t'.real 25 = t.real 25) : PSRel s t' := by
  obtain ⟨hp, hc⟩ := h
  refine ⟨?_, hc.congr h34 h35⟩
  rcases hpv : s.pivot with _ | ⟨i, a⟩ <;> rw [hpv] at hp <;> simp only [PivRel] at hp ⊢
  · rw [h32, hp]
  · rw [h32, h33, h25]; exact hp
def loadVU : List Instr := [.natAdd 26 17 20, .natLoad 26 26, .natAdd 26 26 16, .natLoad 26 26, .natAdd 26 26 19,
  .realLoad 26 26, .natAdd 27 9 11, .natAdd 27 27 6, .natAdd 27 27 20, .realLoad 27 27]
def pivInit : Cmd := block [.natConst 32 0, .natConst 34 0, .realConst 29 1, .realConst 19 0]
def pivLoop : Cmd := forC 20 6 (.seq (block loadVU) stepC)
def pivFinal : Cmd := .seq (block [.natAdd 27 9 11, .natAdd 27 27 6, .natAdd 27 27 6, .realLoad 27 27])
  (.condN 32 2 .skip (.condR 25 27 .skip (.seq (.atom (.natCopy 37 33)) insC)))
def outC : Cmd := .condN 34 2 (.atom (.natConst 0 0)) (block [.natAdd 26 17 35, .natLoad 26 26, .natAdd 0 26 1])
def pivPhase : Cmd := .seq pivInit (.seq pivLoop (.seq pivFinal outC))
noncomputable def psFold (p : List ℝ) (u : ℕ → ℝ) (n : ℕ) : PSState :=
  (p.zipIdx.take n).foldl (fun s vi => psStep s vi.2 vi.1 (u vi.2)) (⟨none, ∅⟩ : PSState)
lemma psFold_succ (p : List ℝ) (u : ℕ → ℝ) (n : ℕ) (hn : n < p.length) :
    psFold p u (n+1) = psStep (psFold p u n) n p[n] (u n) := by
  have hlt : n < p.zipIdx.length := by simp; omega
  unfold psFold
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hlt]
  simp [List.getElem_zipIdx]
lemma pivotalSample_eq (p : List ℝ) (u : ℕ → ℝ) : pivotalSample p u =
    match (psFold p u p.length).pivot with
    | none => (psFold p u p.length).chosen
    | some (i, a) => if u p.length < a then insert i (psFold p u p.length).chosen
        else (psFold p u p.length).chosen := by
  unfold pivotalSample psFold
  rw [List.take_of_length_le (by simp)]
  rfl
theorem pivPhase_spec (p : List ℝ) (u : ℕ → ℝ) (t : Mem) (HR lenR NB SA PA : ℕ)
    (h1 : t.nat 1 = 1) (h2 : t.nat 2 = 0) (h6 : t.nat 6 = p.length) (h9 : t.nat 9 = HR) (h11 : t.nat 11 = lenR)
    (h16 : t.nat 16 = NB) (h17 : t.nat 17 = SA) (h19 : t.nat 19 = PA) (hSA : 38 ≤ SA) (hNB : 38 ≤ NB)
    (hPA : 30 ≤ PA) (hHR : 30 ≤ HR)
    (hp : ∀ l (h : l < p.length), t.real (PA + t.nat (NB + t.nat (SA + l))) = p[l])
    (hu : ∀ l, l ≤ p.length → t.real (HR + lenR + p.length + l) = u l) :
    ∃ t', Ev pivPhase t t' (p.length * 63 + 40) ∧
      t'.nat 0 = (if h : (pivotalSample p u).Nonempty then t.nat (SA + (pivotalSample p u).min' h) + 1 else 0) := by
  set n := p.length with hn
  set s0 := execList [.natConst 32 0, .natConst 34 0, .realConst 29 1, .realConst 19 0] t with hs0
  have e0 := Ev.blk (l := [.natConst 32 0, .natConst 34 0, .realConst 29 1, .realConst 19 0]) (by decide) t
  have n0 : ∀ r, r ≠ 32 → r ≠ 34 → s0.nat r = t.nat r := fun r a b => by
    simp [s0, execList, exec, Function.update_apply, a, b]
  have r0 : ∀ r, r ≠ 29 → r ≠ 19 → s0.real r = t.real r := fun r a b => by
    simp [s0, execList, exec, Function.update_apply, a, b]
  have s0_29 : s0.real 29 = 1 := by simp [s0, execList, exec, Function.update_apply]
  have s0_19 : s0.real 19 = 0 := by simp [s0, execList, exec, Function.update_apply]
  have s0R : PSRel (psFold p u 0) s0 := by
    refine ⟨?_, ?_⟩ <;> simp [psFold, PivRel, ChosenRel, s0, execList, exec, Function.update_apply]
  obtain ⟨t1, e1, ⟨R1, a2, a29, a19, nf1, rf1⟩, -, -, -⟩ := Ev.forC (c := 20) (b := 6) (N := n) (K := 50)
    (body := .seq (block loadVU) stepC)
    (fun l w => PSRel (psFold p u l) w ∧ w.nat 2 = 0 ∧ w.real 29 = 1 ∧ w.real 19 = 0 ∧
      (∀ r, (r < 20 ∨ 38 ≤ r) → w.nat r = s0.nat r) ∧ (∀ r, (r < 19 ∨ 30 ≤ r) → w.real r = s0.real r)) s0
    (by decide) (by decide) (by rw [n0 6 (by decide) (by decide), h6]) (by rw [n0 1 (by decide) (by decide), h1])
    ⟨s0R.congr (by simp [Function.update_apply]) (by simp [Function.update_apply])
      (by simp [Function.update_apply]) (by simp [Function.update_apply]) rfl,
     by simp [Function.update_apply, n0 2 (by decide) (by decide), h2], s0_29, s0_19,
     fun r hr => by simp [Function.update_apply]; intro h; omega, fun r _ => rfl⟩
    (by
      intro l hl w ⟨R, w2, w29, w19, nf, rf⟩ hc hb w1
      have wn : ∀ r, (r < 20 ∨ 38 ≤ r) → r ≠ 32 → r ≠ 34 → w.nat r = t.nat r := fun r hr a b => by
        rw [nf r hr, n0 r a b]
      have wr : ∀ r, (r < 19 ∨ 30 ≤ r) → w.real r = t.real r := fun r hr => by
        rw [rf r hr, r0 r (by omega) (by omega)]
      set w1' := execList loadVU w with hw1'
      have eL := Ev.blk (l := loadVU) (by decide) w
      have m1 : ∀ r, r ≠ 26 → r ≠ 27 → w1'.nat r = w.nat r := fun r a b => by
        simp [w1', loadVU, execList, exec, Function.update_apply, a, b]
      have q1 : ∀ r, r ≠ 26 → r ≠ 27 → w1'.real r = w.real r := fun r a b => by
        simp [w1', loadVU, execList, exec, Function.update_apply, a, b]
      have hw17 : w.nat 17 = SA := by rw [wn 17 (by omega) (by decide) (by decide), h17]
      have hw16 : w.nat 16 = NB := by rw [wn 16 (by omega) (by decide) (by decide), h16]
      have hw19 : w.nat 19 = PA := by rw [wn 19 (by omega) (by decide) (by decide), h19]
      have hw9 : w.nat 9 = HR := by rw [wn 9 (by omega) (by decide) (by decide), h9]
      have hw11 : w.nat 11 = lenR := by rw [wn 11 (by omega) (by decide) (by decide), h11]
      have hpos : w.nat (SA + l) = t.nat (SA + l) := wn _ (by omega) (by omega) (by omega)
      have hty : w.nat (t.nat (SA + l) + NB) = t.nat (NB + t.nat (SA + l)) := by
        rw [Nat.add_comm]; exact wn _ (by omega) (by omega) (by omega)
      have v26 : w1'.real 26 = p[l] := by
        simp (disch := omega) only [w1', loadVU, execList, exec, Mem.N_nat, Mem.R_real, Mem.N_real, Mem.R_nat,
          Function.update_self, Function.update_of_ne, upd_eq', hw17, hw16, hw19, hc, hpos, hty]
        rw [wr _ (by omega), Nat.add_comm]
        exact hp l hl
      have u27 : w1'.real 27 = u l := by
        simp (disch := omega) only [w1', loadVU, execList, exec, Mem.N_nat, Mem.R_real, Mem.N_real, Mem.R_nat,
          Function.update_self, Function.update_of_ne, upd_eq', hw9, hw11, hc, hb]
        rw [wr _ (by omega)]
        exact hu l (by omega)
      obtain ⟨t', e', R', nf', rf'⟩ := step_spec (psFold p u l) l p[l] (u l) w1'
        (by rw [m1 2 (by decide) (by decide), w2]) (by rw [q1 29 (by decide) (by decide), w29])
        (by rw [q1 19 (by decide) (by decide), w19]) (by rw [m1 20 (by decide) (by decide), hc]) v26 u27
        (R.congr (m1 32 (by decide) (by decide)) (m1 33 (by decide) (by decide)) (m1 34 (by decide) (by decide))
          (m1 35 (by decide) (by decide)) (q1 25 (by decide) (by decide)))
      have tn : ∀ r, (r < 26 ∨ 38 ≤ r) → t'.nat r = w.nat r := fun r hr => by
        rw [nf' r (by omega), m1 r (by omega) (by omega)]
      refine ⟨t', Ev.mono (Ev.seq eL e') (by simp [loadVU]), by rw [tn 20 (by omega), hc],
        by rw [tn 6 (by omega), hb], by rw [tn 1 (by omega), w1], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [psFold_succ p u l hl]
        exact R'.congr (by simp [Function.update_apply]) (by simp [Function.update_apply])
          (by simp [Function.update_apply]) (by simp [Function.update_apply]) rfl
      · simp [Function.update_apply]; rw [tn 2 (by omega), w2]
      · simp; rw [rf' 29 (by omega), q1 29 (by decide) (by decide), w29]
      · simp; rw [rf' 19 (by omega), q1 19 (by decide) (by decide), w19]
      · intro r hr
        simp only [Mem.N_nat]
        rw [Function.update_of_ne (by omega), tn r (by omega), nf r hr]
      · intro r hr
        simp only [Mem.N_real]
        rw [rf' r (by omega), q1 r (by omega) (by omega), rf r hr])
  have t1n : ∀ r, (r < 20 ∨ 38 ≤ r) → r ≠ 32 → r ≠ 34 → t1.nat r = t.nat r := fun r hr a b => by
    rw [nf1 r hr, n0 r a b]
  have t1r : ∀ r, (r < 19 ∨ 30 ≤ r) → t1.real r = t.real r := fun r hr => by
    rw [rf1 r hr, r0 r (by omega) (by omega)]
  set t2 := execList [.natAdd 27 9 11, .natAdd 27 27 6, .natAdd 27 27 6, .realLoad 27 27] t1 with ht2
  have e2 := Ev.blk (l := [.natAdd 27 9 11, .natAdd 27 27 6, .natAdd 27 27 6, .realLoad 27 27]) (by decide) t1
  have m2 : ∀ r, r ≠ 27 → t2.nat r = t1.nat r := fun r a => by
    simp [t2, execList, exec, Function.update_apply, a]
  have q2 : ∀ r, r ≠ 27 → t2.real r = t1.real r := fun r a => by
    simp [t2, execList, exec, Function.update_apply, a]
  have u2 : t2.real 27 = u n := by
    have hw9 : t1.nat 9 = HR := by rw [t1n 9 (by omega) (by decide) (by decide), h9]
    have hw11 : t1.nat 11 = lenR := by rw [t1n 11 (by omega) (by decide) (by decide), h11]
    have hw6 : t1.nat 6 = n := by rw [t1n 6 (by omega) (by decide) (by decide), h6]
    simp (disch := omega) only [t2, execList, exec, Mem.N_nat, Mem.R_real, Mem.N_real, Mem.R_nat,
      Function.update_self, Function.update_of_ne, upd_eq', hw9, hw11, hw6]
    rw [t1r _ (by omega)]
    exact hu n le_rfl
  have R2 : PSRel (psFold p u n) t2 := R1.congr (m2 32 (by decide)) (m2 33 (by decide)) (m2 34 (by decide))
    (m2 35 (by decide)) (q2 25 (by decide))
  have b2 : t2.nat 2 = 0 := by rw [m2 2 (by decide), a2]
  obtain ⟨t3, e3, c3, f3⟩ : ∃ t3, Ev (.condN 32 2 .skip (.condR 25 27 .skip (.seq (.atom (.natCopy 37 33)) insC)))
      t2 t3 8 ∧ ChosenRel (pivotalSample p u) t3 ∧ (∀ r, r ≠ 34 → r ≠ 35 → r ≠ 37 → t3.nat r = t2.nat r) := by
    rw [pivotalSample_eq]
    obtain ⟨hP, hC⟩ := R2
    rcases hpv : (psFold p u n).pivot with _ | ⟨i, a⟩
    · rw [hpv] at hP
      simp only [PivRel] at hP
      exact ⟨t2, Ev.mono (Ev.yesN (by rw [hP, b2]) Ev.skip) (by norm_num), hC, fun _ _ _ _ => rfl⟩
    · rw [hpv] at hP
      obtain ⟨h32, h33, h25⟩ := hP
      have hno : ¬ t2.nat 32 ≤ t2.nat 2 := by rw [h32, b2]; omega
      simp only
      by_cases hle : t2.real 25 ≤ t2.real 27
      · rw [if_neg (by rw [h25, u2] at hle; exact not_lt.mpr hle)]
        exact ⟨t2, Ev.mono (Ev.noN hno (Ev.yesR hle Ev.skip)) (by norm_num), hC, fun _ _ _ _ => rfl⟩
      · rw [if_pos (by rw [h25, u2] at hle; exact not_le.mp hle)]
        set t2' := exec (.natCopy 37 33) t2 with ht2'
        obtain ⟨t3, e3, c3, f3, -⟩ := insert_spec (psFold p u n).chosen i t2' (by simp [t2', exec, b2])
          (hC.congr (by simp [t2', exec]) (by simp [t2', exec])) (by simp [t2', exec, h33])
        refine ⟨t3, Ev.mono (Ev.noN hno (Ev.noR hle (Ev.seq (Ev.atom trivial) e3))) (by norm_num), c3, ?_⟩
        intro r a b c; rw [f3 r a b]; simp [t2', exec, Function.update_apply, c]
  have b3 : t3.nat 2 = 0 := by rw [f3 2 (by decide) (by decide) (by decide), b2]
  have t3n : ∀ r, (r < 20 ∨ 38 ≤ r) → r ≠ 2 → r ≠ 32 → r ≠ 34 → r ≠ 35 → t3.nat r = t.nat r := fun r hr _ a b c => by
    rw [f3 r b c (by omega), m2 r (by omega), t1n r hr a b]
  have s17 : t3.nat 17 = SA := by rw [t3n 17 (by omega) (by decide) (by decide) (by decide) (by decide), h17]
  have e4 : ∃ t4, Ev outC t3 t4 5 ∧ t4.nat 0 = (if h : (pivotalSample p u).Nonempty then
      t.nat (SA + (pivotalSample p u).min' h) + 1 else 0) := by
    unfold ChosenRel at c3
    by_cases hne : (pivotalSample p u).Nonempty
    · rw [dif_pos hne] at c3 ⊢
      have hno : ¬ t3.nat 34 ≤ t3.nat 2 := by rw [c3.1, b3]; omega
      refine ⟨_, Ev.mono (Ev.noN hno (Ev.blk (by decide) t3)) (by norm_num), ?_⟩
      simp (disch := omega) only [execList, exec, Mem.N_nat, Function.update_self, Function.update_of_ne, upd_eq',
        s17, c3.2]
      rw [t3n _ (by omega) (by omega) (by omega) (by omega) (by omega),
        t3n 1 (by omega) (by decide) (by decide) (by decide) (by decide), h1]
    · rw [dif_neg hne] at c3 ⊢
      refine ⟨_, Ev.mono (Ev.yesN (by rw [c3, b3]) (Ev.atom trivial)) (by norm_num), ?_⟩
      simp [exec]
  obtain ⟨t4, e4, h4⟩ := e4
  refine ⟨t4, Ev.mono (Ev.seq e0 (Ev.seq e1 (Ev.seq (Ev.seq e2 e3) e4))) ?_, h4⟩
  simp; nlinarith
end SBMRam
namespace SBMRam
open StationaryBipMatching
def pLoop : Cmd := forC 20 3 (block [.natMul 21 20 4, .natAdd 21 21 5, .natConst 22 64, .natAdd 22 22 21,
  .realLoad 20 22, .natAdd 22 9 3, .natAdd 22 22 3, .natAdd 22 22 5, .realLoad 21 22, .realDiv 20 20 21,
  .natAdd 22 9 20, .realLoad 21 22, .natAdd 22 22 3, .realLoad 22 22, .realDiv 21 21 22,
  .realConst 22 0, .realSub 21 22 21, .realExp 21 21, .realConst 22 1, .realSub 21 22 21, .realDiv 20 20 21,
  .natAdd 22 19 20, .realStore 22 20])
noncomputable def pval (g : ℕ → ℝ) (HR m k J i : ℕ) : ℝ :=
  (g (64 + (i*k + J)) / g (HR + m + m + J)) / (1 - Real.exp (0 - g (HR + i) / g (HR + m + i)))
lemma pLoop_spec (s : Mem) (m k J HR PA : ℕ) (h1 : s.nat 1 = 1) (h3 : s.nat 3 = m) (h4 : s.nat 4 = k)
    (h5 : s.nat 5 = J) (h9 : s.nat 9 = HR) (h19 : s.nat 19 = PA) (hJ : J < k)
    (hHR : 64 + (m*k+m) ≤ HR) (hPA : HR + m + m + k ≤ PA) :
    ∃ t, Ev pLoop s t (m * 26 + 2) ∧ (∀ i, i < m → t.real (PA + i) = pval s.real HR m k J i) ∧
      (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → t.nat r = s.nat r) ∧
      (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → (r < PA ∨ PA + m ≤ r) → t.real r = s.real r) := by
  obtain ⟨t, e, ⟨hn, hA, hB⟩, -, -, -⟩ := Ev.forC (c := 20) (b := 3) (N := m) (K := 23)
    (body := block [.natMul 21 20 4, .natAdd 21 21 5, .natConst 22 64, .natAdd 22 22 21,
      .realLoad 20 22, .natAdd 22 9 3, .natAdd 22 22 3, .natAdd 22 22 5, .realLoad 21 22, .realDiv 20 20 21,
      .natAdd 22 9 20, .realLoad 21 22, .natAdd 22 22 3, .realLoad 22 22, .realDiv 21 21 22,
      .realConst 22 0, .realSub 21 22 21, .realExp 21 21, .realConst 22 1, .realSub 21 22 21, .realDiv 20 20 21,
      .natAdd 22 19 20, .realStore 22 20])
    (fun n w => (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → w.nat r = s.nat r) ∧
      (∀ i, i < n → w.real (PA + i) = pval s.real HR m k J i) ∧
      (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → (r < PA ∨ PA + n ≤ r) → w.real r = s.real r)) s
    (by decide) (by decide) h3 h1
    ⟨fun r a _ _ => by simp [Function.update_apply, a], fun i hi => absurd hi (Nat.not_lt_zero _),
     fun r _ _ _ _ => rfl⟩
    (by
      intro n hn w ⟨hA, hB, hC⟩ hc hb h1'
      have w3 : w.nat 3 = m := by rw [hA 3 (by decide) (by decide) (by decide), h3]
      have w4 : w.nat 4 = k := by rw [hA 4 (by decide) (by decide) (by decide), h4]
      have w5 : w.nat 5 = J := by rw [hA 5 (by decide) (by decide) (by decide), h5]
      have w9 : w.nat 9 = HR := by rw [hA 9 (by decide) (by decide) (by decide), h9]
      have w19 : w.nat 19 = PA := by rw [hA 19 (by decide) (by decide) (by decide), h19]
      have hik : n * k + J < m * k := by
        have : (n+1) * k ≤ m * k := Nat.mul_le_mul_right _ hn
        nlinarith
      have g1 : w.real (64 + (n*k + J)) = s.real (64 + (n*k + J)) := hC _ (by omega) (by omega) (by omega)
        (Or.inl (by omega))
      have g2 : w.real (HR + m + m + J) = s.real (HR + m + m + J) := hC _ (by omega) (by omega) (by omega)
        (Or.inl (by omega))
      have g3 : w.real (HR + n) = s.real (HR + n) := hC _ (by omega) (by omega) (by omega) (Or.inl (by omega))
      have g4 : w.real (HR + n + m) = s.real (HR + m + n) := by
        rw [show HR + n + m = HR + m + n by ring]
        exact hC _ (by omega) (by omega) (by omega) (Or.inl (by omega))
      refine ⟨_, Ev.blk (by decide) w, ?_, ?_, ?_, ?_⟩
      · simp [execList, exec, hc]
      · simp [execList, exec, hb]
      · simp [execList, exec, h1']
      · refine ⟨fun r a b c => ?_, fun i hi => ?_, fun r a b c hr => ?_⟩
        · simp [execList, exec, Function.update_apply, a, b, c]; exact hA r a b c
        · simp (disch := omega) only [execList, exec, Mem.N_nat, Mem.R_real, Mem.N_real, Mem.R_nat,
            Function.update_self, Function.update_of_ne, upd_eq', w3, w4, w5, w9, w19, hc, Nat.reduceEqDiff,
            ite_true, ite_false]
          by_cases hin : i = n
          · subst hin
            rw [Function.update_self, g1, g2, g3, g4]
            simp only [pval, Rat.cast_zero, Rat.cast_one]
          · rw [Function.update_of_ne (by omega)]
            simp (disch := omega) only [Function.update_of_ne]
            exact hB i (by omega)
        · simp (disch := omega) only [execList, exec, Mem.N_nat, Mem.R_real, Mem.N_real, Mem.R_nat,
            Function.update_self, Function.update_of_ne, upd_eq', w3, w4, w5, w9, w19, hc, Nat.reduceEqDiff,
            ite_true, ite_false]
          exact hC r a b c (by omega))
  exact ⟨t, Ev.mono e (by ring_nf; omega), hA, hn, hB⟩
def incC : Cmd := .atom (.natAdd 22 22 1)
def cmpC : Cmd := .condR 20 21 (.condR 21 20 (.condN 24 23 (.condN 23 24 (.condN 20 21 .skip incC) incC) .skip) incC) .skip
def Bk (rv : ℕ → ℝ) (ty : ℕ → ℕ) (b a : ℕ) : Prop :=
  rv a < rv b ∨ (rv b = rv a ∧ (ty b < ty a ∨ (ty b = ty a ∧ b < a)))
noncomputable instance (rv : ℕ → ℝ) (ty : ℕ → ℕ) (b a : ℕ) : Decidable (Bk rv ty b a) := by
  unfold Bk; infer_instance
lemma cmp_spec (w : Mem) (rv : ℕ → ℝ) (ty : ℕ → ℕ) (a b : ℕ) (hra : w.real 20 = rv a) (hrb : w.real 21 = rv b)
    (hta : w.nat 23 = ty a) (htb : w.nat 24 = ty b) (ha : w.nat 20 = a) (hb : w.nat 21 = b) (h1 : w.nat 1 = 1) :
    ∃ w', Ev cmpC w w' 11 ∧ w'.nat 22 = w.nat 22 + (if Bk rv ty b a then 1 else 0) ∧
      (∀ r, r ≠ 22 → w'.nat r = w.nat r) ∧ w'.real = w.real := by
  have inc : Ev incC w (exec (.natAdd 22 22 1) w) 1 := Ev.atom trivial
  have i22 : (exec (.natAdd 22 22 1) w).nat 22 = w.nat 22 + 1 := by simp [exec, h1]
  have ifr : ∀ r, r ≠ 22 → (exec (.natAdd 22 22 1) w).nat r = w.nat r := fun r hr => by
    simp [exec, Function.update_apply, hr]
  have ire : (exec (.natAdd 22 22 1) w).real = w.real := rfl
  by_cases c1 : w.real 20 ≤ w.real 21
  · by_cases c2 : w.real 21 ≤ w.real 20
    · have req : rv b = rv a := by rw [← hra, ← hrb]; exact le_antisymm c2 c1
      by_cases c3 : w.nat 24 ≤ w.nat 23
      · by_cases c4 : w.nat 23 ≤ w.nat 24
        · have teq : ty b = ty a := by rw [← hta, ← htb]; omega
          by_cases c5 : w.nat 20 ≤ w.nat 21
          · have hB : ¬ Bk rv ty b a := by
              unfold Bk; rw [req, teq]; rw [ha, hb] at c5; intro h; rcases h with h | ⟨-, h | ⟨-, h⟩⟩
              · exact lt_irrefl _ h
              · exact lt_irrefl _ h
              · omega
            refine ⟨w, Ev.mono (Ev.yesR c1 (Ev.yesR c2 (Ev.yesN c3 (Ev.yesN c4 (Ev.yesN c5 Ev.skip))))) (by norm_num),
              by simp [hB], fun _ _ => rfl, rfl⟩
          · have hB : Bk rv ty b a := by
              unfold Bk; rw [ha, hb] at c5; exact Or.inr ⟨req, Or.inr ⟨teq, by omega⟩⟩
            refine ⟨_, Ev.mono (Ev.yesR c1 (Ev.yesR c2 (Ev.yesN c3 (Ev.yesN c4 (Ev.noN c5 inc))))) (by norm_num),
              by simp [hB, i22], ifr, ire⟩
        · have hB : Bk rv ty b a := by
            unfold Bk; rw [hta, htb] at c4; exact Or.inr ⟨req, Or.inl (by omega)⟩
          refine ⟨_, Ev.mono (Ev.yesR c1 (Ev.yesR c2 (Ev.yesN c3 (Ev.noN c4 inc)))) (by norm_num),
            by simp [hB, i22], ifr, ire⟩
      · have hB : ¬ Bk rv ty b a := by
          unfold Bk; rw [hta, htb] at c3; rw [req]; intro h; rcases h with h | ⟨-, h | ⟨h, -⟩⟩
          · exact lt_irrefl _ h
          · omega
          · omega
        refine ⟨w, Ev.mono (Ev.yesR c1 (Ev.yesR c2 (Ev.noN c3 Ev.skip))) (by norm_num), by simp [hB],
          fun _ _ => rfl, rfl⟩
    · have hB : Bk rv ty b a := by unfold Bk; rw [hra, hrb] at c2; exact Or.inl (not_le.mp c2)
      refine ⟨_, Ev.mono (Ev.yesR c1 (Ev.noR c2 inc)) (by norm_num), by simp [hB, i22], ifr, ire⟩
  · have hB : ¬ Bk rv ty b a := by
      unfold Bk; rw [hra, hrb] at c1; intro h; rcases h with h | ⟨h, -⟩
      · exact c1 h.le
      · rw [h] at c1; exact c1 le_rfl
    refine ⟨w, Ev.mono (Ev.noR c1 Ev.skip) (by norm_num), by simp [hB], fun _ _ => rfl, rfl⟩
def loadB : List Instr := [.natAdd 24 16 21, .natLoad 24 24, .natMul 25 24 4, .natAdd 25 25 5, .natAdd 25 25 9,
  .natAdd 25 25 3, .natAdd 25 25 3, .natAdd 25 25 4, .realLoad 21 25]
def loadA : List Instr := [.natAdd 23 16 20, .natLoad 23 23, .natMul 25 23 4, .natAdd 25 25 5, .natAdd 25 25 9,
  .natAdd 25 25 3, .natAdd 25 25 3, .natAdd 25 25 4, .realLoad 20 25, .natConst 22 0]
def innerC : Cmd := forC 21 6 (.seq (block loadB) cmpC)
def rankLoop : Cmd := forC 20 6 (.seq (block loadA) (.seq innerC (block [.natAdd 26 17 22, .natStore 26 20])))
noncomputable def cntB (rv : ℕ → ℝ) (ty : ℕ → ℕ) (n a : ℕ) : ℕ :=
  ((List.range n).filter (fun b => decide (Bk rv ty b a))).length
lemma inner_spec (w : Mem) (rv : ℕ → ℝ) (ty : ℕ → ℕ) (n a NB HR m k J : ℕ) (h1 : w.nat 1 = 1)
    (h6 : w.nat 6 = n) (h16 : w.nat 16 = NB) (h9 : w.nat 9 = HR) (h3 : w.nat 3 = m) (h4 : w.nat 4 = k)
    (h5 : w.nat 5 = J) (hNB : 38 ≤ NB) (hHR : 22 < HR)
    (hty : ∀ b, b < n → w.nat (NB + b) = ty b)
    (hrv : ∀ b, b < n → w.real (ty b * k + J + HR + m + m + k) = rv b)
    (ha : w.nat 20 = a) (hra : w.real 20 = rv a) (hta : w.nat 23 = ty a) (h22 : w.nat 22 = 0) :
    ∃ t, Ev innerC w t (n * 23 + 2) ∧ t.nat 22 = cntB rv ty n a ∧
      (∀ r, r ≠ 21 → r ≠ 22 → r ≠ 24 → r ≠ 25 → t.nat r = w.nat r) ∧ (∀ r, r ≠ 21 → t.real r = w.real r) := by
  obtain ⟨t, e, ⟨c22, nf, rf⟩, -, -, -⟩ := Ev.forC (c := 21) (b := 6) (N := n) (K := 20)
    (body := .seq (block loadB) cmpC)
    (fun n' v => v.nat 22 = ((List.range n').filter (fun b => decide (Bk rv ty b a))).length ∧
      (∀ r, r ≠ 21 → r ≠ 22 → r ≠ 24 → r ≠ 25 → v.nat r = w.nat r) ∧ (∀ r, r ≠ 21 → v.real r = w.real r)) w
    (by decide) (by decide) h6 h1
    ⟨by simp [Function.update_apply, h22], fun r a _ _ _ => by simp [Function.update_apply, a], fun _ _ => rfl⟩
    (by
      intro b hb v ⟨v22, nf, rf⟩ hc hbN v1
      have v16 : v.nat 16 = NB := by rw [nf 16 (by decide) (by decide) (by decide) (by decide), h16]
      have v9 : v.nat 9 = HR := by rw [nf 9 (by decide) (by decide) (by decide) (by decide), h9]
      have v3 : v.nat 3 = m := by rw [nf 3 (by decide) (by decide) (by decide) (by decide), h3]
      have v4 : v.nat 4 = k := by rw [nf 4 (by decide) (by decide) (by decide) (by decide), h4]
      have v5 : v.nat 5 = J := by rw [nf 5 (by decide) (by decide) (by decide) (by decide), h5]
      have vty : v.nat (NB + b) = ty b := by rw [nf _ (by omega) (by omega) (by omega) (by omega), hty b hb]
      set v1' := execList loadB v with hv1'
      have m1 : ∀ r, r ≠ 24 → r ≠ 25 → v1'.nat r = v.nat r := fun r a b => by
        simp [v1', loadB, execList, exec, Function.update_apply, a, b]
      have q1 : ∀ r, r ≠ 21 → v1'.real r = v.real r := fun r a => by
        simp [v1', loadB, execList, exec, Function.update_apply, a]
      have b24 : v1'.nat 24 = ty b := by
        simp (disch := omega) only [v1', loadB, execList, exec, Mem.N_nat, Mem.R_real, Mem.N_real, Mem.R_nat,
          Function.update_self, Function.update_of_ne, upd_eq', v16, hc, vty]
      have b21 : v1'.real 21 = rv b := by
        simp (disch := omega) only [v1', loadB, execList, exec, Mem.N_nat, Mem.R_real, Mem.N_real, Mem.R_nat,
          Function.update_self, Function.update_of_ne, upd_eq', v16, hc, vty, v9, v3, v4, v5]
        rw [rf _ (by omega)]; exact hrv b hb
      obtain ⟨v2, e2, c2, f2, r2⟩ := cmp_spec v1' rv ty a b
        (by rw [q1 20 (by decide), rf 20 (by decide), hra]) b21
        (by rw [m1 23 (by decide) (by decide), nf 23 (by decide) (by decide) (by decide) (by decide), hta]) b24
        (by rw [m1 20 (by decide) (by decide), nf 20 (by decide) (by decide) (by decide) (by decide), ha])
        (by rw [m1 21 (by decide) (by decide), hc]) (by rw [m1 1 (by decide) (by decide), v1])
      refine ⟨v2, Ev.mono (Ev.seq (Ev.blk (by decide) v) e2) (by simp [loadB]),
        by rw [f2 21 (by decide), m1 21 (by decide) (by decide), hc],
        by rw [f2 6 (by decide), m1 6 (by decide) (by decide), hbN],
        by rw [f2 1 (by decide), m1 1 (by decide) (by decide), v1], ?_, ?_, ?_⟩
      · simp only [Mem.N_nat]
        rw [Function.update_of_ne (by decide), c2, m1 22 (by decide) (by decide), v22, List.range_succ,
          List.filter_append, List.length_append]
        by_cases hB : Bk rv ty b a <;> simp [hB]
      · intro r x1 x2 x3 x4
        simp only [Mem.N_nat]
        rw [Function.update_of_ne x1, f2 r x2, m1 r x3 x4, nf r x1 x2 x3 x4]
      · intro r x1
        simp only [Mem.N_real]
        rw [r2, q1 r x1, rf r x1])
  exact ⟨t, Ev.mono e (by ring_nf; omega), c22, nf, rf⟩
lemma cntB_lt (rv : ℕ → ℝ) (ty : ℕ → ℕ) (n a : ℕ) (ha : a < n) : cntB rv ty n a < n := by
  unfold cntB
  have := (List.length_filter_lt_length_iff_exists (l := List.range n) (p := fun b => decide (Bk rv ty b a))).mpr
    ⟨a, List.mem_range.mpr ha, by simp [Bk]⟩
  simpa using this
lemma rank_spec (s : Mem) (rv : ℕ → ℝ) (ty : ℕ → ℕ) (n NB SA HR m k J : ℕ) (h1 : s.nat 1 = 1)
    (h6 : s.nat 6 = n) (h16 : s.nat 16 = NB) (h17 : s.nat 17 = SA) (h9 : s.nat 9 = HR) (h3 : s.nat 3 = m)
    (h4 : s.nat 4 = k) (h5 : s.nat 5 = J) (hNB : 38 ≤ NB) (hSA : NB + n ≤ SA) (hHR : 22 < HR)
    (hty : ∀ b, b < n → s.nat (NB + b) = ty b)
    (hrv : ∀ b, b < n → s.real (ty b * k + J + HR + m + m + k) = rv b)
    (Inj : Prop) (hinj : Inj → ∀ a b, a < n → b < n → cntB rv ty n a = cntB rv ty n b → a = b) :
    ∃ t, Ev rankLoop s t (n * (n * 23 + 17) + 2) ∧ (Inj → ∀ a, a < n → t.nat (SA + cntB rv ty n a) = a) ∧
      (∀ r, (r < 20 ∨ 27 ≤ r) → (r < SA ∨ SA + n ≤ r) → t.nat r = s.nat r) ∧
      (∀ r, r ≠ 20 → r ≠ 21 → t.real r = s.real r) := by
  obtain ⟨t, e, ⟨hA, nf, rf⟩, -, -, -⟩ := Ev.forC (c := 20) (b := 6) (N := n) (K := n * 23 + 14)
    (body := .seq (block loadA) (.seq innerC (block [.natAdd 26 17 22, .natStore 26 20])))
    (fun a' v => (Inj → ∀ a, a < a' → v.nat (SA + cntB rv ty n a) = a) ∧
      (∀ r, (r < 20 ∨ 27 ≤ r) → (r < SA ∨ SA + n ≤ r) → v.nat r = s.nat r) ∧
      (∀ r, r ≠ 20 → r ≠ 21 → v.real r = s.real r)) s
    (by decide) (by decide) h6 h1
    ⟨fun _ a ha => absurd ha (Nat.not_lt_zero _), fun r hr _ => by simp [Function.update_apply]; omega,
      fun _ _ _ => rfl⟩
    (by
      intro a ha v ⟨vA, nf, rf⟩ hc hb v1
      have vn : ∀ r, r < 20 → v.nat r = s.nat r := fun r hr => nf r (Or.inl hr) (Or.inl (by omega))
      have v16 : v.nat 16 = NB := by rw [vn 16 (by omega), h16]
      have v17 : v.nat 17 = SA := by rw [vn 17 (by omega), h17]
      have v9 : v.nat 9 = HR := by rw [vn 9 (by omega), h9]
      have v3 : v.nat 3 = m := by rw [vn 3 (by omega), h3]
      have v4 : v.nat 4 = k := by rw [vn 4 (by omega), h4]
      have v5 : v.nat 5 = J := by rw [vn 5 (by omega), h5]
      have vty : ∀ b, b < n → v.nat (NB + b) = ty b := fun b hb' => by
        rw [nf _ (Or.inr (by omega)) (Or.inl (by omega)), hty b hb']
      have vrv : ∀ b, b < n → v.real (ty b * k + J + HR + m + m + k) = rv b := fun b hb' => by
        rw [rf _ (by omega) (by omega), hrv b hb']
      set v1' := execList loadA v with hv1'
      have m1 : ∀ r, r ≠ 22 → r ≠ 23 → r ≠ 25 → v1'.nat r = v.nat r := fun r a b c => by
        simp [v1', loadA, execList, exec, Function.update_apply, a, b, c]
      have q1 : ∀ r, r ≠ 20 → v1'.real r = v.real r := fun r a => by
        simp [v1', loadA, execList, exec, Function.update_apply, a]
      have a23 : v1'.nat 23 = ty a := by
        simp (disch := omega) only [v1', loadA, execList, exec, Mem.N_nat, Mem.R_real, Mem.N_real, Mem.R_nat,
          Function.update_self, Function.update_of_ne, upd_eq', v16, hc, vty a ha]
      have a22 : v1'.nat 22 = 0 := by simp [v1', loadA, execList, exec]
      have a20 : v1'.real 20 = rv a := by
        simp (disch := omega) only [v1', loadA, execList, exec, Mem.N_nat, Mem.R_real, Mem.N_real, Mem.R_nat,
          Function.update_self, Function.update_of_ne, upd_eq', v16, hc, vty a ha, v9, v3, v4, v5]
        rw [rf _ (by omega) (by omega)]; exact hrv a ha
      obtain ⟨v2, e2, c2, f2, r2⟩ := inner_spec v1' rv ty n a NB HR m k J
        (by rw [m1 1 (by decide) (by decide) (by decide), v1]) (by rw [m1 6 (by decide) (by decide) (by decide), hb])
        (by rw [m1 16 (by decide) (by decide) (by decide), v16]) (by rw [m1 9 (by decide) (by decide) (by decide), v9])
        (by rw [m1 3 (by decide) (by decide) (by decide), v3]) (by rw [m1 4 (by decide) (by decide) (by decide), v4])
        (by rw [m1 5 (by decide) (by decide) (by decide), v5]) hNB hHR
        (fun b hb' => by rw [m1 _ (by omega) (by omega) (by omega), vty b hb'])
        (fun b hb' => by rw [q1 _ (by omega), vrv b hb'])
        (by rw [m1 20 (by decide) (by decide) (by decide), hc]) a20 a23 a22
      have w2 : ∀ r, r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 → v2.nat r = v.nat r := fun r a b c d e => by
        rw [f2 r a b d e, m1 r b c e]
      set v3' := execList [.natAdd 26 17 22, .natStore 26 20] v2 with hv3'
      have hca : cntB rv ty n a < n := cntB_lt rv ty n a ha
      have v3a : v3'.nat (SA + cntB rv ty n a) = a := by
        simp (disch := omega) only [v3', execList, exec, Mem.N_nat, Function.update_self, Function.update_of_ne,
          upd_eq', c2]
        rw [w2 17 (by decide) (by decide) (by decide) (by decide) (by decide), v17]
        simp only [Function.update_self]
        rw [w2 20 (by decide) (by decide) (by decide) (by decide) (by decide), hc]
      have v3o : ∀ r, r ≠ 26 → r ≠ SA + cntB rv ty n a → v3'.nat r = v2.nat r := fun r x y => by
        have e17 : v2.nat 17 = SA := by rw [w2 17 (by decide) (by decide) (by decide) (by decide) (by decide), v17]
        simp only [v3', execList, exec, Mem.N_nat, c2, e17]
        rw [Function.update_self, Function.update_of_ne y, Function.update_of_ne x]
      refine ⟨v3', Ev.mono (Ev.seq (Ev.blk (by decide) v) (Ev.seq e2 (Ev.blk (by decide) v2)))
        (by simp [loadA]; omega), ?_, ?_, ?_, ?_⟩
      · rw [v3o 20 (by decide) (by omega), w2 20 (by decide) (by decide) (by decide) (by decide) (by decide), hc]
      · rw [v3o 6 (by decide) (by omega), w2 6 (by decide) (by decide) (by decide) (by decide) (by decide), hb]
      · rw [v3o 1 (by decide) (by omega), w2 1 (by decide) (by decide) (by decide) (by decide) (by decide), v1]
      · refine ⟨fun hI a' ha' => ?_, fun r hr hr' => ?_, fun r x y => ?_⟩
        · simp only [Mem.N_nat]
          rw [Function.update_of_ne (by omega)]
          by_cases haa : a' = a
          · subst haa; exact v3a
          · have hne : cntB rv ty n a' ≠ cntB rv ty n a := fun h => haa (hinj hI _ _ (by omega) ha h)
            rw [v3o _ (by omega) (by omega), w2 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
            exact vA hI a' (by omega)
        · simp only [Mem.N_nat]
          rw [Function.update_of_ne (by omega), v3o _ (by omega) (by omega),
            w2 _ (by omega) (by omega) (by omega) (by omega) (by omega), nf r hr hr']
        · simp only [Mem.N_real]
          rw [show v3'.real = v2.real by simp [v3', execList, exec], r2 r y, q1 r x, rf r x y])
  exact ⟨t, Ev.mono e (by ring_nf; omega), hA, nf, rf⟩
end SBMRam
namespace SBMRam
open StationaryBipMatching
variable {m k : ℕ}
def c1A : Cmd := .seq bootCmd (.seq (realBoot 18) (.seq objLoop1 objLoop2))
noncomputable def inMem (M : Market m k) (j : Fin k) (L : List (ℕ × Fin m)) (u : ℕ → ℝ) : Mem :=
  ⟨(decisionInput M [] j L u).nat, (decisionInput M [] j L u).real⟩
lemma inMem_at (M : Market m k) (j : Fin k) (L : List (ℕ × Fin m)) (u : ℕ → ℝ) :
    (inMem M j L u).at 0 = decisionInput M [] j L u := rfl
def tyL (L : List (ℕ × Fin m)) (l : ℕ) : ℕ := (L.map (fun p => p.2.val))[l]?.getD 0
lemma inMem_real (M : Market m k) (j : Fin k) (L : List (ℕ × Fin m)) (u : ℕ → ℝ) (r : ℕ) :
    (inMem M j L u).real r = if r < lenR m k then mrd M r else u (r - lenR m k) := by
  have hl : (marketReals M ++ ([] : List ℝ)).length = lenR m k := by
    simp [marketReals_length, lenR]
  simp only [inMem, decisionInput, initState]
  split_ifs with h1 h2 h2
  · have h3 : r < (marketReals M).length := by simpa using h1
    simp [mrd, List.getElem?_eq_getElem h3]
  · rw [hl] at h1; exact absurd h1 h2
  · rw [hl] at h1; exact absurd h2 h1
  · rw [hl]
theorem pre_cvx (M : Market m k) (j : Fin k) (L : List (ℕ × Fin m)) (u : ℕ → ℝ) :
    let n := L.length
    let D := m*k+m
    let SR := lenR m k + 2*n + 1
    let HR := 64 + D + SR
    let NB := n + 70*k + 68
    ∃ t, Ev c1A (inMem M j L u) t ((6*n + 200) + (SR * 6 + 2) + (m*k*11+2 + (m*8+2))) ∧
      t.nat 1 = 1 ∧ t.nat 2 = 0 ∧ t.nat 3 = m ∧ t.nat 4 = k ∧ t.nat 5 = j.val ∧ t.nat 6 = n ∧
      t.nat 7 = D ∧ t.nat 8 = m*k ∧ t.nat 9 = HR ∧ t.nat 10 = NB + n + n ∧ t.nat 11 = lenR m k ∧
      t.nat 16 = NB ∧ t.nat 17 = NB + n ∧ t.nat 19 = HR + SR ∧
      (∀ l, l < n → t.nat (NB + l) = tyL L l) ∧
      (∀ r, r < SR → t.real (HR + r) = (inMem M j L u).real r) ∧
      (∀ l, l < m*k → t.real (64 + l) = mrd M (2*m+k+l)) ∧ (∀ i, i < m → t.real (64 + (m*k+i)) = 0) := by
  intro n D SR HR NB
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact j.elim0)
  set s0 := inMem M j L u with hs0
  have hnat : ∀ r, s0.nat r = ([m, k, j.val, L.length] ++ L.map (fun p => p.2.val))[r]?.getD 0 := fun r => rfl
  obtain ⟨tB, eB, b1, b2, b3, b4, b5, b6, b7, b8, b11, b18, b9, b16, b17, b10, b19, bty, bre⟩ :=
    boot_spec s0 m k j.val n (tyL L) hk (by rw [hnat]; try rfl) (by rw [hnat]; try rfl) (by rw [hnat]; try rfl)
      (by rw [hnat]; try rfl)
      (fun l hl => by
        rw [hnat, List.getElem?_append_right (by simp; try omega)]
        simp [tyL, show 4 + l - 4 = l by omega])
  obtain ⟨tR, eR, nR, rR, -, -⟩ := realBoot_spec 18 (by decide) tB HR SR s0.real b1 (by rw [b9]; rfl)
    (by rw [b18]; simp [SR, lenR]; try ring) (by simp [HR]) bre
  have r1 : tR.nat 1 = 1 := by rw [nR 1 (by decide) (by decide), b1]
  obtain ⟨tO, eO, nO, rO1, rO2, rOf⟩ := obj_spec M tR HR r1 (by rw [nR 3 (by decide) (by decide), b3])
    (by rw [nR 4 (by decide) (by decide), b4]) (by rw [nR 8 (by decide) (by decide), b8])
    (by rw [nR 9 (by decide) (by decide), b9]; simp only [HR, D, SR, lenR, n]; try ring) (by simp [HR, D])
    (fun r hr => by rw [rR r (by simp [SR]; omega), inMem_real, if_pos hr])
  have tn : ∀ r, r ≠ 12 → r ≠ 13 → r ≠ 14 → tO.nat r = tB.nat r := fun r a b c => by
    rw [nO r a b c, nR r a b]
  refine ⟨tO, Ev.mono (Ev.seq eB (Ev.seq eR eO)) (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rO1, rO2⟩
  · rw [tn 1 (by decide) (by decide) (by decide), b1]
  · rw [tn 2 (by decide) (by decide) (by decide), b2]
  · rw [tn 3 (by decide) (by decide) (by decide), b3]
  · rw [tn 4 (by decide) (by decide) (by decide), b4]
  · rw [tn 5 (by decide) (by decide) (by decide), b5]
  · rw [tn 6 (by decide) (by decide) (by decide), b6]
  · rw [tn 7 (by decide) (by decide) (by decide), b7]
  · rw [tn 8 (by decide) (by decide) (by decide), b8]
  · rw [tn 9 (by decide) (by decide) (by decide), b9]; simp [HR, D, SR, lenR]; try ring
  · rw [tn 10 (by decide) (by decide) (by decide), b10]
  · rw [tn 11 (by decide) (by decide) (by decide), b11]; simp [lenR]
  · rw [tn 16 (by decide) (by decide) (by decide), b16]
  · rw [tn 17 (by decide) (by decide) (by decide), b17]
  · rw [tn 19 (by decide) (by decide) (by decide), b19]; simp [HR, D, SR, lenR]; try ring
  · intro l hl; rw [tn _ (by omega) (by omega) (by omega)]; exact bty l hl
  · intro r hr
    rw [rOf _ (by omega) (Or.inr (by simp [HR, D]; omega)), rR r hr]
end SBMRam
namespace SBMRam
open StationaryBipMatching
def c2A : Cmd := .seq pLoop (.seq rankLoop pivPhase)
theorem post_cvx (w : Mem) (m k J n : ℕ) (ty : ℕ → ℕ) (hJ : J < k)
    (h1 : w.nat 1 = 1) (h2 : w.nat 2 = 0) (h3 : w.nat 3 = m) (h4 : w.nat 4 = k) (h5 : w.nat 5 = J)
    (h6 : w.nat 6 = n) (h9 : w.nat 9 = 64 + (m*k+m) + (lenR m k + 2*n + 1)) (h11 : w.nat 11 = lenR m k)
    (h16 : w.nat 16 = n + 70*k + 68) (h17 : w.nat 17 = n + 70*k + 68 + n)
    (h19 : w.nat 19 = 64 + (m*k+m) + (lenR m k + 2*n + 1) + (lenR m k + 2*n + 1))
    (hty : ∀ l, l < n → w.nat (n + 70*k + 68 + l) = ty l) (htym : ∀ l, l < n → ty l < m) :
    let HR := 64 + (m*k+m) + (lenR m k + 2*n + 1)
    let PA := HR + (lenR m k + 2*n + 1)
    let rv : ℕ → ℝ := fun b => w.real (ty b * k + J + HR + m + m + k)
    ∃ t, Ev c2A w t ((m * 26 + 2) + (n * (n * 23 + 17) + 2) + (n * 63 + 40)) ∧
      ∀ σ : ℕ → ℕ, (∀ a b, a < n → b < n → cntB rv ty n a = cntB rv ty n b → a = b) →
        (∀ c, c < n → σ c < n ∧ cntB rv ty n (σ c) = c) →
        t.nat 0 = (let p := (List.range n).map (fun l => pval w.real HR m k J (ty (σ l)))
          let S := pivotalSample p (fun l => w.real (HR + lenR m k + n + l))
          if h : S.Nonempty then σ (S.min' h) + 1 else 0) := by
  intro HR PA rv
  have hlen : 2*m + k + m*k = lenR m k := rfl
  obtain ⟨tP, eP, pv, pn, pr⟩ := pLoop_spec w m k J HR PA h1 h3 h4 h5 h9 h19 hJ (by simp [HR])
    (by simp [PA, lenR]; omega)
  obtain ⟨tK, eK, kA, kn, kr⟩ := rank_spec tP rv ty n (n + 70*k + 68) (n + 70*k + 68 + n) HR m k J
    (by rw [pn 1 (by decide) (by decide) (by decide), h1]) (by rw [pn 6 (by decide) (by decide) (by decide), h6])
    (by rw [pn 16 (by decide) (by decide) (by decide), h16]) (by rw [pn 17 (by decide) (by decide) (by decide), h17])
    (by rw [pn 9 (by decide) (by decide) (by decide), h9]) (by rw [pn 3 (by decide) (by decide) (by decide), h3])
    (by rw [pn 4 (by decide) (by decide) (by decide), h4]) (by rw [pn 5 (by decide) (by decide) (by decide), h5])
    (by omega) le_rfl (by simp only [HR]; omega)
    (fun b hb => by rw [pn _ (by omega) (by omega) (by omega), hty b hb])
    (fun b hb => by
      have hb' := htym b hb
      have : ty b * k + J < m * k := by
        have : (ty b + 1) * k ≤ m * k := Nat.mul_le_mul_right _ hb'
        nlinarith
      rw [pr _ (by simp [HR]; omega) (by simp [HR]; omega) (by simp [HR]; omega)
        (Or.inl (by simp [PA, HR, lenR]; omega))])
    (∀ a b, a < n → b < n → cntB rv ty n a = cntB rv ty n b → a = b) id
  have kn' : ∀ r, r < 20 → tK.nat r = w.nat r := fun r hr => by
    rw [kn r (Or.inl hr) (Or.inl (by omega)), pn r (by omega) (by omega) (by omega)]
  set p := (List.range n).map (fun l => tK.real (PA + tK.nat (n + 70*k + 68 + tK.nat (n + 70*k + 68 + n + l))))
    with hp
  have hpl : p.length = n := by simp [hp]
  obtain ⟨tF, eF, hF⟩ := pivPhase_spec p (fun l => w.real (HR + lenR m k + n + l)) tK HR (lenR m k)
    (n + 70*k + 68) (n + 70*k + 68 + n) PA (by rw [kn' 1 (by omega), h1]) (by rw [kn' 2 (by omega), h2])
    (by rw [kn' 6 (by omega), h6, hpl]) (by rw [kn' 9 (by omega), h9]) (by rw [kn' 11 (by omega), h11])
    (by rw [kn' 16 (by omega), h16]) (by rw [kn' 17 (by omega), h17]) (by rw [kn' 19 (by omega), h19])
    (by omega) (by omega) (by simp [PA, HR]; omega) (by simp only [HR]; omega)
    (fun l hl => by simp [hp])
    (fun l hl => by
      rw [hpl] at hl ⊢
      rw [kr _ (by simp [HR]; omega) (by simp [HR]; omega),
        pr _ (by simp [HR]; omega) (by simp [HR]; omega) (by simp [HR]; omega)
          (Or.inl (by simp [PA, HR, lenR]; omega))])
  refine ⟨tF, Ev.mono (Ev.seq eP (Ev.seq eK eF)) (by rw [hpl]; omega), fun σ hinj hσ => ?_⟩
  have hSA : ∀ c, c < n → tK.nat (n + 70*k + 68 + n + c) = σ c := fun c hc => by
    have := kA hinj (σ c) (hσ c hc).1
    rwa [(hσ c hc).2] at this
  have hpe : p = (List.range n).map (fun l => pval w.real HR m k J (ty (σ l))) := by
    rw [hp]
    apply List.map_congr_left
    intro l hl
    rw [List.mem_range] at hl
    have hσl := (hσ l hl).1
    have hσm := htym _ hσl
    rw [hSA l hl, kn _ (Or.inr (by omega)) (Or.inl (by omega)), pn _ (by omega) (by omega) (by omega),
      hty _ (hσ l hl).1, kr _ (by simp [PA, HR]; omega) (by simp [PA, HR]; omega), pv _ (htym _ (hσ l hl).1)]
  rw [hF]
  simp only
  rw [← hpe]
  split_ifs with h
  · rw [hSA _ (by have := pivotalSample_lt p _ _ (Finset.min'_mem _ h); omega)]
  · rfl
end SBMRam
namespace SBMRam
open StationaryBipMatching
variable {m k : ℕ}
noncomputable def rvL (M : Market m k) (J : Fin k) (L : List (ℕ × Fin m)) (b : ℕ) : ℝ :=
  if h : b < L.length then M.reward (L[b]).2 J else 0
def tyL' (L : List (ℕ × Fin m)) (l : ℕ) : ℕ := (L.map (fun p => p.2.val))[l]?.getD 0
lemma tyL'_eq (L : List (ℕ × Fin m)) (l : ℕ) (h : l < L.length) : tyL' L l = (L[l]).2.val := by
  simp [tyL', h]
lemma bk_iff (M : Market m k) (J : Fin k) (L : List (ℕ × Fin m)) (hL : L.Pairwise (fun a b => a.1 < b.1))
    (b a : Fin L.length) : Bk (rvL M J L) (tyL' L) b a ↔ before M J L b a := by
  have hid : ∀ x y : Fin L.length, x.val < y.val → (L[x.val]).1 < (L[y.val]).1 := fun x y hxy =>
    List.pairwise_iff_getElem.mp hL _ _ x.2 y.2 hxy
  unfold Bk before cmp
  simp only [rvL, dif_pos b.2, dif_pos a.2, tyL'_eq L _ b.2, tyL'_eq L _ a.2, List.get_eq_getElem]
  by_cases hr : M.reward (L[b.val]).2 J = M.reward (L[a.val]).2 J
  · rw [if_pos hr]
    by_cases ht : (L[b.val]).2 = (L[a.val]).2
    · rw [if_pos ht]
      have htv : (L[b.val]).2.val = (L[a.val]).2.val := by rw [ht]
      constructor
      · rintro (h | ⟨-, h | ⟨-, h⟩⟩)
        · rw [hr] at h; exact absurd h (lt_irrefl _)
        · omega
        · refine ⟨by simpa using (hid b a h).le, fun e => by rw [e] at h; exact lt_irrefl _ h⟩
      · rintro ⟨h1, h2⟩
        have h1' : (L[b.val]).1 ≤ (L[a.val]).1 := by simpa using h1
        refine Or.inr ⟨hr, Or.inr ⟨htv, ?_⟩⟩
        rcases lt_trichotomy b.val a.val with h | h | h
        · exact h
        · exact absurd (Fin.ext h) h2
        · have := hid a b h; omega
    · rw [if_neg ht]
      have htv : (L[b.val]).2.val ≠ (L[a.val]).2.val := fun e => ht (Fin.ext e)
      constructor
      · rintro (h | ⟨-, h | ⟨h, -⟩⟩)
        · rw [hr] at h; exact absurd h (lt_irrefl _)
        · refine ⟨by simpa using h, fun e => ht (by rw [e])⟩
        · exact absurd h htv
      · rintro ⟨h1, -⟩
        exact Or.inr ⟨hr, Or.inl (by simpa using h1)⟩
  · rw [if_neg hr]
    constructor
    · rintro (h | ⟨h, -⟩)
      · refine ⟨by simpa using h, fun e => hr (by rw [e])⟩
      · exact absurd h hr
    · rintro ⟨h1, -⟩
      exact Or.inl (by simpa using h1)
lemma cntB_rank (M : Market m k) (J : Fin k) (L : List (ℕ × Fin m)) (hL : L.Pairwise (fun a b => a.1 < b.1))
    (a : Fin L.length) : cntB (rvL M J L) (tyL' L) L.length a = rank M J L a := by
  unfold cntB rank
  rw [show List.range L.length = (List.finRange L.length).map Fin.val by simp, List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro b _
  simp only [Function.comp, decide_eq_decide]
  exact bk_iff M J L hL b a
lemma sortedPos_length (M : Market m k) (J : Fin k) (L : List (ℕ × Fin m)) :
    (sortedPos M J L).length = L.length := by
  simp [sortedPos]
lemma sortedPos_nodup (M : Market m k) (J : Fin k) (L : List (ℕ × Fin m)) : (sortedPos M J L).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_finRange _)
noncomputable def sig (M : Market m k) (J : Fin k) (L : List (ℕ × Fin m)) (c : ℕ) : ℕ :=
  if h : c < L.length then ((sortedPos M J L)[c]'(by rw [sortedPos_length]; exact h)).val else 0
lemma rank_sortedPos (M : Market m k) (J : Fin k) (L : List (ℕ × Fin m)) (hL : L.Pairwise (fun a b => a.1 < b.1))
    (c : ℕ) (hc : c < L.length) :
    rank M J L ((sortedPos M J L)[c]'(by rw [sortedPos_length]; exact hc)) = c := by
  set a := (sortedPos M J L)[c]'(by rw [sortedPos_length]; exact hc)
  obtain ⟨h, ha⟩ := sortedPos_rank M J L hL a
  exact (List.Nodup.getElem_inj_iff (sortedPos_nodup M J L)).mp ha
theorem bridge_sig (M : Market m k) (J : Fin k) (L : List (ℕ × Fin m)) (hL : L.Pairwise (fun a b => a.1 < b.1)) :
    (∀ a b, a < L.length → b < L.length →
      cntB (rvL M J L) (tyL' L) L.length a = cntB (rvL M J L) (tyL' L) L.length b → a = b) ∧
    (∀ c, c < L.length → sig M J L c < L.length ∧
      cntB (rvL M J L) (tyL' L) L.length (sig M J L c) = c) := by
  constructor
  · intro a b ha hb h
    rw [cntB_rank M J L hL ⟨a, ha⟩, cntB_rank M J L hL ⟨b, hb⟩] at h
    obtain ⟨h1, e1⟩ := sortedPos_rank M J L hL ⟨a, ha⟩
    obtain ⟨h2, e2⟩ := sortedPos_rank M J L hL ⟨b, hb⟩
    have : (⟨a, ha⟩ : Fin L.length) = ⟨b, hb⟩ := by
      rw [← e1, ← e2]; simp only [h]
    simpa using this
  · intro c hc
    have hs : sig M J L c = ((sortedPos M J L)[c]'(by rw [sortedPos_length]; exact hc)).val := by
      simp [sig, hc]
    refine ⟨by rw [hs]; exact Fin.isLt _, ?_⟩
    rw [hs, cntB_rank M J L hL _]
    exact rank_sortedPos M J L hL c hc
theorem bridge_out (M : Market m k) (J : Fin k) (L : List (ℕ × Fin m)) (P : Fin m → ℝ) (pf : ℕ → ℝ)
    (hpf : ∀ i : Fin m, pf i.val = P i) (uu : ℕ → ℝ) :
    let p := (List.range L.length).map (fun l => pf (tyL' L (sig M J L l)))
    let S := pivotalSample p uu
    let N0 := if h : S.Nonempty then sig M J L (S.min' h) + 1 else 0
    (if N0 = 0 then none else (L[N0 - 1]?).map Prod.fst) =
      (let L' := M.proposalOrder J L
       let S' := pivotalSample (L'.map fun a => P a.2) uu
       if h : S'.Nonempty then L'[S'.min' h]? else none).map Prod.fst := by
  intro p S N0
  have hlen : (sortedPos M J L).length = L.length := sortedPos_length M J L
  have hpe : p = (M.proposalOrder J L).map fun a => P a.2 := by
    rw [order_eq_map]
    apply List.ext_getElem
    · simp [p, hlen]
    · intro l h1 h2
      have hl : l < L.length := by simpa [p] using h1
      simp only [p, List.getElem_map, List.getElem_range, List.get_eq_getElem]
      have hs : sig M J L l = ((sortedPos M J L)[l]'(by rw [hlen]; exact hl)).val := by simp [sig, hl]
      rw [hs, tyL'_eq L _ (Fin.isLt _)]
      exact hpf _
  simp only
  rw [← hpe]
  by_cases hS : S.Nonempty
  · have hN : N0 = sig M J L (S.min' hS) + 1 := by simp [N0, hS]
    have hmin : S.min' hS < L.length := by
      have := pivotalSample_lt p uu _ (Finset.min'_mem _ hS); simpa [p] using this
    rw [dif_pos hS, if_neg (by omega), hN, Nat.add_sub_cancel]
    have hs : sig M J L (S.min' hS) = ((sortedPos M J L)[S.min' hS]'(by rw [hlen]; exact hmin)).val := by
      simp [sig, hmin]
    rw [hs, order_eq_map]
    simp
    exact ⟨_, List.getElem?_eq_getElem (by rw [hlen]; exact hmin), rfl⟩
  · have hN : N0 = 0 := by simp [N0, hS]
    rw [if_pos hN, dif_neg hS]; rfl
end SBMRam
namespace SBMRam
open StationaryBipMatching
variable {m k : ℕ}
def progA : Program := ⟨mainCode c1A c2A, sepCode false⟩
noncomputable def cobj (M : Market m k) (l : ℕ) : ℝ := if l < m*k then mrd M (2*m+k+l) else 0
noncomputable def xOpt (O : ConvexOracle) (M : Market m k) : LPSol m k :=
  decV m k (O.solve (m*k+m) {y | Feas false M (decV m k y)} (fun l => cobj M l.val))
lemma xOpt_opt (O : ConvexOracle) (M : Market m k) : M.IsTLPoffOptimal (xOpt O M) := by
  have h := oracle_opt O false M (m*k+m) rfl {y | Feas false M (decV m k y)} (fun l => cobj M l.val)
    (fun y => Iff.rfl) (cobj M) (fun l => rfl)
    (fun i j => by
      have hl : i.val*k + j.val < m*k := by have := ik_lt i j; omega
      simp only [cobj, if_pos hl, mrd, mr_rew M i j, Option.getD_some])
    (fun i => by simp [cobj])
  simp only [IsOpt, Bool.false_eq_true, if_false] at h; exact h
lemma solve_congr (O : ConvexOracle) (M : Market m k) (D : ℕ) (hD : D = m*k+m) (K : Set (Fin D → ℝ))
    (c : Fin D → ℝ) (hK : ∀ y, y ∈ K ↔ Feas false M (decV m k y)) (hc : ∀ l : Fin D, c l = cobj M l.val)
    (l : ℕ) (hl : l < D) :
    O.solve D K c ⟨l, hl⟩ = O.solve (m*k+m) {y | Feas false M (decV m k y)} (fun l => cobj M l.val)
      ⟨l, by omega⟩ := by
  subst hD
  have h1 : K = {y | Feas false M (decV m k y)} := Set.ext hK
  have h2 : c = fun l => cobj M l.val := funext hc
  subst h1; subst h2; rfl
lemma pivotalSample_congr (p : List ℝ) (u u' : ℕ → ℝ) (h : ∀ l, l ≤ p.length → u l = u' l) :
    pivotalSample p u = pivotalSample p u' := by
  have hf : p.zipIdx.foldl (fun s vi => psStep s vi.2 vi.1 (u vi.2)) (⟨none, ∅⟩ : PSState) =
      p.zipIdx.foldl (fun s vi => psStep s vi.2 vi.1 (u' vi.2)) (⟨none, ∅⟩ : PSState) := by
    apply List.foldl_ext
    intro s vi hvi
    obtain ⟨x, i⟩ := vi
    have := List.mem_zipIdx hvi
    simp only at this ⊢
    rw [h i (by omega)]
  unfold pivotalSample
  simp only [hf, h p.length le_rfl]
lemma cntB_congr (rv rv' : ℕ → ℝ) (ty ty' : ℕ → ℕ) (n a : ℕ) (ha : a < n)
    (hr : ∀ b, b < n → rv b = rv' b) (ht : ∀ b, b < n → ty b = ty' b) : cntB rv ty n a = cntB rv' ty' n a := by
  unfold cntB
  congr 1
  apply List.filter_congr
  intro b hb
  rw [List.mem_range] at hb
  simp only [Bk, hr b hb, hr a ha, ht b hb, ht a ha]
noncomputable def stepsA (m k n : ℕ) : ℕ :=
  ((6*n + 200) + ((2*m+k+m*k + 2*n + 1) * 6 + 2) + (m*k*11+2 + (m*8+2))) +
    ((m * 26 + 2) + (n * (n * 23 + 17) + 2) + (n * 63 + 40)) + 2
theorem a3_run (O : ConvexOracle) (M : Market m k) (j : Fin k) (L : List (ℕ × Fin m)) (u : ℕ → ℝ) (F : ℕ)
    (hF1 : stepsA m k L.length ≤ F) (hF2 : SB m k + 1 ≤ F) :
    ∃ t n', run O progA F F (decisionInput M [] j L u) = some (t, n') ∧
      (L.Pairwise (fun a b => a.1 < b.1) →
        (if t.nat 0 = 0 then none else (L[t.nat 0 - 1]?).map Prod.fst) =
          M.proposalRule (M.pOff (xOpt O M)) j L u) := by
  obtain ⟨tO, eO, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o16, o17, o19, oty, ore, ob1, ob2⟩ :=
    pre_cvx M j L u
  set n := L.length with hn
  have hpre : SepPre M (64 + (m*k+m) + (lenR m k + 2*n + 1)) (n + 70*k + 68 + n + n) tO :=
    { n3 := o3, n4 := o4, n7 := o7, n8 := o8, n9 := o9, n10 := o10
      hHR := by omega
      hFB := by omega
      mkt := fun r hr => by
        rw [ore r (by simp [lenR]; omega), inMem_real, if_pos (by simpa [lenR] using hr)]; rfl }
  obtain ⟨hv, hacc⟩ := valid_sep false M _ _ (tO.at c1A.len) hpre F hF2
  set aft := afterCvx O (sepCode false) F tO c1A.len with haft
  have an : aft.nat = tO.nat := rfl
  have ar : ∀ r, ¬ (64 ≤ r ∧ r < 64 + (m*k+m)) → aft.real r = tO.real r := fun r hr => by
    simp only [aft, afterCvx]; rw [dif_neg (by rw [o7]; omega)]
  have hk : j.val < k := j.2
  obtain ⟨tF, eF, hF⟩ := post_cvx aft m k j.val n (tyL L) hk (by rw [an, o1]) (by rw [an, o2]) (by rw [an, o3])
    (by rw [an, o4]) (by rw [an, o5]) (by rw [an, o6]) (by rw [an, o9]) (by rw [an, o11]) (by rw [an, o16])
    (by rw [an, o17]) (by rw [an, o19]) (fun l hl => by rw [an, oty l hl])
    (fun l hl => by simp [tyL, show l < L.length from hl])
  obtain ⟨n', hrun⟩ := run_shape O c1A c2A (sepCode false) F (inMem M j L u) tO tF _ _ eO hv eF F
    (by simp only [stepsA, lenR] at hF1 ⊢; ring_nf at hF1 ⊢; omega)
  refine ⟨_, n', hrun, fun hL => ?_⟩
  simp only [Mem.at_nat]
  have hrv : ∀ b, b < n → aft.real (tyL L b * k + j.val + (64 + (m*k+m) + (lenR m k + 2*n + 1)) + m + m + k)
      = rvL M j L b := fun b hb => by
    have hty : tyL L b < m := by simp [tyL, show b < L.length from hb]
    have : tyL L b * k + j.val < m * k := by
      have : (tyL L b + 1) * k ≤ m * k := Nat.mul_le_mul_right _ hty
      nlinarith
    rw [ar _ (by omega), show tyL L b * k + j.val + (64 + (m*k+m) + (lenR m k + 2*n + 1)) + m + m + k =
      (64 + (m*k+m) + (lenR m k + 2*n + 1)) + (2*m + k + (tyL L b * k + j.val)) by ring,
      ore _ (by simp [lenR]; omega), inMem_real, if_pos (by simp [lenR]; omega)]
    have e : tyL L b = (L[b]'hb).2.val := by simp [tyL, show b < L.length from hb]
    simp only [rvL, dif_pos hb, mrd]
    rw [e, mr_rew M (L[b]'hb).2 j]; simp [show b < L.length from hb]
  have hty' : ∀ b, b < n → tyL L b = tyL' L b := fun _ _ => rfl
  obtain ⟨binj, bsig⟩ := bridge_sig M j L hL
  have hF' := hF (sig M j L)
    (fun a b ha hb h => binj a b ha hb (by
      rwa [cntB_congr _ (rvL M j L) _ (tyL' L) n a ha hrv hty', cntB_congr _ (rvL M j L) _ (tyL' L) n b hb hrv hty']
        at h))
    (fun c hc => ⟨(bsig c hc).1, by
      rw [cntB_congr _ (rvL M j L) _ (tyL' L) n _ (bsig c hc).1 hrv hty']; exact (bsig c hc).2⟩)
  simp only [hF']
  have hpf : ∀ i : Fin m, pval aft.real (64 + (m*k+m) + (lenR m k + 2*n + 1)) m k j.val i.val =
      M.pOff (xOpt O M) i j := by
    intro i
    have hik : i.val*k + j.val < m*k := by have := ik_lt i j; omega
    set HR := 64 + (m*k+m) + (lenR m k + 2*n + 1)
    have g1 : aft.real (64 + (i.val*k + j.val)) = (xOpt O M).edge i j := by
      simp only [aft, afterCvx]
      rw [dif_pos (by rw [o7]; omega)]
      have hD : tO.nat 7 = m*k+m := o7
      simp only [Nat.add_sub_cancel_left]
      rw [solve_congr O M (tO.nat 7) hD {y | sepAccepts (sepCode false) F (tO.at c1A.len) (tO.nat 7) 64 y} _ (fun y => hacc y)
        (fun l => by
          show tO.real (64 + l.val) = cobj M l.val
          by_cases hl : l.val < m*k
          · rw [ob1 _ hl, cobj, if_pos hl]
          · have h7 : l.val < m*k+m := hD ▸ l.2
            obtain ⟨i', hi'⟩ : ∃ i', l.val = m*k + i' := ⟨l.val - m*k, by omega⟩
            rw [hi', ob2 _ (by omega), cobj, if_neg (by omega)])]
      simp only [xOpt, decV_edge]
    have g2 : aft.real (HR + m + m + j.val) = M.onRate j := by
      rw [ar _ (by simp only [HR]; omega), show HR + m + m + j.val = HR + (2*m + j.val) by ring,
        ore _ (by simp [lenR]; omega), inMem_real, if_pos (by simp [lenR]; omega)]
      simp [mrd, mr_on M j]
    have g3 : aft.real (HR + i.val) = M.offRate i := by
      rw [ar _ (by simp only [HR]; omega), ore _ (by simp [lenR]; omega), inMem_real,
        if_pos (by simp [lenR]; omega)]
      simp [mrd, mr_off M i]
    have g4 : aft.real (HR + m + i.val) = M.patience i := by
      rw [ar _ (by simp only [HR]; omega), show HR + m + i.val = HR + (m + i.val) by ring,
        ore _ (by simp [lenR]; omega), inMem_real, if_pos (by simp [lenR]; omega)]
      simp [mrd, mr_pat M i]
    simp only [pval, g1, g2, g3, g4, Market.pOff, zero_sub]
  have hu : ∀ l, l ≤ ((List.range n).map (fun l => pval aft.real (64 + (m*k+m) + (lenR m k + 2*n + 1)) m k
      j.val (tyL L (sig M j L l)))).length →
      aft.real (64 + (m*k+m) + (lenR m k + 2*n + 1) + lenR m k + n + l) = u (L.length + l) := fun l hl => by
    simp only [List.length_map, List.length_range] at hl
    rw [ar _ (by omega), show 64 + (m*k+m) + (lenR m k + 2*n + 1) + lenR m k + n + l =
      64 + (m*k+m) + (lenR m k + 2*n + 1) + (lenR m k + n + l) by ring, ore _ (by omega), inMem_real,
      if_neg (by omega)]
    congr 1; omega
  rw [pivotalSample_congr _ _ (fun l => u (L.length + l)) hu]
  exact bridge_out M j L (fun i => M.pOff (xOpt O M) i j)
    (fun t => pval aft.real (64 + (m*k+m) + (lenR m k + 2*n + 1)) m k j.val t) hpf _
end SBMRam


