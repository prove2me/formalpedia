-- Prove2me | solution 1 for EvenCycleTuran.EvenCount.lower_bound_blowup
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-13T00:02:24.312559+00:00
-- url     : https://prove2.me/submissions/b53031ed-61e7-46ca-aa54-1aefa7110528

import Mathlib
import Definitions.hex_05.hex_2b.Def_EvenCycleTuran_EvenCount_Setting
open Finset SimpleGraph EvenCycleTuran.EvenCount

lemma w13_mod_sub_iff {N x y : ℕ} (hN : 2 ≤ N) (hx : x < N) (hy : y < N) :
    ((N - y + x) % N = 1) ↔ (y + 1) % N = x := by
  by_cases h1 : y < x
  · have e1 : (N - y + x) % N = x - y := by
      have e : N - y + x = (x - y) + N := by omega
      rw [e, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    have e2 : (y + 1) % N = y + 1 := Nat.mod_eq_of_lt (by omega)
    rw [e1, e2]; omega
  · by_cases h2 : y = x
    · subst h2
      have e1 : (N - y + y) % N = 0 := by
        have e : N - y + y = N := by omega
        rw [e]; exact Nat.mod_self N
      rw [e1]
      by_cases h3 : y + 1 < N
      · rw [Nat.mod_eq_of_lt h3]; omega
      · have e2 : (y + 1) % N = 0 := by
          have e : y + 1 = N := by omega
          rw [e]; exact Nat.mod_self N
        rw [e2]; omega
    · have e1 : (N - y + x) % N = N - y + x := Nat.mod_eq_of_lt (by omega)
      rw [e1]
      by_cases h3 : y + 1 < N
      · rw [Nat.mod_eq_of_lt h3]; omega
      · have e2 : (y + 1) % N = 0 := by
          have e : y + 1 = N := by omega
          rw [e]; exact Nat.mod_self N
        rw [e2]; omega

lemma w13_cycle_adj_val {m : ℕ} (hm : 2 ≤ m) {a b : Fin (2*m)} :
    (cycleGraph (2*m)).Adj a b ↔ (b.val + 1) % (2*m) = a.val ∨ (a.val + 1) % (2*m) = b.val := by
  rw [cycleGraph_adj']
  simp only [Fin.val_sub]
  exact or_congr (w13_mod_sub_iff (by omega) a.isLt b.isLt) (w13_mod_sub_iff (by omega) b.isLt a.isLt)

lemma w13_mod_succ {N : ℕ} (hN : 2 ≤ N) (t : ℕ) : (t % N + 1) % N = (t + 1) % N := by
  rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod]
  simp [Nat.mod_eq_of_lt hN]

lemma w13_adj_iff {n l : ℕ} {v w : Fin n} :
    (blowUp n l).Adj v w ↔
      ((l ≤ v.val ∧ w.val < l ∧ (w.val = blowClass l v.val ∨ w.val = (blowClass l v.val + 1) % l)) ∨
       (l ≤ w.val ∧ v.val < l ∧ (v.val = blowClass l w.val ∨ v.val = (blowClass l w.val + 1) % l))) := Iff.rfl

lemma w13_adj_kept {n l : ℕ} {v w : Fin n} (h : (blowUp n l).Adj v w) :
    (v.val < l ∧ l ≤ w.val) ∨ (w.val < l ∧ l ≤ v.val) := by
  rcases (w13_adj_iff.mp h) with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h2, h1⟩

lemma w13_adj_class {n l : ℕ} {y x : Fin n} (_hy : l ≤ y.val) (hx : x.val < l)
    (h : (blowUp n l).Adj y x) :
    x.val = blowClass l y.val ∨ x.val = (blowClass l y.val + 1) % l := by
  rcases (w13_adj_iff.mp h) with ⟨-, -, h3⟩ | ⟨h1, -, -⟩
  · exact h3
  · omega

lemma w13_bc_lt {l : ℕ} (hl : 0 < l) (v : ℕ) : blowClass l v < l := Nat.mod_lt _ hl

lemma w13_cast_succ_mod (c l : ℕ) : (((c + 1) % l : ℕ) : ZMod l) = (c : ZMod l) + 1 := by
  rw [ZMod.natCast_mod]; simp

lemma w13_natCast_inj {a b l : ℕ} (ha : a < l) (hb : b < l)
    (h : (a : ZMod l) = (b : ZMod l)) : a = b :=
  Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff a b l).mp h) ha hb

lemma w13_zmod_cancel {l j₁ j₂ : ℕ} {d : ZMod l} (hd : d = 1 ∨ d = -1)
    (h : (j₁ : ZMod l) * d = (j₂ : ZMod l) * d) : (j₁ : ZMod l) = (j₂ : ZMod l) := by
  rcases hd with rfl | rfl
  · simpa using h
  · simp only [mul_neg, mul_one] at h
    exact neg_inj.mp h

lemma w13_two_ne_zero {l : ℕ} (hl : 3 ≤ l) : ((2 : ℕ) : ZMod l) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  have := Nat.le_of_dvd (by omega) hd
  omega

lemma w13_exists_sequences {n l m : ℕ} (hm : 3 ≤ m) {f : Fin (2*m) → Fin n}
    (hf : Function.Injective f)
    (hhom : ∀ a b, (cycleGraph (2*m)).Adj a b → (blowUp n l).Adj (f a) (f b)) :
    ∃ P Y : ℕ → Fin n,
      (∀ j, (P j).val < l) ∧ (∀ j, l ≤ (Y j).val) ∧
      (∀ j, (blowUp n l).Adj (P j) (Y j)) ∧ (∀ j, (blowUp n l).Adj (Y j) (P (j+1))) ∧
      (∀ j, P (j+m) = P j) ∧ (∀ j, Y (j+m) = Y j) ∧
      (∀ j, P (j+1) ≠ P j) ∧ (∀ j, P (j+2) ≠ P j) ∧
      (∀ j, ∃ i, f i = P j) ∧ (∀ j, ∃ i, f i = Y j) ∧
      (∀ i, ∃ j < m, P j = f i ∨ Y j = f i) := by
  classical
  set F : ℕ → Fin n := fun t => f ⟨t % (2*m), Nat.mod_lt t (by omega)⟩ with hF
  have hFper : ∀ t, F (t + 2*m) = F t := by
    intro t
    simp only [hF]
    congr 1
    apply Fin.ext
    show (t + 2*m) % (2*m) = t % (2*m)
    exact Nat.add_mod_right t (2*m)
  have hFadj : ∀ t, (blowUp n l).Adj (F t) (F (t+1)) := by
    intro t
    apply hhom
    rw [w13_cycle_adj_val (by omega)]
    right
    show (t % (2*m) + 1) % (2*m) = (t+1) % (2*m)
    exact w13_mod_succ (by omega) t
  have hFne : ∀ {s t : ℕ}, (s : ZMod (2*m)) ≠ (t : ZMod (2*m)) → F s ≠ F t := by
    intro s t hst heq
    apply hst
    have heq' : f ⟨s % (2*m), Nat.mod_lt s (by omega)⟩ = f ⟨t % (2*m), Nat.mod_lt t (by omega)⟩ := heq
    have hval : s % (2*m) = t % (2*m) := congrArg Fin.val (hf heq')
    rw [← ZMod.natCast_mod s (2*m), ← ZMod.natCast_mod t (2*m), hval]
  have hstep : ∀ t, ((F (t+1)).val < l) ↔ ¬ ((F t).val < l) := by
    intro t
    rcases w13_adj_kept (hFadj t) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> intro h <;> omega
  have hEven : ∀ j, ((F (2*j)).val < l) ↔ ((F 0).val < l) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have e1 := hstep (2*j+1)
      have e2 := hstep (2*j)
      rw [show 2*(j+1) = 2*j+1+1 by ring]
      exact e1.trans ((not_congr e2).trans (not_not.trans ih))
  have hOdd : ∀ j, ((F (2*j+1)).val < l) ↔ ¬ ((F 0).val < l) :=
    fun j => (hstep (2*j)).trans (not_congr (hEven j))
  by_cases h0 : (F 0).val < l
  · refine ⟨fun j => F (2*j), fun j => F (2*j+1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; exact (hEven j).mpr h0
    · intro j
      have hnk : ¬ ((F (2*j+1)).val < l) := fun hk => (hOdd j).mp hk h0
      show l ≤ (F (2*j+1)).val
      omega
    · intro j; exact hFadj (2*j)
    · intro j
      show (blowUp n l).Adj (F (2*j+1)) (F (2*(j+1)))
      rw [show 2*(j+1) = 2*j+1+1 by ring]
      exact hFadj (2*j+1)
    · intro j
      show F (2*(j+m)) = F (2*j)
      rw [show 2*(j+m) = 2*j+2*m by ring]
      exact hFper (2*j)
    · intro j
      show F (2*(j+m)+1) = F (2*j+1)
      rw [show 2*(j+m)+1 = (2*j+1)+2*m by ring]
      exact hFper (2*j+1)
    · intro j
      apply hFne
      intro hcast
      have h2 : ((2 : ℕ) : ZMod (2*m)) = 0 := by
        have h := hcast
        push_cast at h
        linear_combination h
      have hdvd : 2*m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (2*m)).mp h2
      have := Nat.le_of_dvd (by norm_num) hdvd
      omega
    · intro j
      apply hFne
      intro hcast
      have h4 : ((4 : ℕ) : ZMod (2*m)) = 0 := by
        have h := hcast
        push_cast at h
        linear_combination h
      have hdvd : 2*m ∣ 4 := (ZMod.natCast_eq_zero_iff 4 (2*m)).mp h4
      have := Nat.le_of_dvd (by norm_num) hdvd
      omega
    · intro j; exact ⟨⟨2*j % (2*m), Nat.mod_lt _ (by omega)⟩, rfl⟩
    · intro j; exact ⟨⟨(2*j+1) % (2*m), Nat.mod_lt _ (by omega)⟩, rfl⟩
    · intro i
      by_cases hev : Even i.val
      · obtain ⟨j, hj⟩ := hev
        refine ⟨j, by omega, Or.inl ?_⟩
        show F (2*j) = f i
        simp only [hF]
        congr 1
        apply Fin.ext
        show (2*j) % (2*m) = i.val
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · have hodd : Odd i.val := Nat.not_even_iff_odd.mp hev
        obtain ⟨j, hj⟩ := hodd
        refine ⟨j, by omega, Or.inr ?_⟩
        show F (2*j+1) = f i
        simp only [hF]
        congr 1
        apply Fin.ext
        show (2*j+1) % (2*m) = i.val
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
  · refine ⟨fun j => F (2*j+1), fun j => F (2*j+2), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; exact (hOdd j).mpr h0
    · intro j
      have hnk : ¬ ((F (2*j+2)).val < l) := by
        rw [show 2*j+2 = 2*(j+1) by ring]
        exact fun hk => h0 ((hEven (j+1)).mp hk)
      show l ≤ (F (2*j+2)).val
      omega
    · intro j; exact hFadj (2*j+1)
    · intro j
      show (blowUp n l).Adj (F (2*j+2)) (F (2*(j+1)+1))
      rw [show 2*(j+1)+1 = 2*j+2+1 by ring]
      exact hFadj (2*j+2)
    · intro j
      show F (2*(j+m)+1) = F (2*j+1)
      rw [show 2*(j+m)+1 = (2*j+1)+2*m by ring]
      exact hFper (2*j+1)
    · intro j
      show F (2*(j+m)+2) = F (2*j+2)
      rw [show 2*(j+m)+2 = (2*j+2)+2*m by ring]
      exact hFper (2*j+2)
    · intro j
      apply hFne
      intro hcast
      have h2 : ((2 : ℕ) : ZMod (2*m)) = 0 := by
        have h := hcast
        push_cast at h
        linear_combination h
      have hdvd : 2*m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (2*m)).mp h2
      have := Nat.le_of_dvd (by norm_num) hdvd
      omega
    · intro j
      apply hFne
      intro hcast
      have h4 : ((4 : ℕ) : ZMod (2*m)) = 0 := by
        have h := hcast
        push_cast at h
        linear_combination h
      have hdvd : 2*m ∣ 4 := (ZMod.natCast_eq_zero_iff 4 (2*m)).mp h4
      have := Nat.le_of_dvd (by norm_num) hdvd
      omega
    · intro j; exact ⟨⟨(2*j+1) % (2*m), Nat.mod_lt _ (by omega)⟩, rfl⟩
    · intro j; exact ⟨⟨(2*j+2) % (2*m), Nat.mod_lt _ (by omega)⟩, rfl⟩
    · intro i
      by_cases hev : Even i.val
      · obtain ⟨j, hj⟩ := hev
        by_cases hj0 : j = 0
        · refine ⟨m-1, by omega, Or.inr ?_⟩
          show F (2*(m-1)+2) = f i
          rw [show 2*(m-1)+2 = 0+2*m by omega, hFper 0]
          simp only [hF]
          congr 1
          apply Fin.ext
          show 0 % (2*m) = i.val
          simp
          omega
        · refine ⟨j-1, by omega, Or.inr ?_⟩
          show F (2*(j-1)+2) = f i
          rw [show 2*(j-1)+2 = 2*j by omega]
          simp only [hF]
          congr 1
          apply Fin.ext
          show (2*j) % (2*m) = i.val
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
      · have hodd : Odd i.val := Nat.not_even_iff_odd.mp hev
        obtain ⟨j, hj⟩ := hodd
        refine ⟨j, by omega, Or.inl ?_⟩
        show F (2*j+1) = f i
        simp only [hF]
        congr 1
        apply Fin.ext
        show (2*j+1) % (2*m) = i.val
        rw [Nat.mod_eq_of_lt (by omega)]
        omega

lemma w13_structure {n l m : ℕ} {P Y : ℕ → Fin n}
    (hP : ∀ j, (P j).val < l) (hY : ∀ j, l ≤ (Y j).val)
    (hadj1 : ∀ j, (blowUp n l).Adj (P j) (Y j)) (hadj2 : ∀ j, (blowUp n l).Adj (Y j) (P (j+1)))
    (hne1 : ∀ j, P (j+1) ≠ P j) (hne2 : ∀ j, P (j+2) ≠ P j) (hper : ∀ j, P (j+m) = P j) :
    ∃ d : ZMod l, (d = 1 ∨ d = -1) ∧
      (∀ j, ((P j).val : ZMod l) = ((P 0).val : ZMod l) + (j : ZMod l) * d) ∧ l ∣ m := by
  classical
  have hmem : ∀ j, (P j).val = blowClass l (Y j).val ∨ (P j).val = (blowClass l (Y j).val + 1) % l :=
    fun j => w13_adj_class (hY j) (hP j) (hadj1 j).symm
  have hmem1 : ∀ j, (P (j+1)).val = blowClass l (Y j).val ∨ (P (j+1)).val = (blowClass l (Y j).val + 1) % l :=
    fun j => w13_adj_class (hY j) (hP (j+1)) (hadj2 j)
  have hne1' : ∀ j, (P (j+1)).val ≠ (P j).val := fun j h => hne1 j (Fin.ext h)
  set D : ℕ → ZMod l := fun j => ((P (j+1)).val : ZMod l) - ((P j).val : ZMod l) with hD
  have hDmem : ∀ j, D j = 1 ∨ D j = -1 := by
    intro j
    rcases hmem j with hj | hj <;> rcases hmem1 j with hj1 | hj1
    · exact (hne1' j (hj1.trans hj.symm)).elim
    · left
      show ((P (j+1)).val : ZMod l) - ((P j).val : ZMod l) = 1
      rw [hj, hj1, w13_cast_succ_mod]
      simp
    · right
      show ((P (j+1)).val : ZMod l) - ((P j).val : ZMod l) = -1
      rw [hj, hj1, w13_cast_succ_mod]
      ring
    · exact (hne1' j (hj1.trans hj.symm)).elim
  have hDstep : ∀ j, D (j+1) = D j := by
    intro j
    have hback : D (j+1) ≠ - D j := by
      intro heq
      have hz : ((P (j+2)).val : ZMod l) = ((P j).val : ZMod l) := by
        have heq' : ((P (j+1+1)).val : ZMod l) - ((P (j+1)).val : ZMod l)
            = - (((P (j+1)).val : ZMod l) - ((P j).val : ZMod l)) := heq
        linear_combination heq'
      have hval : (P (j+2)).val = (P j).val := w13_natCast_inj (hP (j+2)) (hP j) hz
      exact hne2 j (Fin.ext hval)
    rcases hDmem j with hj | hj <;> rcases hDmem (j+1) with hj1 | hj1 <;>
      rw [hj, hj1] at hback ⊢ <;> simp_all
  have hDall : ∀ j, D j = D 0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [hDstep j, ih]
  have hform : ∀ j, ((P j).val : ZMod l) = ((P 0).val : ZMod l) + (j : ZMod l) * (D 0) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hstepj : ((P (j+1)).val : ZMod l) = ((P j).val : ZMod l) + D j := by
        show ((P (j+1)).val : ZMod l) = ((P j).val : ZMod l) + (((P (j+1)).val : ZMod l) - ((P j).val : ZMod l))
        ring
      rw [hstepj, ih, hDall j]
      push_cast
      ring
  have hdvd : l ∣ m := by
    have hsum := hform m
    have hpm : P m = P 0 := by
      have h := hper 0
      simpa using h
    rw [hpm] at hsum
    have hm0 : (m : ZMod l) * (D 0) = 0 := by linear_combination -hsum
    rcases hDmem 0 with hd | hd
    · rw [hd] at hm0
      simp only [mul_one] at hm0
      exact (ZMod.natCast_eq_zero_iff m l).mp hm0
    · rw [hd] at hm0
      simp only [mul_neg, mul_one] at hm0
      have hm00 : (m : ZMod l) = 0 := neg_eq_zero.mp hm0
      exact (ZMod.natCast_eq_zero_iff m l).mp hm00
  exact ⟨D 0, hDmem 0, hform, hdvd⟩

lemma w13_cycle_free {n l k : ℕ} (hk : 3 ≤ k) (hkl : k < l) :
    (cycleGraph (2*k)).Free (blowUp n l) := by
  rintro ⟨f⟩
  obtain ⟨P, Y, hP, hY, hadj1, hadj2, hPper, _, hne1, hne2, _, _, _⟩ :=
    w13_exists_sequences hk f.injective' (fun a b h => f.toHom.map_rel h)
  obtain ⟨d, _, _, hdvd⟩ := w13_structure hP hY hadj1 hadj2 hne1 hne2 hPper
  have := Nat.le_of_dvd (by omega) hdvd
  omega

lemma w13_classify {n l : ℕ} (hl : 3 ≤ l) {f : Fin (2*l) → Fin n}
    (hf : Function.Injective f)
    (hhom : ∀ a b, (cycleGraph (2*l)).Adj a b → (blowUp n l).Adj (f a) (f b)) :
    ∃ P Y : ℕ → Fin n,
      (∀ j, (P j).val < l) ∧ (∀ j, l ≤ (Y j).val) ∧
      (∀ j, (blowUp n l).Adj (P j) (Y j)) ∧ (∀ j, (blowUp n l).Adj (Y j) (P (j+1))) ∧
      (∀ j, ∃ i, f i = P j) ∧ (∀ j, ∃ i, f i = Y j) ∧
      (∀ i, ∃ j < l, P j = f i ∨ Y j = f i) ∧
      (∀ i : Fin l, ∃ j < l, (P j).val = i.val) ∧
      (∀ i : Fin l, ∃ j < l, blowClass l (Y j).val = i.val) ∧
      (∀ j₁ j₂ : ℕ, j₁ < l → j₂ < l → blowClass l (Y j₁).val = blowClass l (Y j₂).val → j₁ = j₂) := by
  classical
  obtain ⟨P, Y, hP, hY, hadj1, hadj2, hPper, hYper, hne1, hne2, hPrange, hYrange, hcov⟩ :=
    w13_exists_sequences hl hf hhom
  obtain ⟨d, hd, hform, -⟩ := w13_structure hP hY hadj1 hadj2 hne1 hne2 hPper
  have hstep : ∀ j, ((P (j+1)).val : ZMod l) = ((P j).val : ZMod l) + d := by
    intro j
    rw [hform (j+1), hform j]
    push_cast
    ring
  have hmem : ∀ j, (P j).val = blowClass l (Y j).val ∨ (P j).val = (blowClass l (Y j).val + 1) % l :=
    fun j => w13_adj_class (hY j) (hP j) (hadj1 j).symm
  have hmem1 : ∀ j, (P (j+1)).val = blowClass l (Y j).val ∨ (P (j+1)).val = (blowClass l (Y j).val + 1) % l :=
    fun j => w13_adj_class (hY j) (hP (j+1)) (hadj2 j)
  have hne1' : ∀ j, (P (j+1)).val ≠ (P j).val := fun j h => hne1 j (Fin.ext h)
  have hclass1 : d = 1 → ∀ j, blowClass l (Y j).val = (P j).val := by
    intro hd1 j
    rcases hmem j with hj | hj
    · exact hj.symm
    · exfalso
      have hj1 : (P (j+1)).val = blowClass l (Y j).val := by
        rcases hmem1 j with h | h
        · exact h
        · exact (hne1' j (h.trans hj.symm)).elim
      have hz := hstep j
      rw [hd1, hj, hj1, w13_cast_succ_mod] at hz
      have h2 : ((2 : ℕ) : ZMod l) = 0 := by linear_combination -hz
      exact w13_two_ne_zero hl h2
  have hclass2 : d = -1 → ∀ j, blowClass l (Y j).val = (P (j+1)).val := by
    intro hd1 j
    rcases hmem1 j with hj1 | hj1
    · exact hj1.symm
    · exfalso
      have hj : (P j).val = blowClass l (Y j).val := by
        rcases hmem j with h | h
        · exact h
        · exact (hne1' j (hj1.trans h.symm)).elim
      have hz := hstep j
      rw [hd1, hj, hj1, w13_cast_succ_mod] at hz
      have h2 : ((2 : ℕ) : ZMod l) = 0 := by linear_combination hz
      exact w13_two_ne_zero hl h2
  have hP1inj : ∀ j₁ j₂ : ℕ, j₁ < l → j₂ < l → (P j₁).val = (P j₂).val → j₁ = j₂ := by
    intro j₁ j₂ hj₁ hj₂ hval
    have hz : ((P j₁).val : ZMod l) = ((P j₂).val : ZMod l) := by rw [hval]
    rw [hform j₁, hform j₂] at hz
    have hmul : (j₁ : ZMod l) * d = (j₂ : ZMod l) * d := by linear_combination hz
    exact w13_natCast_inj hj₁ hj₂ (w13_zmod_cancel hd hmul)
  have hCinj : ∀ j₁ j₂ : ℕ, j₁ < l → j₂ < l → blowClass l (Y j₁).val = blowClass l (Y j₂).val → j₁ = j₂ := by
    intro j₁ j₂ hj₁ hj₂ hbc
    rcases hd with hd1 | hd1
    · rw [hclass1 hd1 j₁, hclass1 hd1 j₂] at hbc
      exact hP1inj j₁ j₂ hj₁ hj₂ hbc
    · rw [hclass2 hd1 j₁, hclass2 hd1 j₂] at hbc
      have hz : ((P (j₁+1)).val : ZMod l) = ((P (j₂+1)).val : ZMod l) := by rw [hbc]
      rw [hform (j₁+1), hform (j₂+1)] at hz
      have hmul : ((j₁+1 : ℕ) : ZMod l) * d = ((j₂+1 : ℕ) : ZMod l) * d := by linear_combination hz
      have hcast := w13_zmod_cancel (Or.inr hd1) hmul
      push_cast at hcast
      have hz2 : (j₁ : ZMod l) = (j₂ : ZMod l) := by linear_combination hcast
      exact w13_natCast_inj hj₁ hj₂ hz2
  refine ⟨P, Y, hP, hY, hadj1, hadj2, hPrange, hYrange, hcov, ?_, ?_, ?_⟩
  · have hinj : Function.Injective (fun j : Fin l => (⟨(P j.val).val, hP j.val⟩ : Fin l)) := by
      intro a₁ a₂ heq
      have hval : (P a₁.val).val = (P a₂.val).val := congrArg (fun x : Fin l => x.val) heq
      exact Fin.ext (hP1inj a₁.val a₂.val a₁.isLt a₂.isLt hval)
    have hsurj := Finite.surjective_of_injective hinj
    intro i
    obtain ⟨j, hj⟩ := hsurj i
    exact ⟨j.val, j.isLt, congrArg (fun x : Fin l => x.val) hj⟩
  · have hinj : Function.Injective (fun j : Fin l => (⟨blowClass l (Y j.val).val, w13_bc_lt (by omega) _⟩ : Fin l)) := by
      intro a₁ a₂ heq
      have hval : blowClass l (Y a₁.val).val = blowClass l (Y a₂.val).val := congrArg (fun x : Fin l => x.val) heq
      exact Fin.ext (hCinj a₁.val a₂.val a₁.isLt a₂.isLt hval)
    have hsurj := Finite.surjective_of_injective hinj
    intro i
    obtain ⟨j, hj⟩ := hsurj i
    exact ⟨j.val, j.isLt, congrArg (fun x : Fin l => x.val) hj⟩
  · exact hCinj

def w13_subgraph {n l : ℕ} (y : Fin l → Fin n) : (blowUp n l).Subgraph where
  verts := {v | v.val < l ∨ ∃ i : Fin l, y i = v}
  Adj a b := (blowUp n l).Adj a b ∧ (a.val < l ∨ ∃ i : Fin l, y i = a) ∧ (b.val < l ∨ ∃ i : Fin l, y i = b)
  adj_sub h := h.1
  edge_vert h := h.2.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩

lemma w13_iso {n l : ℕ} (hl : 3 ≤ l) (hn : l ≤ n) (y : Fin l → Fin n)
    (hy : ∀ i, l ≤ (y i).val) (hyc : ∀ i, blowClass l (y i).val = i.val) :
    Nonempty ((cycleGraph (2*l)) ≃g (w13_subgraph y).coe) := by
  classical
  set fy : Fin (2*l) → Fin n := fun t =>
    if Even t.val then ⟨t.val / 2, by have h := t.isLt; omega⟩
    else y ⟨t.val / 2, by have h := t.isLt; omega⟩ with hfy
  have hfy_even : ∀ {t : Fin (2*l)}, Even t.val → fy t = ⟨t.val / 2, by have h := t.isLt; omega⟩ := by
    intro t ht
    simp only [hfy, if_pos ht]
  have hfy_odd : ∀ {t : Fin (2*l)}, ¬ Even t.val → fy t = y ⟨t.val / 2, by have h := t.isLt; omega⟩ := by
    intro t ht
    simp only [hfy, if_neg ht]
  have hfy_even_val : ∀ {t : Fin (2*l)}, Even t.val → (fy t).val = t.val / 2 := by
    intro t ht
    rw [hfy_even ht]
  have hfymem : ∀ t : Fin (2*l), (fy t).val < l ∨ ∃ i : Fin l, y i = fy t := by
    intro t
    by_cases ht : Even t.val
    · left
      rw [hfy_even_val ht]
      have h := t.isLt
      omega
    · right
      exact ⟨⟨t.val / 2, by have h := t.isLt; omega⟩, (hfy_odd ht).symm⟩
  have hfykept : ∀ {t : Fin (2*l)}, Even t.val → (fy t).val < l := by
    intro t ht
    rw [hfy_even_val ht]
    have h := t.isLt
    omega
  have hfycopy : ∀ {t : Fin (2*l)}, ¬ Even t.val → l ≤ (fy t).val := by
    intro t ht
    rw [hfy_odd ht]
    exact hy _
  have hfybc : ∀ {t : Fin (2*l)}, ¬ Even t.val → blowClass l (fy t).val = t.val / 2 := by
    intro t ht
    rw [hfy_odd ht]
    exact hyc _
  have hfwd : ∀ {a b : Fin (2*l)}, (a.val + 1) % (2*l) = b.val → (blowUp n l).Adj (fy a) (fy b) := by
    intro a b hab
    by_cases haE : Even a.val
    · obtain ⟨i, hi⟩ := haE
      have hi_lt : i < l := by have h := a.isLt; omega
      have hbval : b.val = 2*i+1 := by
        have e1 : (a.val + 1) % (2*l) = 2*i+1 := by
          rw [hi, show i+i+1 = 2*i+1 by ring]
          exact Nat.mod_eq_of_lt (by omega)
        exact hab.symm.trans e1
      have hbE : ¬ Even b.val := by
        rw [hbval]
        intro hrr
        obtain ⟨r, hr⟩ := hrr
        omega
      have hfya : fy a = ⟨i, by omega⟩ := by
        rw [hfy_even ⟨i, hi⟩]
        apply Fin.ext
        show a.val / 2 = i
        omega
      have hfybb : fy b = y ⟨i, hi_lt⟩ := by
        rw [hfy_odd hbE]
        congr 1
        apply Fin.ext
        show b.val / 2 = i
        omega
      rw [hfya, hfybb]
      apply w13_adj_iff.mpr
      right
      refine ⟨hy _, hi_lt, Or.inl ?_⟩
      show i = blowClass l (y ⟨i, hi_lt⟩).val
      exact (hyc ⟨i, hi_lt⟩).symm
    · obtain ⟨i, hi⟩ := Nat.not_even_iff_odd.mp haE
      have hi_lt : i < l := by have h := a.isLt; omega
      have hfya : fy a = y ⟨i, hi_lt⟩ := by
        rw [hfy_odd haE]
        congr 1
        apply Fin.ext
        show a.val / 2 = i
        omega
      by_cases hsucc : i + 1 < l
      · have hbval : b.val = 2*i+2 := by
          have e1 : (a.val + 1) % (2*l) = 2*i+2 := by
            rw [hi, show 2*i+1+1 = 2*i+2 by ring]
            exact Nat.mod_eq_of_lt (by omega)
          omega
        have hbE : Even b.val := ⟨i+1, by rw [hbval]; ring⟩
        have hfyb : fy b = ⟨i+1, by omega⟩ := by
          rw [hfy_even hbE]
          apply Fin.ext
          show b.val / 2 = i+1
          omega
        rw [hfya, hfyb]
        apply w13_adj_iff.mpr
        left
        refine ⟨hy _, hsucc, Or.inr ?_⟩
        show i + 1 = (blowClass l (y ⟨i, hi_lt⟩).val + 1) % l
        rw [hyc]
        show i + 1 = (i + 1) % l
        exact (Nat.mod_eq_of_lt hsucc).symm
      · have hi_eq : i + 1 = l := by omega
        have hbval : b.val = 0 := by
          have e1 : (a.val + 1) % (2*l) = 0 := by
            have e : a.val + 1 = 2*l := by omega
            rw [e]
            exact Nat.mod_self _
          omega
        have hbE : Even b.val := ⟨0, by omega⟩
        have hfyb : fy b = ⟨0, by omega⟩ := by
          rw [hfy_even hbE]
          apply Fin.ext
          show b.val / 2 = 0
          omega
        rw [hfya, hfyb]
        apply w13_adj_iff.mpr
        left
        refine ⟨hy _, (by omega : (0 : ℕ) < l), Or.inr ?_⟩
        show 0 = (blowClass l (y ⟨i, hi_lt⟩).val + 1) % l
        rw [hyc]
        show 0 = (i + 1) % l
        rw [hi_eq]
        exact (Nat.mod_self _).symm
  have hback : ∀ {a b : Fin (2*l)}, (fy a).val < l → l ≤ (fy b).val →
      (blowUp n l).Adj (fy a) (fy b) → (cycleGraph (2*l)).Adj a b := by
    intro a b haK hbC hG
    have haE : Even a.val := by
      by_contra hna
      have h := hfycopy hna
      omega
    have hbE : ¬ Even b.val := fun hb => by
      have h := hfykept hb
      omega
    obtain ⟨i, hi⟩ := haE
    obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hbE
    have hi_lt : i < l := by have h := a.isLt; omega
    have hj_lt : j < l := by have h := b.isLt; omega
    have hclass : i = j ∨ i = (j + 1) % l := by
      have hc := w13_adj_class hbC haK hG.symm
      rw [hfy_even_val ⟨i, hi⟩, hfybc hbE] at hc
      have e1 : a.val / 2 = i := by omega
      have e2 : b.val / 2 = j := by omega
      rw [e1, e2] at hc
      exact hc
    apply (w13_cycle_adj_val (by omega : 2 ≤ l)).mpr
    rcases hclass with hij | hij
    · right
      subst hij
      show (a.val + 1) % (2*l) = b.val
      rw [hi, hj, show i+i+1 = 2*i+1 by ring, Nat.mod_eq_of_lt (by have h := b.isLt; omega)]
    · left
      show (b.val + 1) % (2*l) = a.val
      by_cases hsucc : j + 1 < l
      · have hi2 : i = j + 1 := by rw [hij, Nat.mod_eq_of_lt hsucc]
        rw [hj, hi, show 2*j+1+1 = 2*j+2 by ring, Nat.mod_eq_of_lt (by omega)]
        omega
      · have hj_eq : j + 1 = l := by omega
        have hi0 : i = 0 := by
          rw [hij, hj_eq]
          exact Nat.mod_self _
        rw [hj, hi, show 2*j+1+1 = 2*l by omega, Nat.mod_self]
        omega
  have hkey : ∀ {a b : Fin (2*l)}, (cycleGraph (2*l)).Adj a b ↔ (blowUp n l).Adj (fy a) (fy b) := by
    intro a b
    constructor
    · intro hC
      rcases (w13_cycle_adj_val (by omega : 2 ≤ l)).mp hC with h | h
      · exact (hfwd h).symm
      · exact hfwd h
    · intro hG
      rcases w13_adj_kept hG with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hback h1 h2 hG
      · exact (hback h1 h2 hG.symm).symm
  refine ⟨{
    toEquiv := {
      toFun := fun t => ⟨fy t, hfymem t⟩
      invFun := fun v => if h : (v.val).val < l then ⟨2 * (v.val).val, by have hh := v.property; omega⟩
        else ⟨2 * blowClass l (v.val).val + 1, by have hb := w13_bc_lt (by omega : 0 < l) (v.val).val; omega⟩
      left_inv := by
        intro t
        apply Fin.ext
        show ((if h : (fy t).val < l then (⟨2 * (fy t).val, by omega⟩ : Fin (2*l))
          else ⟨2 * blowClass l (fy t).val + 1, by have hb := w13_bc_lt (by omega : 0 < l) (fy t).val; omega⟩)).val = t.val
        by_cases ht : Even t.val
        · rw [dif_pos (hfykept ht)]
          show 2 * (fy t).val = t.val
          rw [hfy_even_val ht]
          obtain ⟨j, hj⟩ := ht
          omega
        · rw [dif_neg (by have h := hfycopy ht; omega)]
          show 2 * blowClass l (fy t).val + 1 = t.val
          rw [hfybc ht]
          obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp ht
          omega
      right_inv := by
        intro v
        apply Subtype.ext
        apply Fin.ext
        show (fy (if h : (v.val).val < l then (⟨2 * (v.val).val, by have hh := v.property; omega⟩ : Fin (2*l))
          else ⟨2 * blowClass l (v.val).val + 1, by have hb := w13_bc_lt (by omega : 0 < l) (v.val).val; omega⟩)).val = (v.val).val
        by_cases hv : (v.val).val < l
        · rw [dif_pos hv]
          have hE : Even (2 * (v.val).val) := ⟨(v.val).val, by ring⟩
          rw [hfy_even_val hE]
          simp
        · rw [dif_neg hv]
          have hE : ¬ Even (2 * blowClass l (v.val).val + 1) := by
            intro hrr
            obtain ⟨r, hr⟩ := hrr
            omega
          rw [hfy_odd hE]
          have hbc2 : blowClass l (v.val).val < l := w13_bc_lt (by omega) _
          have hidx : (⟨(2 * blowClass l (v.val).val + 1) / 2, by have h := (⟨2 * blowClass l (v.val).val + 1, by omega⟩ : Fin (2*l)).isLt; omega⟩ : Fin l)
              = ⟨blowClass l (v.val).val, hbc2⟩ := by
            apply Fin.ext
            show (2 * blowClass l (v.val).val + 1) / 2 = blowClass l (v.val).val
            omega
          rw [hidx]
          have hvmem : (v.val).val < l ∨ ∃ i : Fin l, y i = v.val := v.property
          rcases hvmem with hlt | ⟨i, hi⟩
          · exact absurd hlt hv
          · have hbc3 : blowClass l (v.val).val = i.val := by
              rw [← hi]
              exact hyc i
            have e : (⟨blowClass l (v.val).val, hbc2⟩ : Fin l) = i := Fin.ext hbc3
            rw [e, hi]
    }
    map_rel_iff' := by
      intro a b
      show (w13_subgraph y).Adj (fy a) (fy b) ↔ (cycleGraph (2*l)).Adj a b
      constructor
      · intro h
        exact (hkey).mpr h.1
      · intro h
        exact ⟨hkey.mp h, hfymem a, hfymem b⟩
  }⟩

lemma w13_mem_blowClassSet {n l : ℕ} (i : Fin l) (v : Fin n) :
    v ∈ blowClassSet n l i.val ↔ l ≤ v.val ∧ blowClass l v.val = i.val := by
  simp [blowClassSet]

lemma w13_filter_image {n l : ℕ} (hl : 3 ≤ l) (hn : 2*l ≤ n) :
    (@Finset.filter _ (fun G' : (blowUp n l).Subgraph => Nonempty ((cycleGraph (2*l)) ≃g G'.coe))
      (fun G' => Classical.propDecidable _) Finset.univ)
      = @Finset.image _ _ (Classical.decEq _)
        (fun t : (i : Fin l) → {v : Fin n // v ∈ blowClassSet n l i.val} =>
          w13_subgraph (fun i => (t i).val)) Finset.univ := by
  classical
  ext G'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, true_and]
  constructor
  · rintro ⟨e⟩
    set f : Fin (2*l) → Fin n := fun i => (e i).val with hfdef
    have hf_inj : Function.Injective f := Subtype.coe_injective.comp e.toEquiv.injective
    have hf_hom : ∀ a b, (cycleGraph (2*l)).Adj a b → (blowUp n l).Adj (f a) (f b) := by
      intro a b hab
      have h1 : G'.coe.Adj (e a) (e b) := (e.map_adj_iff).mpr hab
      have h2 : G'.Adj (f a) (f b) := h1
      exact G'.adj_sub h2
    obtain ⟨P, Y, hP, hY, hadj1, hadj2, hPrange, hYrange, hcov, hPcov, hCcov, hCinj⟩ :=
      w13_classify hl hf_inj hf_hom
    have hchoose : ∀ i : Fin l, ∃ j : Fin l, blowClass l (Y j.val).val = i.val := by
      intro i
      obtain ⟨j, hj_lt, hj⟩ := hCcov i
      exact ⟨⟨j, hj_lt⟩, hj⟩
    choose jof hjof_bc using hchoose
    set t : (i : Fin l) → {v : Fin n // v ∈ blowClassSet n l i.val} :=
      fun i => ⟨Y (jof i).val, (w13_mem_blowClassSet i _).mpr ⟨hY _, hjof_bc i⟩⟩ with htdef
    have hverts : G'.verts = (w13_subgraph (fun i => (t i).val)).verts := by
      ext v
      constructor
      · intro hv
        show v.val < l ∨ ∃ i : Fin l, (t i).val = v
        obtain ⟨s, hs⟩ : ∃ s, f s = v := by
          obtain ⟨s, hs⟩ := e.toEquiv.surjective ⟨v, hv⟩
          exact ⟨s, congrArg Subtype.val hs⟩
        obtain ⟨j, hj_lt, hj⟩ := hcov s
        rcases hj with hj | hj
        · left
          rw [← hs, ← hj]
          exact hP j
        · right
          have hc_lt : blowClass l (Y j).val < l := w13_bc_lt (by omega) _
          refine ⟨⟨blowClass l (Y j).val, hc_lt⟩, ?_⟩
          show Y (jof ⟨blowClass l (Y j).val, hc_lt⟩).val = v
          have hjeq : (jof ⟨blowClass l (Y j).val, hc_lt⟩).val = j :=
            hCinj _ _ (jof _).isLt hj_lt (hjof_bc _)
          rw [hjeq]
          exact hj.trans hs
      · intro hv
        have hv' : v.val < l ∨ ∃ i : Fin l, (t i).val = v := hv
        rcases hv' with hvk | ⟨i, hi⟩
        · obtain ⟨j, hj_lt, hj⟩ := hPcov ⟨v.val, hvk⟩
          obtain ⟨s, hs⟩ := hPrange j
          have hPv : P j = v := Fin.ext hj
          rw [← hPv, ← hs]
          exact (e s).property
        · obtain ⟨s, hs⟩ := hYrange (jof i).val
          rw [← hi]
          show Y (jof i).val ∈ G'.verts
          rw [← hs]
          exact (e s).property
    refine ⟨t, ?_⟩
    apply SimpleGraph.Subgraph.ext hverts.symm
    funext a b
    apply propext
    have key : ∀ {a b : Fin n} (ha' : a ∈ G'.verts) (hb' : b ∈ G'.verts),
        (b.val < l ∨ ∃ i : Fin l, (t i).val = b) → a.val < l → l ≤ b.val →
        (blowUp n l).Adj a b → G'.Adj a b := by
      intro a b ha' hb' hbΦ haK hbC hGadj
      obtain ⟨i₀, hi₀⟩ : ∃ i : Fin l, (t i).val = b := by
        rcases hbΦ with h | h
        · omega
        · exact h
      set tpos : Fin (2*l) := e.symm ⟨b, hb'⟩ with htpos
      set spos : Fin (2*l) := e.symm ⟨a, ha'⟩ with hspos
      have het : e tpos = ⟨b, hb'⟩ := e.toEquiv.apply_symm_apply _
      have hes : e spos = ⟨a, ha'⟩ := e.toEquiv.apply_symm_apply _
      have hft : f tpos = b := congrArg Subtype.val het
      have hfs : f spos = a := congrArg Subtype.val hes
      set t₁ : Fin (2*l) := ⟨(tpos.val + 1) % (2*l), Nat.mod_lt _ (by omega)⟩ with ht₁
      set t₂ : Fin (2*l) := ⟨(tpos.val + 2*l - 1) % (2*l), Nat.mod_lt _ (by omega)⟩ with ht₂
      have hCadj1 : (cycleGraph (2*l)).Adj tpos t₁ :=
        (w13_cycle_adj_val (by omega : 2 ≤ l)).mpr (Or.inr rfl)
      have hCadj2 : (cycleGraph (2*l)).Adj t₂ tpos := by
        apply (w13_cycle_adj_val (by omega : 2 ≤ l)).mpr
        right
        show ((tpos.val + 2*l - 1) % (2*l) + 1) % (2*l) = tpos.val
        rw [w13_mod_succ (by omega : 2 ≤ 2*l) (tpos.val + 2*l - 1)]
        have e1 : tpos.val + 2*l - 1 + 1 = tpos.val + 2*l := by omega
        rw [e1, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt tpos.isLt
      have ht12 : t₁ ≠ t₂ := by
        intro heq
        have hval : (tpos.val + 1) % (2*l) = (tpos.val + 2*l - 1) % (2*l) := congrArg Fin.val heq
        by_cases ht0 : tpos.val = 0
        · rw [ht0] at hval
          rw [Nat.mod_eq_of_lt (show (0:ℕ)+1 < 2*l by omega),
            Nat.mod_eq_of_lt (show 0+2*l-1 < 2*l by omega)] at hval
          omega
        · have e2 : (tpos.val + 2*l - 1) % (2*l) = tpos.val - 1 := by
            rw [show tpos.val + 2*l - 1 = (tpos.val - 1) + 2*l by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by have h := tpos.isLt; omega)
          rw [e2] at hval
          by_cases hlt : tpos.val + 1 < 2*l
          · rw [Nat.mod_eq_of_lt hlt] at hval
            omega
          · have ht_eq : tpos.val + 1 = 2*l := by have h := tpos.isLt; omega
            rw [ht_eq, Nat.mod_self] at hval
            omega
      have hGadj1 : G'.Adj b (f t₁) := by
        have hcoe : G'.coe.Adj (e tpos) (e t₁) := (e.map_adj_iff).mpr hCadj1
        rw [het] at hcoe
        exact hcoe
      have hGadj2 : G'.Adj b (f t₂) := by
        have hcoe : G'.coe.Adj (e tpos) (e t₂) := (e.map_adj_iff).mpr hCadj2.symm
        rw [het] at hcoe
        exact hcoe
      have hk1 : (f t₁).val < l := by
        rcases w13_adj_kept (G'.adj_sub hGadj1) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · omega
        · exact h1
      have hk2 : (f t₂).val < l := by
        rcases w13_adj_kept (G'.adj_sub hGadj2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · omega
        · exact h1
      have hx1mem : (f t₁).val = blowClass l b.val ∨ (f t₁).val = (blowClass l b.val + 1) % l :=
        w13_adj_class hbC hk1 (G'.adj_sub hGadj1)
      have hx2mem : (f t₂).val = blowClass l b.val ∨ (f t₂).val = (blowClass l b.val + 1) % l :=
        w13_adj_class hbC hk2 (G'.adj_sub hGadj2)
      have hamem : a.val = blowClass l b.val ∨ a.val = (blowClass l b.val + 1) % l :=
        w13_adj_class hbC haK hGadj.symm
      have hne12' : (f t₁).val ≠ (f t₂).val := fun h => hf_inj.ne ht12 (Fin.ext h)
      have ha12 : a = f t₁ ∨ a = f t₂ := by
        rcases hamem with ha | ha <;> rcases hx1mem with h1 | h1 <;> rcases hx2mem with h2 | h2
        · exact Or.inl (Fin.ext (ha.trans h1.symm))
        · exact Or.inl (Fin.ext (ha.trans h1.symm))
        · exact Or.inr (Fin.ext (ha.trans h2.symm))
        · exact (hne12' (h1.trans h2.symm)).elim
        · exact (hne12' (h1.trans h2.symm)).elim
        · exact Or.inr (Fin.ext (ha.trans h2.symm))
        · exact Or.inl (Fin.ext (ha.trans h1.symm))
        · exact Or.inl (Fin.ext (ha.trans h1.symm))
      rcases ha12 with ha12 | ha12
      · have hseq : spos = t₁ := hf_inj (hfs.trans ha12)
        have hCadj : (cycleGraph (2*l)).Adj spos tpos := by
          rw [hseq]
          exact hCadj1.symm
        have hcoe := (e.map_adj_iff).mpr hCadj
        rw [hes, het] at hcoe
        exact hcoe
      · have hseq : spos = t₂ := hf_inj (hfs.trans ha12)
        have hCadj : (cycleGraph (2*l)).Adj spos tpos := by
          rw [hseq]
          exact hCadj2
        have hcoe := (e.map_adj_iff).mpr hCadj
        rw [hes, het] at hcoe
        exact hcoe
    constructor
    · intro h
      have h' : (blowUp n l).Adj a b ∧ (a.val < l ∨ ∃ i : Fin l, (t i).val = a) ∧
          (b.val < l ∨ ∃ i : Fin l, (t i).val = b) := h
      obtain ⟨hGadj, haΦ, hbΦ⟩ := h'
      have ha' : a ∈ G'.verts := by
        rw [hverts]
        exact haΦ
      have hb' : b ∈ G'.verts := by
        rw [hverts]
        exact hbΦ
      rcases w13_adj_kept hGadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact key ha' hb' hbΦ h1 h2 hGadj
      · have hh := key hb' ha' haΦ h1 h2 hGadj.symm
        have h2 : G'.coe.Adj ⟨b, hb'⟩ ⟨a, ha'⟩ := hh
        exact h2.symm
    · intro h
      refine ⟨G'.adj_sub h, ?_, ?_⟩
      · have ha : a ∈ G'.verts := G'.edge_vert h
        rw [hverts] at ha
        exact ha
      · have hb : b ∈ G'.verts := G'.edge_vert (G'.adj_symm h)
        rw [hverts] at hb
        exact hb
  · rintro ⟨t, rfl⟩
    apply w13_iso hl (by omega)
    · intro i
      exact ((w13_mem_blowClassSet i _).mp (t i).property).1
    · intro i
      exact ((w13_mem_blowClassSet i _).mp (t i).property).2

lemma w13_subgraph_injective {n l : ℕ} :
    Function.Injective (fun t : (i : Fin l) → {v : Fin n // v ∈ blowClassSet n l i.val} =>
      w13_subgraph (fun i => (t i).val)) := by
  classical
  intro t₁ t₂ heq
  funext i
  apply Subtype.ext
  have hv := congrArg SimpleGraph.Subgraph.verts heq
  have hmem : (t₁ i).val ∈ (w13_subgraph (fun i => (t₂ i).val)).verts := by
    rw [← hv]
    exact Or.inr ⟨i, rfl⟩
  have hmem' : ((t₁ i).val).val < l ∨ ∃ j : Fin l, (t₂ j).val = (t₁ i).val := hmem
  rcases hmem' with hlt | ⟨j, hj⟩
  · have hcopy : l ≤ ((t₁ i).val).val := ((w13_mem_blowClassSet i _).mp (t₁ i).property).1
    omega
  · have h1c : blowClass l ((t₁ i).val).val = i.val := ((w13_mem_blowClassSet i _).mp (t₁ i).property).2
    have h2c : blowClass l ((t₂ j).val).val = j.val := ((w13_mem_blowClassSet j _).mp (t₂ j).property).2
    have hij : i.val = j.val := by
      rw [← h1c, ← h2c]
      congr 1
      exact (congrArg Fin.val hj).symm
    have hij2 : i = j := Fin.ext hij
    subst hij2
    exact hj.symm

lemma w13_count {n l : ℕ} (hl : 3 ≤ l) (hn : 2*l ≤ n) :
    (blowUp n l).copyCount (cycleGraph (2*l)) = ∏ i ∈ Finset.range l, #(blowClassSet n l i) := by
  classical
  have hset := w13_filter_image hl hn
  have hΦinj := w13_subgraph_injective (n := n) (l := l)
  rw [copyCount]
  have h2 : #(@Finset.image _ _ (Classical.decEq _)
      (fun t : (i : Fin l) → {v : Fin n // v ∈ blowClassSet n l i.val} =>
        w13_subgraph (fun i => (t i).val)) Finset.univ) =
      ∏ i ∈ Finset.range l, #(blowClassSet n l i) := by
    rw [Finset.card_image_of_injective _ hΦinj, Finset.card_univ, Fintype.card_pi,
      ← Fin.prod_univ_eq_prod_range (fun i => #(blowClassSet n l i)) l]
    apply Finset.prod_congr rfl
    intro i _
    simp
  rw [← h2]
  apply Finset.card_bij (fun G' _ => G')
  · intro G' hG'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG'
    have hmem : G' ∈ @Finset.filter _ (fun G' : (blowUp n l).Subgraph =>
        Nonempty ((cycleGraph (2*l)) ≃g G'.coe)) (fun G' => Classical.propDecidable _) Finset.univ := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hG'
    rw [hset] at hmem
    exact hmem
  · intro a₁ _ a₂ _ hab
    exact hab
  · intro G' hG'
    rw [← hset] at hG'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG'
    refine ⟨G', ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hG'

theorem solution (l k n : ℕ) (hk : 3 ≤ k) (hkl : k < l) (hn : 2 * l ≤ n) :
    EvenCycleTuran.C4Count.CycleFree {2 * k} (blowUp n l) ∧
    (blowUp n l).copyCount (cycleGraph (2 * l)) =
      ∏ i ∈ Finset.range l, #(blowClassSet n l i) := by
  constructor
  · intro a ha
    rw [Set.mem_singleton_iff] at ha
    subst ha
    exact w13_cycle_free hk hkl
  · exact w13_count (by omega) hn
