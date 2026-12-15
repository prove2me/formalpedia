-- Prove2me | solution 1 for SSNonExt.Supplement.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:05:29.111037+00:00
-- url     : https://prove2.me/submissions/4bdd227f-dd5e-4753-840f-f0d449471c66

import Mathlib
import Definitions.hex_9b.hex_35.Def_SSNonExt_TV
import Definitions.hex_fa.hex_a5.Def_SSNonExt_IsPrivate
import Definitions.hex_03.hex_6f.Def_SSNonExt_Supplement_shrR

namespace SSNonExt.Supplement
open SSNonExt

theorem pmf_map_toReal {K X : Type*} [Fintype K] [Fintype X] [DecidableEq X] (P : PMF K) (f : K → X) (x : X) :
    ((P.map f) x).toReal = ∑ k, if f k = x then (P k).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro k _
    by_cases h : x = f k
    · simp [h]
    · simp [h, Ne.symm h]
  · intro k _
    split_ifs
    · exact PMF.apply_ne_top _ _
    · simp

theorem unif_map_toReal {K X : Type*} [Fintype K] [Fintype X] [DecidableEq X] [DecidableEq K] (s : Finset K) (hs : s.Nonempty)
    (f : K → X) (x : X) :
    ((PMF.uniformOfFinset s hs).map f x).toReal = (∑ k ∈ s, if f k = x then (1:ℝ) else 0) / s.card := by
  rw [pmf_map_toReal]
  have : ∀ k, (if f k = x then ((PMF.uniformOfFinset s hs) k).toReal else 0) =
      if k ∈ s then (if f k = x then (1:ℝ) else 0) / s.card else 0 := by
    intro k
    by_cases h1 : f k = x <;> by_cases h2 : k ∈ s <;> simp [h1, h2, PMF.uniformOfFinset_apply]
  simp only [this]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_div]

theorem tv_eq_zero_of {X : Type*} [Fintype X] (P Q : PMF X) (h : ∀ x, (P x).toReal = (Q x).toReal) : TV P Q = 0 := by
  unfold TV IsingLTL.BeliefProp.tvDist
  simp [h]

theorem tv_ge_event {X : Type*} [Fintype X] [DecidableEq X] (P Q : PMF X) (E : Finset X) :
    |∑ x ∈ E, ((P x).toReal - (Q x).toReal)| ≤ TV P Q := by
  have hP : ∑ x, (P x).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
    have := P.tsum_coe
    rw [tsum_fintype] at this
    simp [this]
  have hQ : ∑ x, (Q x).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
    have := Q.tsum_coe
    rw [tsum_fintype] at this
    simp [this]
  have hsplit : ∑ x, |(P x).toReal - (Q x).toReal| =
      ∑ x ∈ E, |(P x).toReal - (Q x).toReal| + ∑ x ∈ Eᶜ, |(P x).toReal - (Q x).toReal| := by
    rw [← Finset.sum_add_sum_compl E]
  have hz : ∑ x ∈ E, ((P x).toReal - (Q x).toReal) + ∑ x ∈ Eᶜ, ((P x).toReal - (Q x).toReal) = 0 := by
    rw [Finset.sum_add_sum_compl E, Finset.sum_sub_distrib, hP, hQ]; simp
  have h1 := Finset.abs_sum_le_sum_abs (fun x => (P x).toReal - (Q x).toReal) E
  have h2 := Finset.abs_sum_le_sum_abs (fun x => (P x).toReal - (Q x).toReal) Eᶜ
  have h3 : |∑ x ∈ Eᶜ, ((P x).toReal - (Q x).toReal)| = |∑ x ∈ E, ((P x).toReal - (Q x).toReal)| := by
    have : ∑ x ∈ Eᶜ, ((P x).toReal - (Q x).toReal) = -∑ x ∈ E, ((P x).toReal - (Q x).toReal) := by linarith
    rw [this, abs_neg]
  unfold TV IsingLTL.BeliefProp.tvDist
  rw [hsplit]
  linarith


theorem tv_two {X : Type*} [Fintype X] [DecidableEq X] (P Q : PMF X) (x1 x2 : X) (hne : x1 ≠ x2)
    (h : ∀ x, x = x1 ∨ x = x2) :
    TV P Q = |(P x1).toReal - (Q x1).toReal| := by
  have hu : (Finset.univ : Finset X) = {x1, x2} := by
    ext x; simp [h x]
  have hP : (P x1).toReal + (P x2).toReal = 1 := by
    have := P.tsum_coe
    rw [tsum_fintype, hu, Finset.sum_pair hne] at this
    rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), this]; simp
  have hQ : (Q x1).toReal + (Q x2).toReal = 1 := by
    have := Q.tsum_coe
    rw [tsum_fintype, hu, Finset.sum_pair hne] at this
    rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), this]; simp
  unfold TV IsingLTL.BeliefProp.tvDist
  rw [hu, Finset.sum_pair hne]
  have : (P x2).toReal - (Q x2).toReal = -((P x1).toReal - (Q x1).toReal) := by linarith
  rw [this, abs_neg]
  ring

theorem card_V (b : ℕ) (hb : b ≠ 0) : Fintype.card (V b) = 2 ^ b := by
  have := GaloisField.card 2 b hb
  rw [Nat.card_eq_fintype_card] at this
  exact this



theorem sum_fin_range {M : Type*} [AddCommMonoid M] (n : ℕ) (q : Fin n → M) :
    ∑ j : Fin n, q j = ∑ i ∈ Finset.range n, (if h : i < n then q ⟨i, h⟩ else 0) := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  simp [j.2]

theorem sum_split {M : Type*} [AddCommMonoid M] (r : ℕ) (hr : 1 ≤ r) (q : Fin r → M) :
    ∑ j : Fin r, q j = ∑ i : Fin (r - 1), q ⟨i, by omega⟩ + q ⟨r - 1, by omega⟩ := by
  rw [sum_fin_range r q]
  have h : Finset.range r = Finset.range (r - 1 + 1) := by rw [Nat.sub_add_cancel hr]
  rw [h, Finset.sum_range_succ]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < r then q ⟨i, h⟩ else 0) (r - 1)]
    apply Finset.sum_congr rfl
    intro i _
    simp [show (i : ℕ) < r by omega]
  · simp [show r - 1 < r by omega]

theorem sum_pad {b r : ℕ} (hr : 1 ≤ r) (u : Fin (r - 1) → V b) :
    ∑ j : Fin r, pad j u = (∑ i, u i) + ∑ i, u i := by
  rw [sum_split r hr]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp [pad]
  · simp [pad]

theorem sum_pad_zero {b r : ℕ} (hr : 1 ≤ r) (u : Fin (r - 1) → V b) :
    ∑ j : Fin r, pad j u = 0 := by
  rw [sum_pad hr]
  exact CharTwo.add_self_eq_zero _

theorem pad_add {b r : ℕ} (j : Fin r) (u δ : Fin (r - 1) → V b) :
    pad j (u + δ) = pad j u + pad j δ := by
  unfold pad
  split_ifs
  · rfl
  · simp [Finset.sum_add_distrib]

theorem pad_surj {b r : ℕ} (hr : 1 ≤ r) (J : Finset (Fin r)) (hJ : J ≠ Finset.univ) (e : Fin r → V b) :
    ∃ δ : Fin (r - 1) → V b, ∀ j ∈ J, pad j δ = e j := by
  classical
  obtain ⟨js, hjs⟩ : ∃ js, js ∉ J := by
    by_contra h
    push Not at h
    exact hJ (Finset.eq_univ_of_forall h)
  set e' : Fin r → V b := fun j => if j ∈ J then e j else 0 with he'
  set q : Fin r → V b := fun j => if j = js then ∑ i ∈ Finset.univ.erase js, e' i else e' j with hq
  have hsum : ∑ j, q j = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ js)]
    have h1 : q js = ∑ i ∈ Finset.univ.erase js, e' i := by simp [hq]
    have h2 : ∑ j ∈ Finset.univ.erase js, q j = ∑ i ∈ Finset.univ.erase js, e' i := by
      apply Finset.sum_congr rfl
      intro j hj
      have : j ≠ js := Finset.ne_of_mem_erase hj
      simp [hq, this]
    rw [h1, h2]
    exact CharTwo.add_self_eq_zero _
  refine ⟨fun i => q ⟨i, by omega⟩, ?_⟩
  have hlast : (∑ i : Fin (r - 1), q ⟨i, by omega⟩) = q ⟨r - 1, by omega⟩ := by
    have := sum_split r hr q
    rw [hsum] at this
    exact (CharTwo.add_eq_zero.1 this.symm)
  intro j hj
  have hne : j ≠ js := fun h => hjs (h ▸ hj)
  have hqj : q j = e j := by simp [hq, hne, he', hj]
  rw [← hqj]
  unfold pad
  split_ifs with h
  · rfl
  · have : j = ⟨r - 1, by omega⟩ := by
      apply Fin.ext; simp; omega
    rw [hlast, this]

theorem pad_sum_ne {b r : ℕ} (γ : Fin r → V b) (hγ : LinearIndependent (ZMod 2) γ) (S : Finset (Fin r))
    (hS : S.Nonempty) : ∑ j ∈ S, γ j ≠ 0 := by
  classical
  intro h
  have := Fintype.linearIndependent_iff.1 hγ (fun j => if j ∈ S then (1 : ZMod 2) else 0) (by
    simp [Finset.sum_ite_mem, ite_smul]
    exact h)
  obtain ⟨j, hj⟩ := hS
  have := this j
  simp [hj] at this


theorem corr_R {b r : ℕ} (hr : 2 ≤ r) (γ : Fin r → V b) (hγ : LinearIndependent (ZMod 2) γ) :
    PerfectlyCorrect r (shrR (b := b) γ) := by
  classical
  intro J hJ
  have hJu : J = Finset.univ := Finset.eq_univ_of_card J (by simp; have := Finset.card_le_univ J; simp at this; omega)
  subst hJu
  refine ⟨fun x => (∑ j : (Finset.univ : Finset (Fin r)), (x j).2) /
    ∑ j : (Finset.univ : Finset (Fin r)), (if (x j).1 = true then 0 else γ j), ?_⟩
  intro m k
  obtain ⟨u, S, hS⟩ := k
  have hne := pad_sum_ne γ hγ S hS
  have e1 : ∑ j : (Finset.univ : Finset (Fin r)), (shrJ (shrR γ) Finset.univ m (u, ⟨S, hS⟩) j).2 =
      ∑ j : Fin r, (pad j u + (if j ∈ S then γ j * m else 0)) := by
    change ∑ j : (Finset.univ : Finset (Fin r)), (shrR γ m (u, ⟨S, hS⟩) j).2 = _
    rw [Finset.sum_coe_sort Finset.univ (fun j => (shrR γ m (u, ⟨S, hS⟩) j).2)]
    apply Finset.sum_congr rfl
    intro j _
    simp only [shrR]
    split_ifs <;> simp
  have e2 : ∑ j : (Finset.univ : Finset (Fin r)), (if (shrJ (shrR γ) Finset.univ m (u, ⟨S, hS⟩) j).1 = true then 0 else γ j) =
      ∑ j ∈ S, γ j := by
    change ∑ j : (Finset.univ : Finset (Fin r)), (if (shrR γ m (u, ⟨S, hS⟩) j).1 = true then 0 else γ j) = _
    rw [Finset.sum_coe_sort Finset.univ (fun j => if (shrR γ m (u, ⟨S, hS⟩) j).1 = true then 0 else γ j)]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ S)]
    have h1 : ∑ j ∈ Finset.univ.filter (fun j => j ∈ S), (if (shrR γ m (u, ⟨S, hS⟩) j).1 = true then 0 else γ j) = ∑ j ∈ S, γ j := by
      rw [show Finset.univ.filter (fun j => j ∈ S) = S by ext; simp]
      apply Finset.sum_congr rfl
      intro j hj
      simp [shrR, hj]
    have h2 : ∑ j ∈ Finset.univ.filter (fun j => ¬ j ∈ S), (if (shrR γ m (u, ⟨S, hS⟩) j).1 = true then 0 else γ j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp at hj
      simp [shrR, hj]
    rw [h1, h2, add_zero]
  show (∑ j : (Finset.univ : Finset (Fin r)), (shrJ (shrR γ) Finset.univ m (u, ⟨S, hS⟩) j).2) /
    (∑ j : (Finset.univ : Finset (Fin r)), (if (shrJ (shrR γ) Finset.univ m (u, ⟨S, hS⟩) j).1 = true then 0 else γ j)) = m
  rw [e1, e2, Finset.sum_add_distrib, sum_pad_zero (by omega), zero_add]
  rw [div_eq_iff hne]
  have : ∑ j : Fin r, (if j ∈ S then γ j * m else 0) = (∑ j ∈ S, γ j) * m := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_mul]
  rw [this]; ring


abbrev NES (r : ℕ) : Type := {S : Finset (Fin r) // S.Nonempty}

noncomputable def OddK (r : ℕ) : Finset (NES r) := Finset.univ.filter (fun S => Odd S.1.card)
noncomputable def EvenK (r : ℕ) : Finset (NES r) := Finset.univ.filter (fun S => Even S.1.card)

theorem sum_omegaR {b r : ℕ} (φ : KeyR b r → ℝ) (T : Finset (Fin (r - 1) → V b)) :
    ∑ k ∈ OmegaR (r := r) T, φ k = ∑ u ∈ T, ∑ S ∈ OddK r, φ (u, S) + ∑ u ∈ Tᶜ, ∑ S ∈ EvenK r, φ (u, S) := by
  classical
  unfold OmegaR
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have : ∀ u : Fin (r - 1) → V b, ∑ S : NES r, (if (if u ∈ T then Odd S.1.card else Even S.1.card) then φ (u, S) else 0) =
      if u ∈ T then ∑ S ∈ OddK r, φ (u, S) else ∑ S ∈ EvenK r, φ (u, S) := by
    intro u
    by_cases h : u ∈ T
    · simp only [h, if_true, OddK, Finset.sum_filter]
    · simp only [h, if_false, EvenK, Finset.sum_filter]
  simp only [this]
  rw [Finset.sum_ite]
  congr 1
  · apply Finset.sum_congr (by ext; simp)
    intro _ _; rfl
  · apply Finset.sum_congr (by ext; simp)
    intro _ _; rfl

/-- toggle an element -/
def tg {r : ℕ} (js : Fin r) (S : Finset (Fin r)) : Finset (Fin r) :=
  if js ∈ S then S.erase js else insert js S

theorem tg_tg {r : ℕ} (js : Fin r) (S : Finset (Fin r)) : tg js (tg js S) = S := by
  unfold tg
  by_cases h : js ∈ S
  · simp [h]
  · simp [h]

theorem tg_mem {r : ℕ} (js j : Fin r) (hj : j ≠ js) (S : Finset (Fin r)) : j ∈ tg js S ↔ j ∈ S := by
  unfold tg
  split_ifs <;> simp [hj]

theorem tg_odd {r : ℕ} (js : Fin r) (S : Finset (Fin r)) : Odd (tg js S).card ↔ Even S.card := by
  unfold tg
  by_cases h : js ∈ S
  · simp only [h, if_true]
    rw [Finset.card_erase_of_mem h]
    have : 0 < S.card := Finset.card_pos.2 ⟨js, h⟩
    rw [Nat.odd_iff, Nat.even_iff]; omega
  · simp only [h, if_false]
    rw [Finset.card_insert_of_notMem h]
    rw [Nat.odd_iff, Nat.even_iff]; omega

theorem tg_even {r : ℕ} (js : Fin r) (S : Finset (Fin r)) : Even (tg js S).card ↔ Odd S.card := by
  rw [← Nat.not_odd_iff_even, tg_odd, Nat.not_even_iff_odd]

theorem toggle_count {r : ℕ} (js : Fin r) (Q : Finset (Fin r) → Prop) [DecidablePred Q]
    (hQ : ∀ S, Q (tg js S) ↔ Q S) :
    (Finset.univ.filter (fun S : Finset (Fin r) => Q S ∧ Odd S.card)).card =
      (Finset.univ.filter (fun S : Finset (Fin r) => Q S ∧ Even S.card)).card := by
  apply Finset.card_nbij' (tg js) (tg js)
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact ⟨(hQ S).2 hS.1, (tg_even js S).2 hS.2⟩
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact ⟨(hQ S).2 hS.1, (tg_odd js S).2 hS.2⟩
  · intro S _; exact tg_tg js S
  · intro S _; exact tg_tg js S

theorem card_nes_filter {r : ℕ} (P : Finset (Fin r) → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun S : NES r => P S.1)).card =
      (Finset.univ.filter (fun S : Finset (Fin r) => S.Nonempty ∧ P S)).card := by
  apply Finset.card_bij (fun S _ => S.1)
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact ⟨S.2, hS⟩
  · intro S _ S' _ h; exact Subtype.ext h
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact ⟨⟨S, hS.1⟩, by simp [hS.2], rfl⟩

theorem card_odd_even {r : ℕ} (hr : 1 ≤ r) :
    (Finset.univ.filter (fun S : Finset (Fin r) => Odd S.card)).card = 2 ^ (r - 1) ∧
    (Finset.univ.filter (fun S : Finset (Fin r) => Even S.card)).card = 2 ^ (r - 1) := by
  have h1 := toggle_count (⟨0, by omega⟩ : Fin r) (fun _ => True) (by simp)
  simp only [true_and] at h1
  have h2 : (Finset.univ.filter (fun S : Finset (Fin r) => Odd S.card)).card +
      (Finset.univ.filter (fun S : Finset (Fin r) => Even S.card)).card = 2 ^ r := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Finset (Fin r)))) (fun S : Finset (Fin r) => Odd S.card)
    simp only [Nat.not_odd_iff_even] at this
    rw [this]; simp
  have h3 : 2 ^ r = 2 * 2 ^ (r - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega

theorem card_OddK {r : ℕ} (hr : 1 ≤ r) : (OddK r).card = 2 ^ (r - 1) := by
  unfold OddK
  rw [card_nes_filter (fun S => Odd S.card)]
  rw [← (card_odd_even hr).1]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    apply Finset.card_pos.1
    rcases h with ⟨k, hk⟩; omega

theorem card_EvenK {r : ℕ} (hr : 1 ≤ r) : (EvenK r).card = 2 ^ (r - 1) - 1 := by
  unfold EvenK
  rw [card_nes_filter (fun S => Even S.card)]
  have : (Finset.univ.filter (fun S : Finset (Fin r) => S.Nonempty ∧ Even S.card)) =
      (Finset.univ.filter (fun S : Finset (Fin r) => Even S.card)).erase ∅ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨Finset.nonempty_iff_ne_empty.1 h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨Finset.nonempty_iff_ne_empty.2 h1, h2⟩
  rw [this, Finset.card_erase_of_mem (by simp), (card_odd_even hr).2]


theorem view_iff {b r : ℕ} (γ : Fin r → V b) (J : Finset (Fin r)) (x : J → Share b) (m : V b)
    (u : Fin (r - 1) → V b) (S : Finset (Fin r)) :
    let x' : Fin r → Share b := fun j => if h : j ∈ J then x ⟨j, h⟩ else (false, 0)
    let A : Finset (Fin r) := J.filter (fun j => (x' j).1 = false)
    (fun j : J => (if j.1 ∈ S then (false, pad j.1 u + γ j.1 * m) else (true, pad j.1 u) : Share b)) = x ↔
      ((∀ j ∈ J, (j ∈ S ↔ j ∈ A)) ∧
        ∀ j ∈ J, pad j u = (x' j).2 - (if j ∈ A then γ j * m else 0)) := by
  classical
  intro x' A
  constructor
  · intro h
    have hj : ∀ j ∈ J, (if j ∈ S then (false, pad j u + γ j * m) else (true, pad j u) : Share b) = x' j := by
      intro j hj
      have := congrFun h ⟨j, hj⟩
      simp only [x', dif_pos hj]
      exact this
    refine ⟨?_, ?_⟩
    · intro j hjJ
      have := hj j hjJ
      by_cases hS : j ∈ S
      · rw [if_pos hS] at this
        have h1 : (x' j).1 = false := by rw [← this]
        simp [A, hjJ, h1, hS]
      · rw [if_neg hS] at this
        have h1 : (x' j).1 = true := by rw [← this]
        simp [A, hjJ, h1, hS]
    · intro j hjJ
      have := hj j hjJ
      by_cases hS : j ∈ S
      · rw [if_pos hS] at this
        have h1 : (x' j).1 = false := by rw [← this]
        have h2 : (x' j).2 = pad j u + γ j * m := by rw [← this]
        have : j ∈ A := by simp [A, hjJ, h1]
        simp [this, h2]
      · rw [if_neg hS] at this
        have h1 : (x' j).1 = true := by rw [← this]
        have h2 : (x' j).2 = pad j u := by rw [← this]
        have : j ∉ A := by simp [A, hjJ, h1]
        simp [this, h2]
  · rintro ⟨h1, h2⟩
    funext ⟨j, hjJ⟩
    have e1 := h1 j hjJ
    have e2 := h2 j hjJ
    have hx : x ⟨j, hjJ⟩ = x' j := by simp [x', hjJ]
    rw [hx]
    by_cases hS : j ∈ S
    · have hA : j ∈ A := e1.1 hS
      have h3 : (x' j).1 = false := by simpa [A] using (Finset.mem_filter.1 hA).2
      rw [if_pos hS]
      rw [if_pos hA] at e2
      apply Prod.ext
      · simp [h3]
      · simp only; rw [e2]; ring
    · have hA : j ∉ A := fun h => hS (e1.2 h)
      have h3 : (x' j).1 = true := by
        by_contra hc
        apply hA
        simp [A, hjJ]
        simpa using hc
      rw [if_neg hS]
      rw [if_neg hA] at e2
      apply Prod.ext
      · simp [h3]
      · simp only; rw [e2]; ring


theorem priv_R {b r : ℕ} (hr : 2 ≤ r) (γ : Fin r → V b) :
    IsPrivate r 0 (srcClassR (b := b) hr) (shrR γ) := by
  classical
  rintro P ⟨T, rfl⟩ J hJ m m'
  apply le_of_eq
  apply tv_eq_zero_of
  intro x
  unfold srcPR
  rw [unif_map_toReal, unif_map_toReal]
  congr 1
  have hJne : J ≠ Finset.univ := by
    intro h; rw [h] at hJ; simp at hJ
  set x' : Fin r → Share b := fun j => if h : j ∈ J then x ⟨j, h⟩ else (false, 0) with hx'
  set A : Finset (Fin r) := J.filter (fun j => (x' j).1 = false) with hA
  let Q : Finset (Fin r) → Prop := fun S => ∀ j ∈ J, (j ∈ S ↔ j ∈ A)
  let w : V b → Fin r → V b := fun m j => (x' j).2 - (if j ∈ A then γ j * m else 0)
  let pc : V b → (Fin (r - 1) → V b) → ℝ := fun m u => if (∀ j ∈ J, pad j u = w m j) then 1 else 0
  have hN : ∀ m : V b, ∑ k ∈ OmegaR (r := r) T, (if shrJ (shrR γ) J m k = x then (1:ℝ) else 0) =
      (∑ S ∈ OddK r, if Q S.1 then (1:ℝ) else 0) * ∑ u ∈ T, pc m u +
      (∑ S ∈ EvenK r, if Q S.1 then (1:ℝ) else 0) * ∑ u ∈ Tᶜ, pc m u := by
    intro m
    have hv : ∀ (u : Fin (r - 1) → V b) (S : NES r),
        (if shrJ (shrR γ) J m (u, S) = x then (1:ℝ) else 0) = (if Q S.1 then 1 else 0) * pc m u := by
      intro u S
      have := view_iff γ J x m u S.1
      have e : shrJ (shrR γ) J m (u, S) = x ↔ (Q S.1 ∧ ∀ j ∈ J, pad j u = w m j) := by
        exact this
      by_cases h1 : Q S.1 <;> by_cases h2 : (∀ j ∈ J, pad j u = w m j) <;> simp [e, h1, h2, pc]
    rw [sum_omegaR]
    simp only [hv]
    congr 1 <;> rw [Finset.sum_mul_sum, Finset.sum_comm]
  rw [hN m, hN m']
  by_cases hAe : A = ∅
  · have hw : ∀ j ∈ J, w m j = w m' j := by
      intro j hj
      simp [w, hAe]
    have : pc m = pc m' := by
      funext u
      simp only [pc]
      have : (∀ j ∈ J, pad j u = w m j) ↔ (∀ j ∈ J, pad j u = w m' j) :=
        forall₂_congr (fun j hj => by rw [hw j hj])
      simp only [this]
    rw [this]
  · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.2 hAe
    obtain ⟨js, hjs⟩ : ∃ js, js ∉ J := by
      by_contra h
      push Not at h
      exact hJne (Finset.eq_univ_of_forall h)
    -- odd and even counts coincide
    have hQ : ∀ S, Q (tg js S) ↔ Q S := by
      intro S
      apply forall₂_congr
      intro j hj
      rw [tg_mem js j (fun h => hjs (h ▸ hj))]
    have hQne : ∀ S, Q S → S.Nonempty := by
      intro S hS
      obtain ⟨a, ha⟩ := hAne
      have haJ : a ∈ J := (Finset.mem_filter.1 ha).1
      exact ⟨a, (hS a haJ).2 ha⟩
    have hoe : (∑ S ∈ OddK r, if Q S.1 then (1:ℝ) else 0) = ∑ S ∈ EvenK r, if Q S.1 then (1:ℝ) else 0 := by
      have h1 : ∀ (P : Finset (Fin r) → Prop) [DecidablePred P], (∑ S ∈ Finset.univ.filter (fun S : NES r => P S.1), if Q S.1 then (1:ℝ) else 0) =
          ((Finset.univ.filter (fun S : NES r => P S.1 ∧ Q S.1)).card : ℝ) := by
        intro P _
        rw [Finset.sum_boole, Finset.filter_filter]
      have e1 : (∑ S ∈ OddK r, if Q S.1 then (1:ℝ) else 0) = ((Finset.univ.filter (fun S : NES r => Odd S.1.card ∧ Q S.1)).card : ℝ) :=
        h1 (fun S => Odd S.card)
      have e2 : (∑ S ∈ EvenK r, if Q S.1 then (1:ℝ) else 0) = ((Finset.univ.filter (fun S : NES r => Even S.1.card ∧ Q S.1)).card : ℝ) :=
        h1 (fun S => Even S.card)
      rw [e1, e2]
      congr 1
      rw [card_nes_filter (fun S => Odd S.card ∧ Q S), card_nes_filter (fun S => Even S.card ∧ Q S)]
      have := toggle_count js Q hQ
      have f1 : (Finset.univ.filter (fun S : Finset (Fin r) => S.Nonempty ∧ (Odd S.card ∧ Q S))) =
          Finset.univ.filter (fun S : Finset (Fin r) => Q S ∧ Odd S.card) := by
        ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨hQne S h2, h1, h2⟩
      have f2 : (Finset.univ.filter (fun S : Finset (Fin r) => S.Nonempty ∧ (Even S.card ∧ Q S))) =
          Finset.univ.filter (fun S : Finset (Fin r) => Q S ∧ Even S.card) := by
        ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨hQne S h2, h1, h2⟩
      rw [f1, f2, this]
    rw [← hoe, ← mul_add, ← mul_add, Finset.sum_add_sum_compl, Finset.sum_add_sum_compl]
    congr 1
    -- translation
    obtain ⟨δ, hδ⟩ := pad_surj (by omega : 1 ≤ r) J hJne (fun j => w m' j - w m j)
    have hshift : ∀ u, pc m u = pc m' (u + δ) := by
      intro u
      simp only [pc]
      have : (∀ j ∈ J, pad j u = w m j) ↔ (∀ j ∈ J, pad j (u + δ) = w m' j) := by
        apply forall₂_congr
        intro j hj
        rw [pad_add, hδ j hj]
        constructor <;> intro h <;> linear_combination h
      simp only [this]
    exact Fintype.sum_equiv (Equiv.addRight δ) _ _ hshift


theorem card_omegaR_real {b r : ℕ} (hr : 2 ≤ r) (T : Finset (Fin (r - 1) → V b)) :
    ((OmegaR (r := r) T).card : ℝ) = T.card * 2 ^ (r - 1) + Tᶜ.card * (2 ^ (r - 1) - 1) := by
  have h := sum_omegaR (fun _ => (1:ℝ)) T
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [card_OddK (by omega), card_EvenK (by omega)] at h
  have h1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
  rw [h]
  push_cast [Nat.cast_sub h1]
  ring

theorem card_omegaR_nat {b r : ℕ} (hr : 2 ≤ r) (T : Finset (Fin (r - 1) → V b)) :
    (OmegaR (r := r) T).card = T.card * 2 ^ (r - 1) + Tᶜ.card * (2 ^ (r - 1) - 1) := by
  have h1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
  have := card_omegaR_real hr T
  have h2 : (((T.card * 2 ^ (r - 1) + Tᶜ.card * (2 ^ (r - 1) - 1) : ℕ)) : ℝ) = T.card * 2 ^ (r - 1) + Tᶜ.card * (2 ^ (r - 1) - 1) := by
    push_cast [Nat.cast_sub h1]; ring
  rw [← h2] at this
  exact_mod_cast this

theorem card_idx {b r : ℕ} (hb : b ≠ 0) : Fintype.card (Fin (r - 1) → V b) = (2 ^ b) ^ (r - 1) := by
  simp [card_V b hb]

theorem card_nes (r : ℕ) (hr : 1 ≤ r) : Fintype.card (NES r) = 2 ^ r - 1 := by
  have h : Fintype.card (NES r) = (Finset.univ.filter (fun S : Finset (Fin r) => S.Nonempty)).card := by
    calc Fintype.card (NES r) = (Finset.univ.filter (fun S : NES r => True)).card := by simp
      _ = (Finset.univ.filter (fun S : Finset (Fin r) => S.Nonempty ∧ True)).card :=
          card_nes_filter (fun _ => True)
      _ = _ := by simp only [and_true]
  rw [h]
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Finset (Fin r)))) (fun S : Finset (Fin r) => S.Nonempty)
  have h2 : (Finset.univ.filter (fun S : Finset (Fin r) => ¬ S.Nonempty)).card = 1 := by
    have : (Finset.univ.filter (fun S : Finset (Fin r) => ¬ S.Nonempty)) = {∅} := by
      ext S; simp [Finset.not_nonempty_iff_eq_empty]
    rw [this]; simp
  rw [h2] at this
  simp at this
  omega

theorem cards_R {b r : ℕ} (hr : 2 ≤ r) (hbr : r ≤ b) :
    Fintype.card (Share b) = 2 ^ (b + 1) ∧
      Fintype.card (KeyR b r) = (2 ^ r - 1) * 2 ^ ((r - 1) * b) := by
  have hb : b ≠ 0 := by omega
  have hV := card_V b hb
  constructor
  · simp [Share, hV, pow_succ]; ring
  · simp only [KeyR, Fintype.card_prod]
    rw [card_idx hb, card_nes r (by omega), ← pow_mul, mul_comm]
    ring_nf

theorem item2_R {b r : ℕ} (hr : 2 ≤ r) (hbr : r ≤ b) (T : Finset (Fin (r - 1) → V b)) :
    (∃ (Z : Finset (KeyR b r)) (hZ : Z.Nonempty),
      srcPR (b := b) hr T = PMF.uniformOfFinset Z hZ ∧ (2 ^ (r - 1) - 1) * (2 ^ b) ^ (r - 1) ≤ Z.card ∧
        Z.card ≤ 2 ^ (r - 1) * (2 ^ b) ^ (r - 1)) ∧
    (haveI := keyR_nonempty (b := b) hr;
      ((r : ℝ) - 1) * b + Real.logb 2 ((2 : ℝ) ^ (r - 1) - 1) ≤ minEntropy (srcPR (b := b) hr T)) := by
  have hb : b ≠ 0 := by omega
  have hTc : T.card + Tᶜ.card = (2 ^ b) ^ (r - 1) := by
    rw [Finset.card_add_card_compl, card_idx hb]
  have hcard := card_omegaR_nat hr T
  have hlo : (2 ^ (r - 1) - 1) * (2 ^ b) ^ (r - 1) ≤ (OmegaR (r := r) T).card := by
    rw [hcard, ← hTc, mul_add]
    have : (2 ^ (r - 1) - 1) * T.card ≤ T.card * 2 ^ (r - 1) := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h2 : (2 ^ (r - 1) - 1) * Tᶜ.card = Tᶜ.card * (2 ^ (r - 1) - 1) := mul_comm _ _
    omega
  have hhi : (OmegaR (r := r) T).card ≤ 2 ^ (r - 1) * (2 ^ b) ^ (r - 1) := by
    rw [hcard, ← hTc, mul_add]
    have : Tᶜ.card * (2 ^ (r - 1) - 1) ≤ 2 ^ (r - 1) * Tᶜ.card := by
      rw [mul_comm]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have h2 : 2 ^ (r - 1) * T.card = T.card * 2 ^ (r - 1) := mul_comm _ _
    omega
  refine ⟨⟨OmegaR T, OmegaR_nonempty hr T, rfl, hlo, hhi⟩, ?_⟩
  have := keyR_nonempty (b := b) hr
  have hpos : 0 < (OmegaR (r := r) T).card := Finset.card_pos.2 (OmegaR_nonempty hr T)
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun x => (srcPR (b := b) hr T x).toReal) =
      1 / ((OmegaR (r := r) T).card : ℝ) := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro x _
      unfold srcPR
      rw [PMF.uniformOfFinset_apply]
      split_ifs
      · simp [ENNReal.toReal_inv]
      · simp
    · obtain ⟨x, hx⟩ := OmegaR_nonempty hr T
      refine le_trans (le_of_eq ?_) (Finset.le_sup' (fun x => (srcPR (b := b) hr T x).toReal) (Finset.mem_univ x))
      unfold srcPR
      rw [PMF.uniformOfFinset_apply, if_pos hx]
      simp [ENNReal.toReal_inv]
  unfold minEntropy
  rw [hsup, one_div, Real.logb_inv, neg_neg]
  have h2r : (2:ℝ) ≤ 2 ^ (r - 1) := by
    calc (2:ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (r - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpos' : (0:ℝ) < (2:ℝ) ^ (r - 1) - 1 := by linarith
  have h1 : ((r : ℝ) - 1) * b + Real.logb 2 ((2:ℝ) ^ (r - 1) - 1) =
      Real.logb 2 (((2:ℝ) ^ (r - 1) - 1) * ((2:ℝ) ^ b) ^ (r - 1)) := by
    rw [Real.logb_mul hpos'.ne' (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    have : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [this]; ring
  rw [h1]
  apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
  have h3 : (((2 ^ (r - 1) - 1) * (2 ^ b) ^ (r - 1) : ℕ) : ℝ) ≤ ((OmegaR (r := r) T).card : ℝ) := by exact_mod_cast hlo
  have h4 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
  push_cast [Nat.cast_sub h4] at h3
  linarith

theorem card_half (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ((Finset.univ.filter (fun y : Fin ℓ → Bool => y ⟨0, hℓ⟩ = true)).card : ℝ) * 2 = 2 ^ ℓ := by
  obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
  have : (Finset.univ.filter (fun y : Fin (ℓ'+1) → Bool => y ⟨0, hℓ⟩ = true)).card = 2 ^ ℓ' := by
    have h : (Finset.univ.filter (fun y : Fin (ℓ'+1) → Bool => y ⟨0, hℓ⟩ = true)).card =
        (Finset.univ : Finset (Fin ℓ' → Bool)).card := by
      apply Finset.card_bij' (fun y _ => Fin.tail y) (fun z _ => Fin.cons true z)
      case hi => intro y _; simp
      case hj =>
        intro z _
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
      case left_inv =>
        intro y hy
        have h0 : y ⟨0, hℓ⟩ = true := (Finset.mem_filter.1 hy).2
        have h1 : Fin.cons (y 0) (Fin.tail y) = y := Fin.cons_self_tail y
        have h00 : y 0 = true := h0
        rw [h00] at h1
        exact h1
      case right_inv => intro z _; simp
    rw [h]; simp
  rw [this]; push_cast; ring


theorem item3_R {b r : ℕ} (hr : 2 ≤ r) (hbr : r ≤ b) (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (Ext : KeyR b r → (Fin ℓ → Bool)) :
    ∃ P ∈ srcClassR (b := b) hr,
      1 / (2 * ((2 : ℝ) ^ r - 1)) ≤ TV (P.map Ext) (PMF.uniformOfFintype (Fin ℓ → Bool)) := by
  have hb : b ≠ 0 := by omega
  have hr1 : 1 ≤ r := by omega
  have hV := card_V b hb
  have h2r : (2:ℝ) ≤ 2 ^ (r - 1) := by
    calc (2:ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (r - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2r' : (2:ℝ) ^ r = 2 * 2 ^ (r - 1) := by
    rw [← pow_succ']; congr 1; omega
  set E : Finset (Fin ℓ → Bool) := Finset.univ.filter (fun y => y ⟨0, hℓ⟩ = true) with hEdef
  have hEc := card_half ℓ hℓ
  have hU : ∑ x ∈ E, ((PMF.uniformOfFintype (Fin ℓ → Bool)) x).toReal = 1 / 2 := by
    have : ∀ x, ((PMF.uniformOfFintype (Fin ℓ → Bool)) x).toReal = 1 / (2:ℝ) ^ ℓ := by
      intro x
      rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
      simp
    simp only [this]
    rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (0:ℝ) < 2 ^ ℓ := by positivity
    field_simp
    linarith
  let cN : (Fin (r - 1) → V b) → ℕ := fun i => ((OddK r).filter (fun S => Ext (i, S) ∈ E)).card
  let sN : (Fin (r - 1) → V b) → ℕ := fun i => ((EvenK r).filter (fun S => Ext (i, S) ∈ E)).card
  have hPE : ∀ T : Finset (Fin (r - 1) → V b), ∑ x ∈ E, ((srcPR (b := b) hr T).map Ext x).toReal =
      (∑ i ∈ T, (cN i : ℝ) + ∑ i ∈ Tᶜ, (sN i : ℝ)) / ((OmegaR (r := r) T).card : ℝ) := by
    intro T
    unfold srcPR
    simp only [unif_map_toReal]
    rw [← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    have : ∀ k, ∑ x ∈ E, (if Ext k = x then (1:ℝ) else 0) = if Ext k ∈ E then 1 else 0 := by
      intro k; rw [Finset.sum_ite_eq]
    simp only [this]
    rw [sum_omegaR]
    congr 1
    · apply Finset.sum_congr rfl; intro i _
      simp [cN, Finset.sum_boole]
    · apply Finset.sum_congr rfl; intro i _
      simp [sN, Finset.sum_boole]
  have hD : ∀ T : Finset (Fin (r - 1) → V b), ((OmegaR (r := r) T).card : ℝ) =
      T.card * 2 ^ (r - 1) + Tᶜ.card * (2 ^ (r - 1) - 1) := fun T => card_omegaR_real hr T
  have hDpos : ∀ T : Finset (Fin (r - 1) → V b), (0:ℝ) < ((OmegaR (r := r) T).card : ℝ) := by
    intro T
    exact_mod_cast Finset.card_pos.2 (OmegaR_nonempty hr T)
  have hTV : ∀ T : Finset (Fin (r - 1) → V b),
      |(∑ i ∈ T, (cN i : ℝ) + ∑ i ∈ Tᶜ, (sN i : ℝ)) / ((OmegaR (r := r) T).card : ℝ) - 1 / 2| ≤
        TV ((srcPR (b := b) hr T).map Ext) (PMF.uniformOfFintype (Fin ℓ → Bool)) := by
    intro T
    have := tv_ge_event ((srcPR (b := b) hr T).map Ext) (PMF.uniformOfFintype (Fin ℓ → Bool)) E
    rwa [Finset.sum_sub_distrib, hPE, hU] at this
  let w : (Fin (r - 1) → V b) → ℝ := fun i => (cN i : ℝ) - (sN i : ℝ) - 1 / 2
  have hw : ∀ i, 1 / 2 ≤ w i ∨ w i ≤ -(1 / 2) := by
    intro i
    rcases lt_or_ge (sN i) (cN i) with h | h
    · left
      have : (sN i : ℝ) + 1 ≤ cN i := by exact_mod_cast h
      simp only [w]; linarith
    · right
      have : (cN i : ℝ) ≤ sN i := by exact_mod_cast h
      simp only [w]; linarith
  by_contra hcon
  push Not at hcon
  set Tp : Finset (Fin (r - 1) → V b) := Finset.univ.filter (fun i => 0 < w i) with hTp
  have hc1 := hcon _ ⟨Tp, rfl⟩
  have hc2 := hcon _ ⟨Tpᶜ, rfl⟩
  have h1 := lt_of_le_of_lt (hTV Tp) hc1
  have h2 := lt_of_le_of_lt (hTV Tpᶜ) hc2
  rw [compl_compl] at h2
  have hDp := hDpos Tp
  have hDm := hDpos Tpᶜ
  have hc0 : (0:ℝ) < 1 / (2 * ((2:ℝ) ^ r - 1)) := by
    apply div_pos one_pos; linarith
  have hc : 1 / (2 * ((2:ℝ) ^ r - 1)) * ((2:ℝ) ^ r - 1) = 1 / 2 := by
    have : ((2:ℝ) ^ r - 1) ≠ 0 := by linarith
    field_simp
  set c0 : ℝ := 1 / (2 * ((2:ℝ) ^ r - 1)) with hc0def
  obtain ⟨e1l, e1r⟩ := abs_lt.1 h1
  obtain ⟨e2l, e2r⟩ := abs_lt.1 h2
  have f1 := (div_lt_iff₀ hDp).1 (by linarith : (∑ i ∈ Tp, (cN i : ℝ) + ∑ i ∈ Tpᶜ, (sN i : ℝ)) / ((OmegaR (r := r) Tp).card : ℝ) < 1 / 2 + c0)
  have f2 := (lt_div_iff₀ hDm).1 (by linarith : 1 / 2 - c0 < (∑ i ∈ Tpᶜ, (cN i : ℝ) + ∑ i ∈ Tp, (sN i : ℝ)) / ((OmegaR (r := r) Tpᶜ).card : ℝ))
  have hDp' := hD Tp
  have hDm' := hD Tpᶜ
  rw [compl_compl] at hDm'
  have hcardsum : (Tp.card : ℝ) + (Tpᶜ.card : ℝ) = ((2:ℝ) ^ b) ^ (r - 1) := by
    have := Finset.card_add_card_compl Tp
    rw [card_idx hb] at this
    exact_mod_cast this
  have hwT : ∑ i ∈ Tp, w i = ∑ i ∈ Tp, (cN i : ℝ) - ∑ i ∈ Tp, (sN i : ℝ) - Tp.card / 2 := by
    simp only [w]; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; simp; ring
  have hwTc : ∑ i ∈ Tpᶜ, w i = ∑ i ∈ Tpᶜ, (cN i : ℝ) - ∑ i ∈ Tpᶜ, (sN i : ℝ) - Tpᶜ.card / 2 := by
    simp only [w]; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; simp; ring
  have hsp : (Tp.card : ℝ) / 2 ≤ ∑ i ∈ Tp, w i := by
    have : ∑ i ∈ Tp, (1/2 : ℝ) ≤ ∑ i ∈ Tp, w i := by
      apply Finset.sum_le_sum
      intro i hi
      have hpos : 0 < w i := by simpa [hTp] using hi
      rcases hw i with h | h
      · exact h
      · linarith
    simpa [div_eq_mul_inv, mul_comm] using this
  have hsm : ∑ i ∈ Tpᶜ, w i ≤ -((Tpᶜ.card : ℝ) / 2) := by
    have : ∑ i ∈ Tpᶜ, w i ≤ ∑ i ∈ Tpᶜ, (-(1/2) : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hpos : ¬ 0 < w i := by simpa [hTp] using hi
      rcases hw i with h | h
      · linarith
      · exact h
    simp at this
    linarith
  have hprod : c0 * ((OmegaR (r := r) Tp).card : ℝ) + c0 * ((OmegaR (r := r) Tpᶜ).card : ℝ) = 1 / 2 * ((2:ℝ) ^ b) ^ (r - 1) := by
    rw [hDp', hDm']
    have : (Tp.card : ℝ) * 2 ^ (r - 1) + Tpᶜ.card * (2 ^ (r - 1) - 1) + (Tpᶜ.card * 2 ^ (r - 1) + Tp.card * (2 ^ (r - 1) - 1)) = ((2:ℝ) ^ r - 1) * ((Tp.card : ℝ) + Tpᶜ.card) := by
      rw [h2r']; ring
    rw [← mul_add, this, hcardsum, ← mul_assoc, hc]
  rw [hDp'] at f1
  rw [hDm'] at f2
  nlinarith [hprod, hDp', hDm']

theorem hTaux {b : ℕ} (T G : Finset (V b)) :
    ∑ i ∈ T, (if i ∈ G then (0:ℝ) else 1) + ∑ i ∈ T, (if i ∈ G then (1:ℝ) else 0) = T.card := by
  rw [← Finset.sum_add_distrib]
  have : ∀ i ∈ T, ((if i ∈ G then (0:ℝ) else 1) + (if i ∈ G then (1:ℝ) else 0)) = 1 := by
    intro i _; split_ifs <;> simp
  rw [Finset.sum_congr rfl this]; simp


theorem hTaux2 {I : Type*} [DecidableEq I] (T G : Finset I) :
    ∑ i ∈ T, (if i ∈ G then (0:ℝ) else 1) + ∑ i ∈ T, (if i ∈ G then (1:ℝ) else 0) = T.card := by
  rw [← Finset.sum_add_distrib]
  have : ∀ i ∈ T, ((if i ∈ G then (0:ℝ) else 1) + (if i ∈ G then (1:ℝ) else 0)) = 1 := by
    intro i _; split_ifs <;> simp
  rw [Finset.sum_congr rfl this]; simp

noncomputable def gR {b r : ℕ} (G : Finset (Fin (r - 1) → V b)) : (Fin (r - 1) → V b) → (Fin 1 → Bool) :=
  fun v _ => decide (v ∈ G)

theorem item4_core_R {b r : ℕ} (hr : 2 ≤ r) (hbr : r ≤ b) (G : Finset (Fin (r - 1) → V b))
    (hG : (G.card : ℝ) * 2 = ((2:ℝ) ^ b) ^ (r - 1)) (T : Finset (Fin (r - 1) → V b)) :
    TV ((srcPR (b := b) hr T).map (gR G ∘ keyIndexR)) (PMF.uniformOfFintype (Fin 1 → Bool)) =
      |(∑ i ∈ T, (if i ∈ G then (1:ℝ) else 0)) - (∑ i ∈ T, (if i ∈ G then (0:ℝ) else 1))| /
        (2 * (((2:ℝ) ^ (r - 1) - 1) * (((2:ℝ) ^ b) ^ (r - 1)) + T.card)) := by
  have hb : b ≠ 0 := by omega
  have hV := card_V b hb
  have h2r : (2:ℝ) ≤ 2 ^ (r - 1) := by
    calc (2:ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (r - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [tv_two _ _ (fun _ => true) (fun _ => false) (by
      intro h; have := congrFun h 0; simp at this) (by
      intro x
      have : x = fun _ => x 0 := by funext i; rw [Fin.fin_one_eq_zero i]
      cases h : x 0
      · right; rw [this, h]
      · left; rw [this, h])]
  have hU : ((PMF.uniformOfFintype (Fin 1 → Bool)) (fun _ => true)).toReal = 1 / 2 := by
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv]; simp
  rw [hU]
  unfold srcPR
  rw [unif_map_toReal]
  have e : ∀ i : Fin (r - 1) → V b, (gR G i = fun _ => true) ↔ i ∈ G := by
    intro i
    constructor
    · intro h; have := congrFun h 0; simpa [gR] using this
    · intro h; funext j; simp [gR, h]
  have hnum : ∑ k ∈ OmegaR (r := r) T, (if (gR G ∘ keyIndexR) k = (fun _ => true) then (1:ℝ) else 0) =
      (2:ℝ) ^ (r - 1) * (∑ i ∈ T, (if i ∈ G then (1:ℝ) else 0)) +
        ((2:ℝ) ^ (r - 1) - 1) * (∑ i ∈ Tᶜ, (if i ∈ G then (1:ℝ) else 0)) := by
    rw [sum_omegaR]
    have h1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
    have hl : ∀ i : Fin (r - 1) → V b, ∑ S ∈ OddK r, (if (gR G ∘ keyIndexR) (i, S) = (fun _ => true) then (1:ℝ) else 0)
        = (2:ℝ) ^ (r - 1) * (if i ∈ G then 1 else 0) := by
      intro i
      simp only [Function.comp, keyIndexR, e]
      rw [Finset.sum_const, nsmul_eq_mul, card_OddK (by omega)]
      push_cast; ring
    have hrr : ∀ i : Fin (r - 1) → V b, ∑ S ∈ EvenK r, (if (gR G ∘ keyIndexR) (i, S) = (fun _ => true) then (1:ℝ) else 0)
        = ((2:ℝ) ^ (r - 1) - 1) * (if i ∈ G then 1 else 0) := by
      intro i
      simp only [Function.comp, keyIndexR, e]
      rw [Finset.sum_const, nsmul_eq_mul, card_EvenK (by omega)]
      push_cast [Nat.cast_sub h1]; ring
    simp only [hl, hrr, ← Finset.mul_sum]
  have hhalf : ((2:ℝ) ^ b) ^ (r - 1) = (Fintype.card (Fin (r - 1) → V b) : ℝ) := by
    rw [card_idx hb]; push_cast; ring
  have hGs : ∑ i ∈ T, (if i ∈ G then (1:ℝ) else 0) + ∑ i ∈ Tᶜ, (if i ∈ G then (1:ℝ) else 0) = (G.card : ℝ) := by
    rw [Finset.sum_add_sum_compl]
    simp
  rw [hnum, card_omegaR_real hr]
  have hTc : (T.card : ℝ) + Tᶜ.card = ((2:ℝ) ^ b) ^ (r - 1) := by
    have := Finset.card_add_card_compl T
    rw [card_idx hb] at this
    exact_mod_cast this
  set a := ∑ i ∈ T, (if i ∈ G then (1:ℝ) else 0) with ha
  set c := ∑ i ∈ T, (if i ∈ G then (0:ℝ) else 1) with hc
  have hTac := hTaux2 T G
  have hs : ∑ i ∈ Tᶜ, (if i ∈ G then (1:ℝ) else 0) = G.card - a := by linarith
  have hDeq : (T.card : ℝ) * 2 ^ (r - 1) + Tᶜ.card * (2 ^ (r - 1) - 1) =
      ((2:ℝ) ^ (r - 1) - 1) * ((2:ℝ) ^ b) ^ (r - 1) + T.card := by
    have : (Tᶜ.card : ℝ) = ((2:ℝ) ^ b) ^ (r - 1) - T.card := by linarith
    rw [this]; ring
  have hDpos : (0:ℝ) < ((2:ℝ) ^ (r - 1) - 1) * ((2:ℝ) ^ b) ^ (r - 1) + T.card := by
    have : (0:ℝ) < ((2:ℝ) ^ b) ^ (r - 1) := by positivity
    have : (0:ℝ) ≤ T.card := Nat.cast_nonneg _
    nlinarith
  rw [hDeq, hs]
  have : ((2:ℝ) ^ (r - 1) * a + ((2:ℝ) ^ (r - 1) - 1) * (G.card - a)) /
      (((2:ℝ) ^ (r - 1) - 1) * ((2:ℝ) ^ b) ^ (r - 1) + T.card) - 1 / 2
      = (a - c) / (2 * (((2:ℝ) ^ (r - 1) - 1) * ((2:ℝ) ^ b) ^ (r - 1) + T.card)) := by
    field_simp
    have h3 : (T.card : ℝ) = c + a := by linarith
    rw [h3, ← hG]
    ring
  rw [this, abs_div, abs_of_pos (by linarith : (0:ℝ) < 2 * (((2:ℝ) ^ (r - 1) - 1) * ((2:ℝ) ^ b) ^ (r - 1) + T.card))]


theorem item4_R {b r : ℕ} (hr : 2 ≤ r) (hbr : r ≤ b) :
    ∃ g : (Fin (r - 1) → V b) → (Fin 1 → Bool),
        (∀ P ∈ srcClassR (b := b) hr,
          TV (P.map (g ∘ keyIndexR)) (PMF.uniformOfFintype (Fin 1 → Bool)) ≤
            1 / (2 * ((2 : ℝ) ^ r - 1))) ∧
        (∃ P ∈ srcClassR (b := b) hr,
          TV (P.map (g ∘ keyIndexR)) (PMF.uniformOfFintype (Fin 1 → Bool)) =
            1 / (2 * ((2 : ℝ) ^ r - 1))) := by
  have hb : b ≠ 0 := by omega
  have hV := card_V b hb
  have h2r : (2:ℝ) ≤ 2 ^ (r - 1) := by
    calc (2:ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (r - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2r' : (2:ℝ) ^ r = 2 * 2 ^ (r - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hcI := card_idx (b := b) (r := r) hb
  have hpowe : (2 ^ b) ^ (r - 1) = 2 * 2 ^ (b * (r - 1) - 1) := by
    rw [← pow_mul, ← pow_succ']
    congr 1
    have : 1 ≤ b * (r - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  obtain ⟨G, -, hGc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (r - 1) → V b))) (n := 2 ^ (b * (r - 1) - 1))
    (by rw [Finset.card_univ, hcI, hpowe]; omega)
  have hGr : (G.card : ℝ) * 2 = ((2:ℝ) ^ b) ^ (r - 1) := by
    have : G.card * 2 = (2 ^ b) ^ (r - 1) := by rw [hGc, hpowe]; ring
    exact_mod_cast this
  have hhpos : (0:ℝ) < G.card := by
    have : (0:ℝ) < ((2:ℝ) ^ b) ^ (r - 1) := by positivity
    linarith
  refine ⟨gR G, ?_, ?_⟩
  · rintro P ⟨T, rfl⟩
    rw [item4_core_R hr hbr G hGr T]
    set a := ∑ i ∈ T, (if i ∈ G then (1:ℝ) else 0) with ha
    set c := ∑ i ∈ T, (if i ∈ G then (0:ℝ) else 1) with hc
    have ha0 : 0 ≤ a := Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)
    have hc0 : 0 ≤ c := Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)
    have hah : a ≤ G.card := by
      calc a ≤ ∑ i : (Fin (r - 1) → V b), (if i ∈ G then (1:ℝ) else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => by split_ifs <;> norm_num)
        _ = G.card := by simp
    have hch : c ≤ G.card := by
      calc c ≤ ∑ i : (Fin (r - 1) → V b), (if i ∈ G then (0:ℝ) else 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => by split_ifs <;> norm_num)
        _ = G.card := by
            have : ∑ i : (Fin (r - 1) → V b), (if i ∈ G then (0:ℝ) else 1) = ((Finset.univ.filter (fun i => i ∉ G)).card : ℝ) := by
              rw [Finset.card_filter]; push_cast; apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp_all
            rw [this, Finset.filter_not, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
            simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ, hcI]
            have : G.card ≤ (2 ^ b) ^ (r - 1) := by
              have : G.card * 2 = (2 ^ b) ^ (r - 1) := by rw [hGc, hpowe]; ring
              omega
            rw [Nat.cast_sub this]
            push_cast; linarith
    have hTcard : (T.card : ℝ) = c + a := by
      have := hTaux2 T G
      linarith
    have her : (1:ℝ) ≤ 2 ^ (r - 1) - 1 := by linarith
    have hDp : (0:ℝ) < 2 * (((2:ℝ) ^ (r - 1) - 1) * ((2:ℝ) ^ b) ^ (r - 1) + T.card) := by
      have : (0:ℝ) < ((2:ℝ) ^ b) ^ (r - 1) := by positivity
      rw [hTcard]
      nlinarith
    have hq : (0:ℝ) < 2 * ((2:ℝ) ^ r - 1) := by rw [h2r']; linarith
    rw [div_le_div_iff₀ hDp hq, one_mul, hTcard, ← hGr, h2r']
    rcases abs_cases (a - c) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;>
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2 ^ (r - 1) - 1) (by linarith : (0:ℝ) ≤ G.card - c),
        mul_nonneg (by linarith : (0:ℝ) ≤ 2 ^ (r - 1) - 1) (by linarith : (0:ℝ) ≤ G.card - a),
        mul_nonneg (by linarith : (0:ℝ) ≤ 2 ^ (r - 1) - 1) ha0, mul_nonneg (by linarith : (0:ℝ) ≤ 2 ^ (r - 1) - 1) hc0]
  · refine ⟨srcPR hr Gᶜ, ⟨Gᶜ, rfl⟩, ?_⟩
    rw [item4_core_R hr hbr G hGr Gᶜ]
    have h1 : ∑ i ∈ Gᶜ, (if i ∈ G then (1:ℝ) else 0) = 0 := Finset.sum_eq_zero (fun i hi => by simp at hi; simp [hi])
    have h2 : ∑ i ∈ Gᶜ, (if i ∈ G then (0:ℝ) else 1) = G.card := by
      have hc : (Gᶜ.card : ℝ) = G.card := by
        have := Finset.card_add_card_compl G
        rw [hcI] at this
        have h3 : (G.card : ℝ) + Gᶜ.card = ((2:ℝ) ^ b) ^ (r - 1) := by exact_mod_cast this
        linarith
      rw [Finset.sum_congr rfl (fun i hi => if_neg (by simpa using hi) : ∀ i ∈ Gᶜ, (if i ∈ G then (0:ℝ) else 1) = 1)]
      simp [hc]
    rw [h1, h2, zero_sub, abs_neg, abs_of_pos hhpos]
    have hcc : (Gᶜ.card : ℝ) = G.card := by
      have := Finset.card_add_card_compl G
      rw [hcI] at this
      have h3 : (G.card : ℝ) + Gᶜ.card = ((2:ℝ) ^ b) ^ (r - 1) := by exact_mod_cast this
      linarith
    rw [hcc, ← hGr, h2r']
    have h3 : (2 * (((2:ℝ) ^ (r - 1) - 1) * (G.card * 2) + G.card)) ≠ 0 := by
      have : (1:ℝ) ≤ 2 ^ (r - 1) - 1 := by linarith
      nlinarith
    have h4 : (2 * (2 * (2:ℝ) ^ (r - 1) - 1)) ≠ 0 := by nlinarith
    rw [div_eq_div_iff h3 h4]
    ring


end SSNonExt.Supplement

open SSNonExt SSNonExt.Supplement

theorem solution (b r : ℕ) (hr : 2 ≤ r) (hbr : r ≤ b) (γ : Fin r → V b)
    (hγ : LinearIndependent (ZMod 2) γ) :
    PerfectlyCorrect r (shrR (b := b) γ) ∧
      IsPrivate r 0 (srcClassR (b := b) hr) (shrR γ) ∧
      (Fintype.card (Share b) = 2 ^ (b + 1) ∧
        Fintype.card (KeyR b r) = (2 ^ r - 1) * 2 ^ ((r - 1) * b)) ∧
      (∀ P ∈ srcClassR (b := b) hr,
        (∃ (Z : Finset (KeyR b r)) (hZ : Z.Nonempty),
          P = PMF.uniformOfFinset Z hZ ∧ (2 ^ (r - 1) - 1) * (2 ^ b) ^ (r - 1) ≤ Z.card ∧
            Z.card ≤ 2 ^ (r - 1) * (2 ^ b) ^ (r - 1)) ∧
        (haveI := keyR_nonempty (b := b) hr;
          ((r : ℝ) - 1) * b + Real.logb 2 ((2 : ℝ) ^ (r - 1) - 1) ≤ minEntropy P)) ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ → ∀ Ext : KeyR b r → (Fin ℓ → Bool),
        ∃ P ∈ srcClassR (b := b) hr,
          1 / (2 * ((2 : ℝ) ^ r - 1)) ≤ TV (P.map Ext) (PMF.uniformOfFintype (Fin ℓ → Bool))) ∧
      (∃ g : (Fin (r - 1) → V b) → (Fin 1 → Bool),
        (∀ P ∈ srcClassR (b := b) hr,
          TV (P.map (g ∘ keyIndexR)) (PMF.uniformOfFintype (Fin 1 → Bool)) ≤
            1 / (2 * ((2 : ℝ) ^ r - 1))) ∧
        (∃ P ∈ srcClassR (b := b) hr,
          TV (P.map (g ∘ keyIndexR)) (PMF.uniformOfFintype (Fin 1 → Bool)) =
            1 / (2 * ((2 : ℝ) ^ r - 1)))) := by
  refine ⟨corr_R hr γ hγ, priv_R hr γ, cards_R hr hbr, ?_, ?_, item4_R hr hbr⟩
  · rintro P ⟨T, rfl⟩
    exact item2_R hr hbr T
  · intro ℓ hℓ Ext
    exact item3_R hr hbr ℓ hℓ Ext
