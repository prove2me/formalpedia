-- Prove2me | solution 1 for TemporalAgg.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:38:40.386914+00:00
-- url     : https://prove2.me/submissions/d3378292-63cc-4745-93cd-79042e079056

import Mathlib
import Definitions.hex_dc.hex_3b.Def_TemporalAgg_IsGTARun

open TemporalAgg

/-- Potential: sum over objects of `log_{3/2}` of the size of the object's group. -/
noncomputable def temporalAgg33Psi {n : ℕ} (last : Fin n → ℕ) : ℝ :=
  ∑ u, Real.logb (3 / 2) (groupSize last (last u))

theorem temporalAgg33_gs_pos {n : ℕ} (last : Fin n → ℕ) (u : Fin n) :
    1 ≤ groupSize last (last u) :=
  Finset.card_pos.mpr ⟨u, by simp⟩

theorem temporalAgg33_gs_le {n : ℕ} (last : Fin n → ℕ) (s : ℕ) : groupSize last s ≤ n := by
  unfold groupSize
  calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

theorem temporalAgg33_logb_gs_nonneg {n : ℕ} (last : Fin n → ℕ) (u : Fin n) :
    0 ≤ Real.logb (3 / 2) (groupSize last (last u)) :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast temporalAgg33_gs_pos last u)

theorem temporalAgg33_psi_le {n : ℕ} (last : Fin n → ℕ) :
    temporalAgg33Psi last ≤ n * Real.logb (3 / 2) n := by
  unfold temporalAgg33Psi
  calc _ ≤ ∑ _u : Fin n, Real.logb (3 / 2) n := by
        apply Finset.sum_le_sum
        intro u _
        apply Real.logb_le_logb_of_le (by norm_num)
        · exact_mod_cast temporalAgg33_gs_pos last u
        · exact_mod_cast temporalAgg33_gs_le last _
    _ = _ := by simp

theorem temporalAgg33_psi_zero {n : ℕ} :
    temporalAgg33Psi (fun _ : Fin n => (0 : ℕ)) = n * Real.logb (3 / 2) n := by
  unfold temporalAgg33Psi groupSize
  simp

theorem temporalAgg33_merge {n : ℕ} (t : ℕ) (a b : (Fin n → ℕ) × ℕ) (h : MergeStep t a b) :
    temporalAgg33Psi a.1 + (b.2 : ℝ) ≤ temporalAgg33Psi b.1 + a.2 := by
  obtain ⟨t₁, t₂, ⟨hne, h1, h2, h12, h21⟩, hb1, hb2⟩ := h
  set f : ℕ → ℕ := fun s => if s = t₁ ∨ s = t₂ then t else s with hf
  have hb : b.1 = fun u => f (a.1 u) := by rw [hb1]; rfl
  -- group sizes only grow
  have hmono : ∀ u, groupSize a.1 (a.1 u) ≤ groupSize b.1 (b.1 u) := by
    intro u
    unfold groupSize
    apply Finset.card_le_card
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [hb]; simp only [hv]
  have hbig : ∀ u, (a.1 u = t₁ ∨ a.1 u = t₂) →
      groupSize a.1 t₁ + groupSize a.1 t₂ ≤ groupSize b.1 (b.1 u) := by
    intro u hu
    unfold groupSize
    rw [← Finset.card_union_of_disjoint]
    · apply Finset.card_le_card
      intro v hv
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [hb]; simp only [hf]
      rw [if_pos hu, if_pos hv]
    · rw [Finset.disjoint_filter]
      intro v _ h1 h2; exact hne (h1.symm.trans h2)
  have hterm : ∀ u, (if a.1 u = t₁ then (1 : ℝ) else 0) + (if a.1 u = t₂ then 1 else 0) ≤
      Real.logb (3 / 2) (groupSize b.1 (b.1 u)) - Real.logb (3 / 2) (groupSize a.1 (a.1 u)) := by
    intro u
    have hpos : (0 : ℝ) < groupSize a.1 (a.1 u) := by
      exact_mod_cast temporalAgg33_gs_pos a.1 u
    have hm : Real.logb (3 / 2) (groupSize a.1 (a.1 u)) ≤
        Real.logb (3 / 2) (groupSize b.1 (b.1 u)) :=
      Real.logb_le_logb_of_le (by norm_num) hpos (by exact_mod_cast hmono u)
    -- the jump case: new size ≥ (3/2) · old size
    have hjump : ∀ x y : ℕ, a.1 u = x → groupSize a.1 x ≤ 2 * y →
        groupSize a.1 x + y ≤ groupSize b.1 (b.1 u) →
        1 + Real.logb (3 / 2) (groupSize a.1 (a.1 u)) ≤
          Real.logb (3 / 2) (groupSize b.1 (b.1 u)) := by
      intro x y hx hxy hle
      rw [← hx] at hxy hle
      have h32 : (3 / 2 : ℝ) * groupSize a.1 (a.1 u) ≤ groupSize b.1 (b.1 u) := by
        have : 3 * groupSize a.1 (a.1 u) ≤ 2 * groupSize b.1 (b.1 u) := by omega
        have : (3 : ℝ) * groupSize a.1 (a.1 u) ≤ 2 * groupSize b.1 (b.1 u) := by
          exact_mod_cast this
        linarith
      calc 1 + Real.logb (3 / 2) (groupSize a.1 (a.1 u))
          = Real.logb (3 / 2) ((3 / 2 : ℝ) * groupSize a.1 (a.1 u)) := by
            rw [Real.logb_mul (by norm_num) hpos.ne', Real.logb_self_eq_one (by norm_num)]
        _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by positivity) h32
    by_cases e1 : a.1 u = t₁
    · have e2 : ¬ a.1 u = t₂ := fun h => hne (e1.symm.trans h)
      rw [if_pos e1, if_neg e2]
      have := hjump t₁ (groupSize a.1 t₂) e1 h12 (hbig u (Or.inl e1))
      linarith
    · rw [if_neg e1]
      by_cases e2 : a.1 u = t₂
      · rw [if_pos e2]
        have := hjump t₂ (groupSize a.1 t₁) e2 h21
          (by rw [add_comm]; exact hbig u (Or.inr e2))
        linarith
      · rw [if_neg e2]; linarith
  have hsum := Finset.sum_le_sum (fun u (_ : u ∈ (Finset.univ : Finset (Fin n))) => hterm u)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole] at hsum
  unfold temporalAgg33Psi
  have hc : (b.2 : ℝ) = a.2 + groupSize a.1 t₁ + groupSize a.1 t₂ := by rw [hb2]; push_cast; ring
  unfold groupSize at hc
  rw [hc]
  linarith

theorem temporalAgg33_loop {n : ℕ} (t : ℕ) (a b : (Fin n → ℕ) × ℕ)
    (h : Relation.ReflTransGen (MergeStep t) a b) :
    temporalAgg33Psi a.1 + (b.2 : ℝ) ≤ temporalAgg33Psi b.1 + a.2 := by
  induction h with
  | refl => exact le_refl _
  | tail _ hst ih =>
    have := temporalAgg33_merge t _ _ hst
    linarith

theorem temporalAgg33_move {n : ℕ} (last : Fin n → ℕ) (a : Fin n) (t : ℕ) :
    temporalAgg33Psi last ≤
      temporalAgg33Psi (Function.update last a t) + (Real.logb (3 / 2) n + 3) := by
  set last' := Function.update last a t with hl'
  set k := groupSize last (last a) with hk
  have hk1 : 1 ≤ k := temporalAgg33_gs_pos last a
  have hln : (1 / 3 : ℝ) ≤ Real.log (3 / 2) := by
    have := Real.one_sub_inv_le_log_of_pos (x := (3 / 2 : ℝ)) (by norm_num)
    norm_num at this ⊢; linarith
  have hterm : ∀ u ∈ Finset.univ.erase a,
      Real.logb (3 / 2) (groupSize last (last u)) - Real.logb (3 / 2) (groupSize last' (last' u)) ≤
        if last u = last a then 3 / ((k : ℝ) - 1) else 0 := by
    intro u hu
    have hua : u ≠ a := Finset.ne_of_mem_erase hu
    have hlu : last' u = last u := by rw [hl', Function.update_of_ne hua]
    have hsub : ((Finset.univ.filter (fun v => last v = last u)).erase a) ⊆
        Finset.univ.filter (fun v => last' v = last' u) := by
      intro v hv
      have hva : v ≠ a := Finset.ne_of_mem_erase hv
      have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hlu, hl', Function.update_of_ne hva, this]
    have hpos' : (0 : ℝ) < groupSize last' (last' u) := by
      exact_mod_cast temporalAgg33_gs_pos last' u
    by_cases e : last u = last a
    · rw [if_pos e]
      have hcard : k - 1 ≤ groupSize last' (last' u) := by
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (by simp [e])] at this
        unfold groupSize; rw [hk]; unfold groupSize; rw [← e]; exact this
      have hk2 : 2 ≤ k := by
        have : ({u, a} : Finset (Fin n)) ⊆ Finset.univ.filter (fun v => last v = last a) := by
          intro v hv; simp at hv; rcases hv with rfl | rfl <;> simp [e]
        have := Finset.card_le_card this
        rw [Finset.card_pair hua] at this
        exact this
      have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      have hk1' : ((k : ℝ) - 1) ≤ groupSize last' (last' u) := by
        have : ((k - 1 : ℕ) : ℝ) ≤ groupSize last' (last' u) := by exact_mod_cast hcard
        push_cast [hk1] at this; exact this
      have step1 : Real.logb (3 / 2) ((k : ℝ) - 1) ≤ Real.logb (3 / 2) (groupSize last' (last' u)) :=
        Real.logb_le_logb_of_le (by norm_num) (by linarith) hk1'
      have step2 : Real.logb (3 / 2) (k : ℝ) - Real.logb (3 / 2) ((k : ℝ) - 1) ≤ 3 / ((k : ℝ) - 1) := by
        rw [← Real.logb_div (by positivity) (by linarith), Real.logb, div_le_iff₀ (by linarith)]
        have hl := Real.log_le_sub_one_of_pos (x := (k : ℝ) / ((k : ℝ) - 1)) (by
          apply div_pos <;> linarith)
        have : (k : ℝ) / ((k : ℝ) - 1) - 1 = 1 / ((k : ℝ) - 1) := by
          have : (k : ℝ) - 1 ≠ 0 := by linarith
          field_simp; ring
        rw [this] at hl
        have hp : 0 < 1 / ((k : ℝ) - 1) := by apply div_pos <;> linarith
        calc Real.log ((k : ℝ) / ((k : ℝ) - 1)) ≤ 1 / ((k : ℝ) - 1) := hl
          _ ≤ 3 / ((k : ℝ) - 1) * (1 / 3) := by ring_nf; linarith
          _ ≤ 3 / ((k : ℝ) - 1) * Real.log (3 / 2) := by
            apply mul_le_mul_of_nonneg_left hln; apply div_nonneg <;> linarith
      rw [e]
      linarith
    · rw [if_neg e]
      have hcard : groupSize last (last u) ≤ groupSize last' (last' u) := by
        have : (Finset.univ.filter (fun v => last v = last u)).erase a =
            Finset.univ.filter (fun v => last v = last u) :=
          Finset.erase_eq_of_notMem (by simp; exact fun h => e h.symm)
        rw [this] at hsub
        exact Finset.card_le_card hsub
      have := Real.logb_le_logb_of_le (b := 3 / 2) (by norm_num)
        (by exact_mod_cast temporalAgg33_gs_pos last u) (by exact_mod_cast hcard :
          ((groupSize last (last u) : ℕ) : ℝ) ≤ groupSize last' (last' u))
      linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const,
    nsmul_eq_mul, Finset.filter_erase] at hsum
  have hcnt : (((Finset.univ.filter (fun u => last u = last a)).erase a).card : ℝ) *
      (3 / ((k : ℝ) - 1)) ≤ 3 := by
    rw [Finset.card_erase_of_mem (by simp)]
    have : (Finset.univ.filter (fun u => last u = last a)).card = k := rfl
    rw [this]
    rcases Nat.lt_or_ge 1 k with h | h
    · push_cast [hk1]
      have : (1 : ℝ) < k := by exact_mod_cast h
      rw [mul_div_cancel₀ _ (by linarith)]
    · have : k = 1 := by omega
      simp [this]
  have ha_old : Real.logb (3 / 2) (groupSize last (last a)) ≤ Real.logb (3 / 2) n :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast temporalAgg33_gs_pos last a)
      (by exact_mod_cast temporalAgg33_gs_le last _)
  have ha_new := temporalAgg33_logb_gs_nonneg last' a
  unfold temporalAgg33Psi
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  linarith

theorem temporalAgg33_adv {n : ℕ} (t : ℕ) (A : Finset (Fin n)) (last : Fin n → ℕ) :
    temporalAgg33Psi last ≤
      temporalAgg33Psi (adversaryStep t A last) + A.card * (Real.logb (3 / 2) n + 3) := by
  induction A using Finset.induction_on with
  | empty =>
    have : adversaryStep t (∅ : Finset (Fin n)) last = last := by
      funext u; simp [adversaryStep]
    rw [this]; simp
  | insert a A ha ih =>
    have hupd : adversaryStep t (insert a A) last = Function.update (adversaryStep t A last) a t := by
      funext u
      by_cases h : u = a
      · subst h; simp [adversaryStep]
      · rw [Function.update_of_ne h]; simp [adversaryStep, h]
    rw [hupd, Finset.card_insert_of_notMem ha]
    have := temporalAgg33_move (adversaryStep t A last) a t
    push_cast
    linarith

theorem solution {n : ℕ} (A : ℕ → Finset (Fin n)) (last : ℕ → Fin n → ℕ) (alg : ℕ → ℕ)
    (hrun : IsGTARun A last alg) (T : ℕ) :
    (∑ t ∈ Finset.Icc 1 T, (alg t : ℝ)) ≤
      (∑ t ∈ Finset.Icc 1 T, ((A t).card : ℝ)) * (Real.logb (3 / 2) n + 5) := by
  have key : ∀ T : ℕ, temporalAgg33Psi (last 0) + ∑ t ∈ Finset.Icc 1 T, (alg t : ℝ) ≤
      temporalAgg33Psi (last T) +
        (∑ t ∈ Finset.Icc 1 T, ((A t).card : ℝ)) * (Real.logb (3 / 2) n + 3) := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
      have hstep := (hrun.2 T).1
      have h1 := temporalAgg33_loop (T + 1) _ _ hstep
      have h2 := temporalAgg33_adv (T + 1) (A (T + 1)) (last T)
      simp only [Nat.cast_zero, add_zero] at h1
      rw [add_mul]
      linarith
  have hT := key T
  rw [hrun.1, temporalAgg33_psi_zero] at hT
  have hle := temporalAgg33_psi_le (last T)
  have hA : 0 ≤ ∑ t ∈ Finset.Icc 1 T, ((A t).card : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_left (by linarith : Real.logb (3 / 2) n + 3 ≤ Real.logb (3 / 2) n + 5) hA
  linarith
