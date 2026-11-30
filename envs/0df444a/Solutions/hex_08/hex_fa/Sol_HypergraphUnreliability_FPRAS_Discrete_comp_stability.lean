-- Prove2me | solution 1 for HypergraphUnreliability.FPRAS.Discrete.comp_stability
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:14:30.887154+00:00
-- url     : https://prove2.me/submissions/a8fb9fea-03b8-480f-9503-ec184d399a8a

import Mathlib
import Definitions.hex_91.hex_d9.Def_HypergraphUnreliability_FPRAS_DiscreteSampler
import Theorems.hex_9c.hex_26.Thm_HypergraphUnreliability_FPRAS_lemma_9_1

noncomputable section

open scoped BigOperators Classical

namespace HypergraphUnreliability.FPRAS.A2

open LabeledHypergraph

variable {E : Type} [Fintype E]

lemma failureMass_nonneg (p : E → ℝ) (hp : ∀ e, p e ∈ Set.Icc (0:ℝ) 1) (D : Finset E) :
    0 ≤ failureMass p D := by
  unfold failureMass
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun e _ => (hp e).1)
  · exact Finset.prod_nonneg (fun e _ => by linarith [(hp e).2])

lemma prodProb_nonneg (p : E → ℝ) (hp : ∀ e, p e ∈ Set.Icc (0:ℝ) 1) (A : Finset E → Prop) :
    0 ≤ prodProb p A := by
  unfold prodProb
  exact Finset.sum_nonneg (fun D _ => by split_ifs; exact failureMass_nonneg p hp D; exact le_rfl)

lemma sum_failureMass (p : E → ℝ) : ∑ D : Finset E, failureMass p D = 1 := by
  have h := Finset.prod_add p (fun e => 1 - p e) (Finset.univ : Finset E)
  simp only [add_sub_cancel, Finset.prod_const_one] at h
  rw [Finset.powerset_univ] at h
  refine Eq.trans ?_ h.symm
  apply Finset.sum_congr rfl
  intro D _
  unfold failureMass
  rw [Finset.compl_eq_univ_sdiff]

lemma prodProb_le_one (p : E → ℝ) (hp : ∀ e, p e ∈ Set.Icc (0:ℝ) 1) (A : Finset E → Prop) :
    prodProb p A ≤ 1 := by
  rw [← sum_failureMass p]
  unfold prodProb
  exact Finset.sum_le_sum (fun D _ => by split_ifs; exact le_rfl; exact failureMass_nonneg p hp D)

/-- Probability that every label of `C` fails. -/
lemma prodProb_superset (p : E → ℝ) (C : Finset E) :
    prodProb p (fun D => C ⊆ D) = ∏ e ∈ C, p e := by
  have h := Finset.prod_add p (fun e => if e ∈ C then 0 else 1 - p e) (Finset.univ : Finset E)
  rw [Finset.powerset_univ] at h
  have hl : ∏ i, (p i + if i ∈ C then 0 else 1 - p i) = ∏ e ∈ C, p e := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ C)]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    have h2 : ∏ i ∈ Finset.univ.filter (fun i => i ∉ C), (p i + if i ∈ C then 0 else 1 - p i) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [if_neg hi.2]; ring
    rw [h2, mul_one]
    apply Finset.prod_congr rfl
    intro i hi; rw [if_pos hi]; ring
  rw [← hl, h]
  unfold prodProb failureMass
  apply Finset.sum_congr rfl
  intro D _
  by_cases hCD : C ⊆ D
  · rw [if_pos hCD, Finset.compl_eq_univ_sdiff]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    have : i ∉ C := fun h => (Finset.mem_sdiff.mp hi).2 (hCD h)
    rw [if_neg this]
  · rw [if_neg hCD]
    obtain ⟨i, hiC, hiD⟩ := Finset.not_subset.mp hCD
    symm
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (i := i)
    · simp [hiD]
    · rw [if_pos hiC]

lemma prodProb_mono_event (p : E → ℝ) (hp : ∀ e, p e ∈ Set.Icc (0:ℝ) 1) (A B : Finset E → Prop)
    (hAB : ∀ D, A D → B D) : prodProb p A ≤ prodProb p B := by
  unfold prodProb
  apply Finset.sum_le_sum
  intro D _
  by_cases hA : A D
  · rw [if_pos hA, if_pos (hAB D hA)]
  · rw [if_neg hA]; split_ifs; exact failureMass_nonneg p hp D; exact le_rfl

/-- Changing one coordinate downwards decreases the probability of an increasing event. -/
lemma prodProb_mono_single (A : Finset E → Prop) (hA : IsIncreasing A) (p q : E → ℝ)
    (hp : ∀ e, p e ∈ Set.Icc (0:ℝ) 1) (hq : ∀ e, q e ∈ Set.Icc (0:ℝ) 1) (a : E)
    (hagree : ∀ e, e ≠ a → q e = p e) (hqa : q a ≤ p a) : prodProb q A ≤ prodProb p A := by
  have key : ∀ r : E → ℝ, prodProb r A = ∑ t ∈ (Finset.univ.erase a).powerset,
      ((if A t then (1 - r a) else 0) + (if A (insert a t) then r a else 0)) *
        ((∏ e ∈ t, r e) * ∏ e ∈ tᶜ.erase a, (1 - r e)) := by
    intro r
    unfold prodProb
    rw [show (Finset.univ : Finset (Finset E)) = (insert a (Finset.univ.erase a)).powerset by
      rw [Finset.insert_erase (Finset.mem_univ a), Finset.powerset_univ]]
    rw [Finset.sum_powerset_insert (Finset.notMem_erase a _), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_powerset] at ht
    have hat : a ∉ t := fun h => Finset.notMem_erase a _ (ht h)
    have hc1 : ∏ e ∈ tᶜ, (1 - r e) = (1 - r a) * ∏ e ∈ tᶜ.erase a, (1 - r e) := by
      rw [Finset.mul_prod_erase tᶜ (fun e => 1 - r e) (by simpa using hat)]
    have hc2 : (insert a t)ᶜ = tᶜ.erase a := by
      ext e; simp [Finset.mem_erase, and_comm]
    unfold failureMass
    rw [hc1, hc2, Finset.prod_insert hat]
    split_ifs <;> ring
  rw [key q, key p]
  apply Finset.sum_le_sum
  intro t ht
  rw [Finset.mem_powerset] at ht
  have hat : a ∉ t := fun h => Finset.notMem_erase a _ (ht h)
  have hR : (∏ e ∈ t, q e) * ∏ e ∈ tᶜ.erase a, (1 - q e) =
      (∏ e ∈ t, p e) * ∏ e ∈ tᶜ.erase a, (1 - p e) := by
    congr 1
    · exact Finset.prod_congr rfl (fun e he => hagree e (fun h => hat (h ▸ he)))
    · exact Finset.prod_congr rfl (fun e he => by rw [hagree e (Finset.ne_of_mem_erase he)])
  rw [hR]
  have hRnn : 0 ≤ (∏ e ∈ t, p e) * ∏ e ∈ tᶜ.erase a, (1 - p e) :=
    mul_nonneg (Finset.prod_nonneg (fun e _ => (hp e).1))
      (Finset.prod_nonneg (fun e _ => by linarith [(hp e).2]))
  apply mul_le_mul_of_nonneg_right _ hRnn
  by_cases h1 : A t
  · have h2 : A (insert a t) := hA t _ (Finset.subset_insert a t) h1
    rw [if_pos h1, if_pos h2, if_pos h1, if_pos h2]; linarith
  · rw [if_neg h1, if_neg h1]
    split_ifs
    · linarith
    · exact le_rfl

lemma prodProb_mono (A : Finset E → Prop) (hA : IsIncreasing A) (p q : E → ℝ)
    (hp : ∀ e, p e ∈ Set.Icc (0:ℝ) 1) (hq : ∀ e, q e ∈ Set.Icc (0:ℝ) 1)
    (hqp : ∀ e, q e ≤ p e) : prodProb q A ≤ prodProb p A := by
  let r : Finset E → E → ℝ := fun s e => if e ∈ s then q e else p e
  have hr : ∀ s e, r s e ∈ Set.Icc (0:ℝ) 1 := by
    intro s e; simp only [r]; split_ifs; exact hq e; exact hp e
  have hs : ∀ s : Finset E, prodProb (r s) A ≤ prodProb p A := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [r]
    | insert a s has ih =>
      refine le_trans ?_ ih
      apply prodProb_mono_single A hA (r s) (r (insert a s)) (hr s) (hr _) a
      · intro e he; simp [r, he]
      · simp [r, has, hqp a]
  have := hs Finset.univ
  simpa [r] using this

lemma disconnected_increasing {n : ℕ} (H : LabeledHypergraph n E) : IsIncreasing H.Disconnected := by
  intro D D' hDD' ⟨S, hS, hcr⟩
  exact ⟨S, hS, fun e he => hcr e (fun h => he (hDD' h))⟩

lemma unreliability_eq_zero_of_le_one {n : ℕ} (hn : n ≤ 1) (H : LabeledHypergraph n E) (p : E → ℝ) :
    H.unreliability p = 0 := by
  unfold unreliability prodProb
  apply Finset.sum_eq_zero
  intro D _
  rw [if_neg]
  rintro ⟨S, ⟨⟨v, hv⟩, hne⟩, -⟩
  apply hne
  ext u
  simp only [Finset.mem_univ, iff_true]
  have : u = v := by
    have := u.2; have := v.2; ext; omega
  rw [this]; exact hv


section Comp

open HypergraphUnreliability.FPRAS.Discrete

variable (x : RawInstance)

lemma beta_ge (e : Fin x.edges.length) : Nat.size (denOf x e) + 2 ≤ β x := by
  unfold β
  exact Finset.single_le_sum (f := fun e => Nat.size (denOf x e) + 2) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ e)

lemma L_ge_beta (hn : 1 ≤ x.n) : β x ≤ L x := by
  unfold L
  nlinarith

lemma keep_le (e : Fin x.edges.length) : keep x e ≤ 2 ^ Q x := Nat.findGreatest_le _

lemma keep_spec (hL : 0 < L x) (e : Fin x.edges.length) :
    keep x e ^ (2 * L x) * denOf x e ≤ numOf x e * 2 ^ (2 * L x * Q x) := by
  unfold keep
  refine Nat.findGreatest_spec (P := fun k => k ^ (2 * L x) * denOf x e ≤
    numOf x e * 2 ^ (2 * L x * Q x)) (m := 0) (Nat.zero_le _) ?_
  show 0 ^ (2 * L x) * denOf x e ≤ _
  rw [zero_pow (by omega)]; simp

lemma y_nonneg' (e : Fin x.edges.length) : 0 ≤ y x e := by unfold y; positivity

lemma y_le_one (e : Fin x.edges.length) : y x e ≤ 1 := by
  unfold y
  rw [div_le_one (by positivity)]
  exact_mod_cast keep_le x e

lemma compProb_mem (e : Fin x.edges.length) : compProb x e ∈ Set.Icc (0:ℝ) 1 := by
  unfold compProb
  have h0 : (0:ℝ) ≤ ((y x e : ℚ) : ℝ) := by exact_mod_cast y_nonneg' x e
  have h1 : ((y x e : ℚ) : ℝ) ≤ 1 := by exact_mod_cast y_le_one x e
  exact ⟨pow_nonneg h0 _, pow_le_one₀ h0 h1⟩

lemma edge_mem (e : Fin x.edges.length) : x.edges.get e ∈ x.edges := List.get_mem _ _

lemma den_pos (hx : x.Valid) (e : Fin x.edges.length) : 0 < denOf x e :=
  hx.fail_den _ (edge_mem x e)

lemma num_le_den (hx : x.Valid) (e : Fin x.edges.length) : numOf x e ≤ denOf x e :=
  hx.fail_le _ (edge_mem x e)

lemma failProb_eq (e : Fin x.edges.length) :
    x.failProb e = (numOf x e : ℝ) / (denOf x e : ℝ) := by
  unfold RawInstance.failProb Frac.val numOf denOf
  push_cast; ring

lemma failProb_mem (hx : x.Valid) (e : Fin x.edges.length) : x.failProb e ∈ Set.Icc (0:ℝ) 1 := by
  rw [failProb_eq]
  have hd : (0:ℝ) < denOf x e := by exact_mod_cast den_pos x hx e
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hd]; exact_mod_cast num_le_den x hx e

lemma compProb_eq (e : Fin x.edges.length) :
    compProb x e = ((keep x e : ℝ) / (2:ℝ) ^ Q x) ^ (2 * L x) := by
  unfold compProb y; push_cast; ring

lemma compProb_le (hx : x.Valid) (hL : 0 < L x) (e : Fin x.edges.length) :
    compProb x e ≤ x.failProb e := by
  rw [compProb_eq, failProb_eq, div_pow, div_le_div_iff₀ (by positivity)
    (by exact_mod_cast den_pos x hx e)]
  have := keep_spec x hL e
  have h2 : ((2:ℝ) ^ Q x) ^ (2 * L x) = (2:ℝ) ^ (2 * L x * Q x) := by
    rw [← pow_mul, mul_comm (Q x)]
  rw [h2]
  exact_mod_cast this

lemma eps_cε (hx : x.Valid) : 1 ≤ ((x.ε.val : ℚ) : ℝ) * (cε x : ℝ) := by
  have hnum : 0 < x.ε.num := hx.ε_pos
  have hden : 0 < x.ε.den := hx.ε_den
  have hc : x.ε.den ≤ cε x * x.ε.num := by
    unfold cε
    have := Nat.div_add_mod (x.ε.den + x.ε.num - 1) x.ε.num
    have := Nat.mod_lt (x.ε.den + x.ε.num - 1) hnum
    have : x.ε.num * ((x.ε.den + x.ε.num - 1) / x.ε.num) = ((x.ε.den + x.ε.num - 1) / x.ε.num) * x.ε.num :=
      Nat.mul_comm _ _
    omega
  unfold Frac.val
  push_cast
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hden)]
  have : (x.ε.den : ℝ) ≤ (cε x : ℝ) * x.ε.num := by exact_mod_cast hc
  linarith

lemma exp_neg_le (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Real.exp (-t) ≤ 1 - t / 2 := by
  have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hpos : 0 < 1 + t := by linarith
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos t)]
  have : 1 ≤ (1 + t) * (1 - t / 2) := by nlinarith
  calc (1:ℝ) ≤ (1 + t) * (1 - t / 2) := this
    _ ≤ (1 - t / 2) * Real.exp t := by
      rw [mul_comm]; apply mul_le_mul_of_nonneg_left h1; linarith

/-- The discretized failure probability loses at most a factor `e^{-ε/(8m)}`. -/
lemma compProb_ge (hx : x.Valid) (hn : 1 ≤ x.n) (e : Fin x.edges.length) :
    Real.exp (-(((x.ε.val : ℚ) : ℝ) / (8 * (m x : ℝ)))) * x.failProb e ≤ compProb x e := by
  set ε : ℝ := ((x.ε.val : ℚ) : ℝ) with hε
  have hm : 1 ≤ m x := by unfold m; exact Nat.one_le_iff_ne_zero.mpr (Fin.pos e).ne'
  have hmR : (1:ℝ) ≤ m x := by exact_mod_cast hm
  have hεpos : 0 < ε := by
    rw [hε]; unfold Frac.val
    have := hx.ε_pos; have := hx.ε_den
    push_cast; positivity
  have hε1 : ε ≤ 1 := by
    rw [hε]; unfold Frac.val
    have := hx.ε_lt; have hd := hx.ε_den
    push_cast
    rw [div_le_one (by exact_mod_cast hd)]; exact_mod_cast this.le
  set t := ε / (8 * (m x : ℝ)) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one (by positivity)]; nlinarith
  have hexp1 : Real.exp (-t) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have hpm := failProb_mem x hx e
  have hqm := compProb_mem x e
  have hL : 0 < L x := by unfold L; nlinarith
  -- case analysis
  by_cases hnum : numOf x e = 0
  · have : x.failProb e = 0 := by rw [failProb_eq, hnum]; simp
    rw [this, mul_zero]; exact hqm.1
  by_cases hk : keep x e = 2 ^ Q x
  · have : compProb x e = 1 := by
      rw [compProb_eq, hk]; push_cast
      rw [div_self (by positivity), one_pow]
    rw [this]
    calc Real.exp (-t) * x.failProb e ≤ 1 * 1 :=
          mul_le_mul hexp1 hpm.2 hpm.1 zero_le_one
      _ = 1 := by ring
  have hklt : keep x e < 2 ^ Q x := lt_of_le_of_ne (keep_le x e) hk
  set k := keep x e with hkdef
  set M := 2 ^ Q x with hM
  set Λ := 2 * L x with hΛ
  have hΛpos : 0 < Λ := by omega
  have hmax : ¬ ((k + 1) ^ Λ * denOf x e ≤ numOf x e * 2 ^ (Λ * Q x)) := by
    have := Nat.findGreatest_is_greatest (P := fun k => k ^ (2 * L x) * denOf x e ≤
      numOf x e * 2 ^ (2 * L x * Q x)) (k := k + 1) (n := 2 ^ Q x) (by
        show keep x e < k + 1; omega) (by omega)
    exact this
  push Not at hmax
  -- 2(k+1) > M
  have hden_lt : denOf x e < 2 ^ Λ := by
    have h1 := Nat.lt_size_self (denOf x e)
    have h2 : Nat.size (denOf x e) ≤ Λ := by
      have := beta_ge x e; have := L_ge_beta x hn; omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)
  have hMk : M < 2 * (k + 1) := by
    have hMΛ : M ^ Λ = 2 ^ (Λ * Q x) := by rw [hM, ← pow_mul, mul_comm]
    have h1 : M ^ Λ < (2 * (k + 1)) ^ Λ := by
      rw [hMΛ, mul_pow]
      have hn1 : 1 ≤ numOf x e := Nat.one_le_iff_ne_zero.mpr hnum
      calc 2 ^ (Λ * Q x) ≤ numOf x e * 2 ^ (Λ * Q x) := Nat.le_mul_of_pos_left _ hn1
        _ < (k + 1) ^ Λ * denOf x e := hmax
        _ < (k + 1) ^ Λ * 2 ^ Λ := Nat.mul_lt_mul_of_pos_left hden_lt (by positivity)
        _ = 2 ^ Λ * (k + 1) ^ Λ := Nat.mul_comm _ _
    exact (Nat.pow_lt_pow_iff_left hΛpos.ne').mp h1
  -- real versions
  have hMpos : (0:ℝ) < M := by rw [hM]; positivity
  have hkR : (0:ℝ) < (k:ℝ) + 1 := by positivity
  have hdenR : (0:ℝ) < denOf x e := by exact_mod_cast den_pos x hx e
  have hp_lt : x.failProb e < (((k:ℝ) + 1) / M) ^ Λ := by
    rw [failProb_eq, div_pow, div_lt_div_iff₀ hdenR (by positivity)]
    have h2 : ((M:ℕ):ℝ) ^ Λ = (2:ℝ) ^ (Λ * Q x) := by
      rw [hM]; push_cast; rw [← pow_mul, mul_comm (Q x)]
    have : ((numOf x e * 2 ^ (Λ * Q x) : ℕ) : ℝ) < (((k + 1) ^ Λ * denOf x e : ℕ) : ℝ) := by
      exact_mod_cast hmax
    push_cast at this h2 ⊢
    rw [h2]; linarith
  have hsplit : compProb x e = (((k:ℝ) + 1) / M) ^ Λ * ((k:ℝ) / ((k:ℝ) + 1)) ^ Λ := by
    rw [compProb_eq, ← mul_pow]
    congr 1
    push_cast
    field_simp
    rw [← hkdef, hM]; push_cast; ring
  have hbern : 1 - (Λ:ℝ) / ((k:ℝ) + 1) ≤ ((k:ℝ) / ((k:ℝ) + 1)) ^ Λ := by
    have := one_add_mul_le_pow (a := -(1 / ((k:ℝ) + 1))) (by
      have : 1 / ((k:ℝ) + 1) ≤ 1 := by rw [div_le_one hkR]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
      linarith) Λ
    have e1 : (1:ℝ) + -(1 / ((k:ℝ) + 1)) = (k:ℝ) / ((k:ℝ) + 1) := by field_simp; ring
    rw [e1] at this
    have e2 : (1:ℝ) + (Λ:ℝ) * -(1 / ((k:ℝ) + 1)) = 1 - (Λ:ℝ) / ((k:ℝ) + 1) := by ring
    rw [e2] at this; exact this
  have hstep2 : 1 - 2 * (Λ:ℝ) / M ≤ 1 - (Λ:ℝ) / ((k:ℝ) + 1) := by
    have hMk' : (M:ℝ) < 2 * ((k:ℝ) + 1) := by exact_mod_cast hMk
    have : (Λ:ℝ) / ((k:ℝ) + 1) ≤ 2 * (Λ:ℝ) / M := by
      rw [div_le_div_iff₀ hkR hMpos]
      have : (0:ℝ) ≤ Λ := by positivity
      nlinarith
    linarith
  have hstep3 : Real.exp (-t) ≤ 1 - 2 * (Λ:ℝ) / M := by
    refine le_trans (exp_neg_le t ht0 ht1) ?_
    -- 2Λ/M ≤ t/2, i.e. 64 L m ≤ ε M
    have hQ : 64 * L x * m x * cε x < M := by rw [hM]; unfold Q; exact Nat.lt_size_self _
    have hQR : (64:ℝ) * L x * m x * cε x < M := by exact_mod_cast hQ
    have hec := eps_cε x hx
    have hLR : (0:ℝ) < L x := by exact_mod_cast hL
    have key : (64:ℝ) * L x * m x ≤ ε * M := by
      have h1 : (64:ℝ) * L x * m x * 1 ≤ (64:ℝ) * L x * m x * (ε * cε x) :=
        mul_le_mul_of_nonneg_left hec (by positivity)
      have h2 : ε * ((64:ℝ) * L x * m x * cε x) ≤ ε * M := mul_le_mul_of_nonneg_left hQR.le hεpos.le
      nlinarith
    have : 2 * (Λ:ℝ) / M ≤ t / 2 := by
      rw [ht, hΛ]; push_cast
      rw [div_le_iff₀ hMpos]
      rw [show ε / (8 * (m x : ℝ)) / 2 * M = ε * M / (16 * (m x : ℝ)) by ring]
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  rw [hsplit]
  have hfac0 : 0 ≤ ((k:ℝ) / ((k:ℝ) + 1)) ^ Λ := by positivity
  calc Real.exp (-t) * x.failProb e ≤ (1 - (Λ:ℝ) / ((k:ℝ) + 1)) * x.failProb e := by
        apply mul_le_mul_of_nonneg_right _ hpm.1; linarith
    _ ≤ ((k:ℝ) / ((k:ℝ) + 1)) ^ Λ * x.failProb e := mul_le_mul_of_nonneg_right hbern hpm.1
    _ ≤ ((k:ℝ) / ((k:ℝ) + 1)) ^ Λ * (((k:ℝ) + 1) / M) ^ Λ :=
        mul_le_mul_of_nonneg_left hp_lt.le hfac0
    _ = (((k:ℝ) + 1) / M) ^ Λ * ((k:ℝ) / ((k:ℝ) + 1)) ^ Λ := by ring

end Comp


section Stab
open HypergraphUnreliability.FPRAS.Discrete

lemma comp_stability_main (x : RawInstance) (hx : x.Valid) :
    Real.exp (-(((x.ε.val : ℚ) : ℝ) / 8)) * x.target ≤ compTarget x ∧
      compTarget x ≤ x.target := by
  by_cases hn : x.n ≤ 1
  · unfold RawInstance.target compTarget
    rw [unreliability_eq_zero_of_le_one hn, unreliability_eq_zero_of_le_one hn]; simp
  push Not at hn
  have hn1 : 1 ≤ x.n := by omega
  have hL : 0 < L x := by unfold L; nlinarith
  have hA := disconnected_increasing x.hypergraph
  set ε : ℝ := ((x.ε.val : ℚ) : ℝ) with hε
  have hεpos : 0 < ε := by
    rw [hε]; unfold Frac.val
    have := hx.ε_pos; have := hx.ε_den
    push_cast; positivity
  have ht0 : ∀ e : Fin x.edges.length, 0 ≤ ε / (8 * (m x : ℝ)) := fun _ => by positivity
  obtain ⟨hlow, -⟩ := lemma_9_1 x.hypergraph.Disconnected hA x.failProb (compProb x)
    (fun _ => ε / (8 * (m x : ℝ))) (failProb_mem x hx) (compProb_mem x) ht0
    (fun e => compProb_ge x hx hn1 e)
    (fun e => le_trans (compProb_le x hx hL e) (by
      have := (failProb_mem x hx e).1
      have : 1 ≤ Real.exp (ε / (8 * (m x : ℝ))) := Real.one_le_exp (ht0 e)
      nlinarith))
  have hu0 : 0 ≤ x.target := prodProb_nonneg _ (failProb_mem x hx) _
  constructor
  · have hsum : ∑ _e : Fin x.edges.length, ε / (8 * (m x : ℝ)) ≤ ε / 8 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      by_cases hm0 : x.edges.length = 0
      · rw [hm0]; simp; positivity
      · have hmpos : (0:ℝ) < m x := by unfold m; exact_mod_cast Nat.pos_of_ne_zero hm0
        have : (x.edges.length : ℝ) = m x := by unfold m; rfl
        rw [this]; field_simp; exact le_rfl
    refine le_trans ?_ hlow
    apply mul_le_mul_of_nonneg_right _ hu0
    exact Real.exp_le_exp.mpr (by linarith)
  · exact prodProb_mono _ hA _ _ (failProb_mem x hx) (compProb_mem x) (fun e => compProb_le x hx hL e)

end Stab

end HypergraphUnreliability.FPRAS.A2

open HypergraphUnreliability.FPRAS in
theorem solution (x : RawInstance) (hx : x.Valid) :
    Real.exp (-(((x.ε.val : ℚ) : ℝ) / 8)) * x.target ≤ Discrete.compTarget x ∧
      Discrete.compTarget x ≤ x.target :=
  HypergraphUnreliability.FPRAS.A2.comp_stability_main x hx
