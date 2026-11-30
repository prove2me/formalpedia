-- Prove2me | solution 1 for HypergraphUnreliability.FPRAS.eq_9_3_9_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:26:55.862055+00:00
-- url     : https://prove2.me/submissions/25b896d7-cc4b-42b3-93de-6b2cf2004ae3

import Mathlib
import Definitions.hex_14.hex_bd.Def_HypergraphUnreliability_FPRAS_WeightedAlgorithm
import Theorems.hex_9c.hex_26.Thm_HypergraphUnreliability_FPRAS_lemma_9_1
import Theorems.hex_e7.hex_d2.Thm_HypergraphUnreliability_FPRAS_logLower_bounds

noncomputable section

open scoped BigOperators Classical

namespace HypergraphUnreliability.FPRAS.L934

open LabeledHypergraph

section Gen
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
end Gen

lemma eqvGen_empty {α : Type} {r : α → α → Prop} (hr : ∀ u v, ¬ r u v) {u v : α}
    (h : Relation.EqvGen r u v) : u = v := by
  induction h with
  | rel a b hab => exact absurd hab (hr a b)
  | refl => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-- In a connected hypergraph every nontrivial cut is crossed by some edge. -/
lemma exists_crossing {n : ℕ} {E : Type} (H : LabeledHypergraph n E) (hc : H.IsConnected)
    (S : Finset (Fin n)) (hS : IsNontrivialCut S) : ∃ e, H.Crosses e S := by
  by_contra hno
  push_neg at hno
  obtain ⟨⟨u, hu⟩, hne⟩ := hS
  obtain ⟨v, hv⟩ : ∃ v, v ∉ S := by
    by_contra h; push_neg at h; exact hne (Finset.eq_univ_iff_forall.mpr h)
  have key : ∀ a b, Relation.EqvGen (fun u v => ∃ e, e ∉ (∅ : Finset E) ∧ u ∈ H.inc e ∧ v ∈ H.inc e) a b →
      (a ∈ S ↔ b ∈ S) := by
    intro a b h
    induction h with
    | rel a b hab =>
      obtain ⟨e, -, ha, hb⟩ := hab
      by_contra hiff
      apply hno e
      by_cases haS : a ∈ S
      · have hbS : b ∉ S := fun hb' => hiff ⟨fun _ => hb', fun _ => haS⟩
        exact ⟨⟨a, Finset.mem_inter.mpr ⟨ha, haS⟩⟩, ⟨b, Finset.mem_sdiff.mpr ⟨hb, hbS⟩⟩⟩
      · have hbS : b ∈ S := by by_contra hb'; exact hiff ⟨fun h => absurd h haS, fun h => absurd h hb'⟩
        exact ⟨⟨b, Finset.mem_inter.mpr ⟨hb, hbS⟩⟩, ⟨a, Finset.mem_sdiff.mpr ⟨ha, haS⟩⟩⟩
    | refl => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  exact hv ((key u v (hc u v)).mp hu)

lemma m_pos (D : QuotientData) (hD : D.Regular) : 1 ≤ D.m := by
  by_contra hm
  have hn := hD.standing.two_le
  have hc := hD.standing.connected ⟨0, by omega⟩ ⟨1, by omega⟩
  have := eqvGen_empty (r := fun u v => ∃ e, e ∉ (∅ : Finset (Fin D.m)) ∧ u ∈ D.H.inc e ∧ v ∈ D.H.inc e)
    (fun u v ⟨e, _⟩ => by have := e.2; omega) hc
  simp [Fin.ext_iff] at this

/-- `-log p_e = log(B/A)`. -/
lemma neg_log_fail (D : QuotientData) (e : Fin D.m) :
    -Real.log (D.failProb e) = Real.log (((D.fail e).den : ℝ) / (D.fail e).num) := by
  unfold QuotientData.failProb Frac.val
  push_cast
  rw [← Real.log_inv, inv_div]

end HypergraphUnreliability.FPRAS.L934

open HypergraphUnreliability.FPRAS HypergraphUnreliability.FPRAS.L934 LabeledHypergraph in
theorem solution (D : QuotientData) (hD : D.Regular) (ε : ℚ) (h0 : 0 < ε) (h1 : ε < 1) :
    (∀ e, ((D.lowerRate ε e : ℚ) : ℝ) ≤ -Real.log (D.failProb e) ∧
      -Real.log (D.failProb e) - ((D.lowerRate ε e : ℚ) : ℝ) ≤ ((D.τ ε / 4 : ℚ) : ℝ)) ∧
    (1 / 2 : ℚ) ^ D.a ε ≤ D.τ ε / 4 ∧
    (∀ e, ∃ c : ℤ, D.roundedRate ε e = (c : ℚ) * (1 / 2 : ℚ) ^ D.a ε) ∧
    (∀ e, 0 < -Real.log (D.failProb e) ∧
      -Real.log (D.failProb e) ≤ D.roundedRateReal ε e ∧
      D.roundedRateReal ε e ≤ -Real.log (D.failProb e) + ((D.τ ε / 2 : ℚ) : ℝ)) ∧
    D.R ε ≤ ((∑ e, Nat.size (D.fail e).den : ℕ) : ℚ) + (D.m : ℚ) * D.τ ε ∧
    0 < D.Lam ε ∧ D.Lam ε ≤ D.R ε ∧
    Real.exp (-((ε : ℝ) / 64)) * D.target ≤ D.comparisonTarget ε ∧
    D.comparisonTarget ε ≤ Real.exp ((ε : ℝ) / 64) * D.target ∧
    D.comparisonTarget ε ≤ D.target := by
  have hm := m_pos D hD
  have hmq : (1 : ℚ) ≤ D.m := by exact_mod_cast hm
  have hτ : 0 < D.τ ε := by unfold QuotientData.τ; positivity
  set τ := D.τ ε with hτdef
  -- the rounding grid
  have hne : {a : ℕ | (1 / 2 : ℚ) ^ a ≤ τ / 4}.Nonempty := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : (0:ℚ) < τ / 4) (by norm_num : (1/2 : ℚ) < 1)
    exact ⟨k, hk.le⟩
  have ha : (1 / 2 : ℚ) ^ D.a ε ≤ τ / 4 := Nat.sInf_mem hne
  set d : ℚ := (1 / 2 : ℚ) ^ D.a ε with hd
  have hdpos : 0 < d := by positivity
  -- per-edge facts
  have hl : ∀ e, 0 ≤ ((D.lowerRate ε e : ℚ) : ℝ) ∧
      ((D.lowerRate ε e : ℚ) : ℝ) ≤ -Real.log (D.failProb e) ∧
      -Real.log (D.failProb e) < ((Nat.size (D.fail e).den + 1 : ℕ) : ℝ) ∧
      -Real.log (D.failProb e) - ((D.lowerRate ε e : ℚ) : ℝ) ≤ ((τ / 4 : ℚ) : ℝ) := by
    intro e
    rw [neg_log_fail]
    exact logLower_bounds _ _ _ (hD.num_pos e) (hD.num_lt e) (by positivity)
  have hrpos : ∀ e, 0 < -Real.log (D.failProb e) := by
    intro e
    rw [neg_log_fail]
    apply Real.log_pos
    have h1 : (0 : ℝ) < (D.fail e).num := by exact_mod_cast hD.num_pos e
    rw [one_lt_div h1]; exact_mod_cast hD.num_lt e
  -- r' bounds in ℚ
  have hr'lo : ∀ e, D.lowerRate ε e + τ / 4 ≤ D.roundedRate ε e := by
    intro e
    show _ ≤ d * (⌈(D.lowerRate ε e + τ / 4) / d⌉ : ℤ)
    have := Int.le_ceil ((D.lowerRate ε e + τ / 4) / d)
    rw [div_le_iff₀ hdpos] at this
    linarith
  have hr'hi : ∀ e, D.roundedRate ε e ≤ D.lowerRate ε e + τ / 2 := by
    intro e
    show d * (⌈(D.lowerRate ε e + τ / 4) / d⌉ : ℤ) ≤ _
    have := Int.ceil_lt_add_one ((D.lowerRate ε e + τ / 4) / d)
    have h2 : d * (⌈(D.lowerRate ε e + τ / 4) / d⌉ : ℤ) ≤ d * ((D.lowerRate ε e + τ / 4) / d + 1) :=
      mul_le_mul_of_nonneg_left this.le hdpos.le
    rw [mul_add, mul_div_cancel₀ _ hdpos.ne', mul_one] at h2
    linarith
  have hlr : ∀ e, -Real.log (D.failProb e) ≤ D.roundedRateReal ε e ∧
      D.roundedRateReal ε e ≤ -Real.log (D.failProb e) + ((τ / 2 : ℚ) : ℝ) := by
    intro e
    obtain ⟨_, hl2, _, hl4⟩ := hl e
    have a1 : ((D.lowerRate ε e + τ / 4 : ℚ) : ℝ) ≤ D.roundedRateReal ε e := by
      unfold QuotientData.roundedRateReal; exact_mod_cast hr'lo e
    have a2 : D.roundedRateReal ε e ≤ ((D.lowerRate ε e + τ / 2 : ℚ) : ℝ) := by
      unfold QuotientData.roundedRateReal; exact_mod_cast hr'hi e
    push_cast at a1 a2 hl4 ⊢
    constructor <;> linarith
  have hrr'pos : ∀ e, 0 < D.roundedRate ε e := by
    intro e
    have := (hlr e).1
    have h2 : (0 : ℝ) < D.roundedRateReal ε e := lt_of_lt_of_le (hrpos e) this
    unfold QuotientData.roundedRateReal at h2; exact_mod_cast h2
  -- R bound
  have hRle : D.R ε ≤ ((∑ e, Nat.size (D.fail e).den : ℕ) : ℚ) + (D.m : ℚ) * τ := by
    unfold QuotientData.R
    have : ∀ e, D.roundedRate ε e ≤ (Nat.size (D.fail e).den : ℚ) + τ := by
      intro e
      obtain ⟨_, hl2, _, _⟩ := hl e
      have hB : -Real.log (D.failProb e) ≤ (Nat.size (D.fail e).den : ℝ) := by
        rw [neg_log_fail]
        have hA : (1 : ℝ) ≤ (D.fail e).num := by exact_mod_cast hD.num_pos e
        have hBpos : (0 : ℝ) < (D.fail e).den := by
          have := hD.num_lt e; have := hD.num_pos e; exact_mod_cast (by omega : 0 < (D.fail e).den)
        calc Real.log (((D.fail e).den : ℝ) / (D.fail e).num) ≤ Real.log ((D.fail e).den : ℝ) := by
              apply Real.log_le_log (by positivity)
              exact div_le_self hBpos.le hA
          _ ≤ Real.log ((2 : ℝ) ^ Nat.size (D.fail e).den) := by
              apply Real.log_le_log hBpos
              exact_mod_cast (Nat.lt_size_self _).le
          _ = Nat.size (D.fail e).den * Real.log 2 := by rw [Real.log_pow]
          _ ≤ Nat.size (D.fail e).den * 1 := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have := Real.log_two_lt_d9; linarith
          _ = _ := mul_one _
      have h3 : ((D.lowerRate ε e : ℚ) : ℝ) ≤ (Nat.size (D.fail e).den : ℝ) := hl2.trans hB
      have h4 : D.lowerRate ε e ≤ (Nat.size (D.fail e).den : ℚ) := by exact_mod_cast h3
      linarith [hr'hi e]
    calc ∑ e, D.roundedRate ε e ≤ ∑ e, ((Nat.size (D.fail e).den : ℚ) + τ) :=
          Finset.sum_le_sum (fun e _ => this e)
      _ = _ := by
          rw [Finset.sum_add_distrib]; push_cast; simp [Finset.card_univ]
  -- Λ
  have hnontriv : (nontrivialCuts D.n).Nonempty := by
    have hn := hD.standing.two_le
    refine ⟨{⟨0, by omega⟩}, ?_⟩
    simp only [nontrivialCuts, Finset.mem_filter, Finset.mem_univ, true_and, IsNontrivialCut]
    refine ⟨Finset.singleton_nonempty _, fun h => ?_⟩
    have : (⟨1, by omega⟩ : Fin D.n) ∈ ({⟨0, by omega⟩} : Finset (Fin D.n)) := h ▸ Finset.mem_univ _
    simp [Fin.ext_iff] at this
  have hLampos : 0 < D.Lam ε := by
    unfold QuotientData.Lam minCut
    rw [dif_pos hnontriv]
    rw [Finset.lt_inf'_iff]
    intro S hS
    simp only [nontrivialCuts, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨e, he⟩ := exists_crossing D.H hD.standing.connected S hS
    unfold cutWeight
    apply Finset.sum_pos (fun i _ => hrr'pos i)
    exact ⟨e, by simp [cutSet, he]⟩
  have hLamR : D.Lam ε ≤ D.R ε := by
    unfold QuotientData.Lam minCut QuotientData.R
    rw [dif_pos hnontriv]
    obtain ⟨S, hS⟩ := hnontriv
    refine (Finset.inf'_le _ hS).trans ?_
    unfold cutWeight
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => (hrr'pos i).le)
  -- stability
  have hpmem : ∀ e, D.failProb e ∈ Set.Icc (0 : ℝ) 1 := by
    intro e
    unfold QuotientData.failProb Frac.val
    have hA : (0 : ℝ) ≤ (D.fail e).num := by positivity
    have hAB : ((D.fail e).num : ℝ) ≤ (D.fail e).den := by exact_mod_cast (hD.num_lt e).le
    push_cast
    exact ⟨div_nonneg hA (by linarith), div_le_one_of_le₀ hAB (by linarith)⟩
  have hppos : ∀ e, 0 < D.failProb e := by
    intro e
    unfold QuotientData.failProb Frac.val
    have := hD.num_pos e; have := hD.num_lt e
    have : (0 : ℚ) < ((D.fail e).num : ℚ) / ((D.fail e).den : ℚ) := by
      apply div_pos <;> exact_mod_cast (by omega)
    exact_mod_cast this
  have hpexp : ∀ e, D.failProb e = Real.exp (-(-Real.log (D.failProb e))) := by
    intro e; rw [neg_neg, Real.exp_log (hppos e)]
  have hqmem : ∀ e, D.comparisonProb ε e ∈ Set.Icc (0 : ℝ) 1 := by
    intro e
    unfold QuotientData.comparisonProb
    refine ⟨(Real.exp_pos _).le, ?_⟩
    rw [Real.exp_le_one_iff]
    have := hrr'pos e
    have : (0 : ℝ) < D.roundedRateReal ε e := by unfold QuotientData.roundedRateReal; exact_mod_cast this
    linarith
  have hqp : ∀ e, D.comparisonProb ε e ≤ D.failProb e := by
    intro e
    unfold QuotientData.comparisonProb
    rw [hpexp e, Real.exp_le_exp]
    linarith [(hlr e).1]
  set t : ℝ := ((τ / 2 : ℚ) : ℝ) with ht
  have ht0 : 0 ≤ t := by rw [ht]; exact_mod_cast (by positivity : (0 : ℚ) ≤ τ / 2)
  have hlow : ∀ e : Fin D.m, Real.exp (-(fun _ => t) e) * D.failProb e ≤ D.comparisonProb ε e := by
    intro e
    unfold QuotientData.comparisonProb
    rw [hpexp e, ← Real.exp_add, Real.exp_le_exp]
    linarith [(hlr e).2]
  have hupp : ∀ e : Fin D.m, D.comparisonProb ε e ≤ Real.exp ((fun _ => t) e) * D.failProb e := by
    intro e
    refine (hqp e).trans ?_
    exact le_mul_of_one_le_left (hpmem e).1 (Real.one_le_exp ht0)
  obtain ⟨hs1, hs2⟩ := lemma_9_1 D.H.Disconnected (disconnected_increasing D.H) D.failProb
    (D.comparisonProb ε) (fun _ => t) hpmem hqmem (fun _ => ht0) hlow hupp
  have hsum_t : ∑ _e : Fin D.m, t ≤ (ε : ℝ) / 64 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [ht, hτdef]
    unfold QuotientData.τ
    have hmr : (0 : ℝ) < D.m := by exact_mod_cast hm
    push_cast
    rw [show (D.m : ℝ) * (ε / (64 * D.m) / 2) = ε / 128 by field_simp; ring]
    have : (0 : ℝ) < ε := by exact_mod_cast h0
    linarith
  have hu0 : 0 ≤ D.target := prodProb_nonneg _ hpmem _
  have hmono : D.comparisonTarget ε ≤ D.target :=
    prodProb_mono _ (disconnected_increasing D.H) _ _ hpmem hqmem hqp
  refine ⟨fun e => ⟨(hl e).2.1, (hl e).2.2.2⟩, ha, fun e => ⟨⌈(D.lowerRate ε e + τ / 4) / d⌉, ?_⟩,
    fun e => ⟨hrpos e, (hlr e).1, (hlr e).2⟩, hRle, hLampos, hLamR, ?_, ?_, hmono⟩
  · show d * _ = _; ring
  · refine le_trans ?_ hs1
    apply mul_le_mul_of_nonneg_right _ hu0
    rw [Real.exp_le_exp]; linarith
  · refine hmono.trans ?_
    have hε0 : (0:ℝ) ≤ ε := by exact_mod_cast h0.le
    exact le_mul_of_one_le_left hu0 (Real.one_le_exp (by positivity))
