-- Prove2me | solution 1 for CoherentZThreshold.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:05:26.219787+00:00
-- url     : https://prove2.me/submissions/b381386f-6fb5-40d7-aa7c-3dac7d009313

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer
import Theorems.hex_97.hex_b6.Thm_CountingLLL_DetCount_lemma_5_5

open Matrix Filter Topology
open CoherentZThreshold

namespace L8

theorem count_coef (t : ℕ) (ht : 1 ≤ t) :
    (t : ℝ) ^ (t - 1) / (Nat.factorial t : ℝ) ≤ Real.exp 1 ^ (t - 1) := by
  rcases (show t = 1 ∨ t = 2 ∨ 3 ≤ t by omega) with h | h | h
  · subst h; simp
  · subst h
    norm_num
  · have ht0 : (0 : ℝ) < t := by positivity
    have h1 := Real.pow_div_factorial_le_exp (t : ℝ) (show (0 : ℝ) ≤ t by positivity) t
    have he : Real.exp 1 ≤ t := by
      have := Real.exp_one_lt_d9
      have : (3 : ℝ) ≤ t := by exact_mod_cast h
      linarith
    have ht1 : t = (t - 1) + 1 := by omega
    have e1 : (t : ℝ) ^ t = (t : ℝ) ^ (t - 1) * t := by
      rw [← pow_succ, Nat.sub_add_cancel ht]
    have e2 : Real.exp (t : ℝ) = Real.exp 1 ^ (t - 1) * Real.exp 1 := by
      rw [← pow_succ, ← ht1, ← Real.exp_nat_mul, mul_one]
    have hf : (0 : ℝ) < Nat.factorial t := by exact_mod_cast Nat.factorial_pos t
    rw [e1, e2] at h1
    rw [div_le_iff₀ hf]
    rw [div_le_iff₀ hf] at h1
    have hE : 0 < Real.exp 1 ^ (t - 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left he (le_of_lt (mul_pos hE hf))]

variable {n : ℕ}

theorem poly_connected {m : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (γ : Polymer H) :
    ((adjGraph H).induce (γ.1 : Set (Fin n))).Connected := by
  obtain ⟨hne, hconn, _⟩ := γ.2
  obtain ⟨v, hv⟩ := hne
  haveI : Nonempty (γ.1 : Set (Fin n)) := ⟨⟨v, by simpa using hv⟩⟩
  exact ⟨fun a b => hconn a b⟩

theorem poly_count {m : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (u : Fin n) (t : ℕ) (ht : 1 ≤ t)
    (Δ' : ℕ) (hΔ' : 1 ≤ Δ') (hdeg : ∀ j, degree H j ≤ Δ') :
    (((Finset.univ.filter (fun γ : Polymer H => u ∈ γ.1 ∧ γ.1.card = t)).card : ℕ) : ℝ) ≤
      (Real.exp 1 * Δ') ^ (t - 1) := by
  classical
  set G := adjGraph H with hGdef
  have hG : ∀ v, G.degree v ≤ Δ' := by
    intro v
    have h := hdeg v
    unfold degree at h
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    convert h using 2
    ext w
    simp [hGdef]
  obtain ⟨_, hc⟩ := CountingLLL.DetCount.lemma_5_5 G Δ' hΔ' hG u t ht
  have hset : {S : Finset (Fin n) | u ∈ S ∧ S.card = t ∧ (G.induce (S : Set (Fin n))).Connected} =
      ↑(Finset.univ.filter (fun S : Finset (Fin n) =>
        u ∈ S ∧ S.card = t ∧ (G.induce (S : Set (Fin n))).Connected)) := by
    ext S; simp
  rw [hset, Set.ncard_coe_finset] at hc
  have hinj : (Finset.univ.filter (fun γ : Polymer H => u ∈ γ.1 ∧ γ.1.card = t)).card ≤
      (Finset.univ.filter (fun S : Finset (Fin n) =>
        u ∈ S ∧ S.card = t ∧ (G.induce (S : Set (Fin n))).Connected)).card := by
    apply Finset.card_le_card_of_injOn (fun γ => γ.1)
    · intro γ hγ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hγ ⊢
      exact ⟨hγ.1, hγ.2, poly_connected H γ⟩
    · intro a _ b _ hab
      exact Subtype.ext hab
  calc (((Finset.univ.filter (fun γ : Polymer H => u ∈ γ.1 ∧ γ.1.card = t)).card : ℕ) : ℝ)
      ≤ (((Finset.univ.filter (fun S : Finset (Fin n) =>
          u ∈ S ∧ S.card = t ∧ (G.induce (S : Set (Fin n))).Connected)).card : ℕ) : ℝ) := by
        exact_mod_cast hinj
    _ ≤ ((t : ℝ) ^ (t - 1) / (Nat.factorial t : ℝ)) * (Δ' : ℝ) ^ (t - 1) := hc
    _ ≤ Real.exp 1 ^ (t - 1) * (Δ' : ℝ) ^ (t - 1) :=
        mul_le_mul_of_nonneg_right (count_coef t ht) (by positivity)
    _ = (Real.exp 1 * Δ') ^ (t - 1) := by rw [mul_pow]

theorem vtx_sum {m : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (u : Fin n) (x E : ℝ) (hx0 : 0 ≤ x)
    (hE0 : 0 ≤ E) (hEx : E * x < 1)
    (hcount : ∀ t, 1 ≤ t →
      (((Finset.univ.filter (fun γ : Polymer H => u ∈ γ.1 ∧ γ.1.card = t)).card : ℕ) : ℝ) ≤ E ^ (t - 1)) :
    ∑ γ ∈ Finset.univ.filter (fun γ : Polymer H => u ∈ γ.1), x ^ γ.1.card ≤ x / (1 - E * x) := by
  classical
  have hmaps : ∀ γ ∈ Finset.univ.filter (fun γ : Polymer H => u ∈ γ.1), γ.1.card ∈ Finset.range (n + 1) := by
    intro γ _
    rw [Finset.mem_range]
    have := Finset.card_le_univ γ.1
    simp only [Fintype.card_fin] at this
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hinner : ∀ j ∈ Finset.range (n + 1),
      ∑ γ ∈ (Finset.univ.filter (fun γ : Polymer H => u ∈ γ.1)).filter (fun γ => γ.1.card = j), x ^ γ.1.card =
        (((Finset.univ.filter (fun γ : Polymer H => u ∈ γ.1 ∧ γ.1.card = j)).card : ℕ) : ℝ) * x ^ j := by
    intro j _
    rw [Finset.filter_filter]
    rw [Finset.sum_congr rfl (fun γ hγ => by
      rw [(Finset.mem_filter.mp hγ).2.2])]
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hinner]
  have hzero : (((Finset.univ.filter (fun γ : Polymer H => u ∈ γ.1 ∧ γ.1.card = 0)).card : ℕ) : ℝ) = 0 := by
    norm_cast
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro γ _ h
    have := γ.2.1
    rw [Finset.card_eq_zero.mp h.2] at this
    exact Finset.not_nonempty_empty this
  rw [Finset.sum_range_succ', hzero, zero_mul, add_zero]
  have hb : ∀ i ∈ Finset.range n,
      (((Finset.univ.filter (fun γ : Polymer H => u ∈ γ.1 ∧ γ.1.card = i + 1)).card : ℕ) : ℝ) * x ^ (i + 1) ≤
        x * (E * x) ^ i := by
    intro i _
    have h := hcount (i + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h
    calc (((Finset.univ.filter (fun γ : Polymer H => u ∈ γ.1 ∧ γ.1.card = i + 1)).card : ℕ) : ℝ) * x ^ (i + 1)
        ≤ E ^ i * x ^ (i + 1) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = x * (E * x) ^ i := by rw [mul_pow, pow_succ]; ring
  calc ∑ i ∈ Finset.range n,
        (((Finset.univ.filter (fun γ : Polymer H => u ∈ γ.1 ∧ γ.1.card = i + 1)).card : ℕ) : ℝ) * x ^ (i + 1)
      ≤ ∑ i ∈ Finset.range n, x * (E * x) ^ i := Finset.sum_le_sum hb
    _ = x * ∑ i ∈ Finset.Ico 0 n, (E * x) ^ i := by rw [Finset.mul_sum, Finset.range_eq_Ico]
    _ ≤ x * ((E * x) ^ 0 / (1 - E * x)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by positivity) hEx) hx0
    _ = x / (1 - E * x) := by rw [pow_zero]; ring

theorem cover_sum {α β : Type} [Fintype α] (s : Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (N : Finset β)
    (mem : α → β → Prop) [∀ a b, Decidable (mem a b)] (hcov : ∀ a ∈ s, ∃ b ∈ N, mem a b) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ N, ∑ a ∈ Finset.univ.filter (fun a => mem a b), f a := by
  have hnn : ∀ a b, 0 ≤ (if mem a b then f a else 0) := fun a b => by
    split_ifs
    · exact hf a
    · exact le_refl 0
  calc ∑ a ∈ s, f a ≤ ∑ a ∈ s, ∑ b ∈ N, (if mem a b then f a else 0) := by
        apply Finset.sum_le_sum
        intro a ha
        obtain ⟨b, hb, hm⟩ := hcov a ha
        calc f a = (if mem a b then f a else 0) := by rw [if_pos hm]
          _ ≤ ∑ b' ∈ N, (if mem a b' then f a else 0) :=
            Finset.single_le_sum (f := fun b' => if mem a b' then f a else 0) (fun b' _ => hnn a b') hb
    _ ≤ ∑ a, ∑ b ∈ N, (if mem a b then f a else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
          (fun a _ _ => Finset.sum_nonneg (fun b _ => hnn a b))
    _ = ∑ b ∈ N, ∑ a, (if mem a b then f a else 0) := Finset.sum_comm
    _ = ∑ b ∈ N, ∑ a ∈ Finset.univ.filter (fun a => mem a b), f a := by
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [Finset.sum_filter]

end L8

open L8 in
theorem solution {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (hθ : ∀ j, |θ j| < Real.pi / 4) (Δ : ℝ) (hΔ : 1 ≤ Δ) (hdeg : ∀ j, (degree C.HX j : ℝ) ≤ Δ) (b : ℝ) (hb : 0 < b) :
    (xb θ b < 1 / ((Real.exp 1 + 1) * Δ + 1) ↔
      deltaMax θ < Real.exp (-(b + 1)) / ((Real.exp 1 + 1) * Δ + 1)) ∧
    (xb θ b < 1 / ((Real.exp 1 + 1) * Δ + 1) →
      (∀ γ : Polymer C.HX,
        ∑ γ' ∈ Finset.univ.filter (fun γ' : Polymer C.HX => Incompatible C.HX γ' γ),
            zMaj θ b γ'.1 * Real.exp (γ'.1.card : ℝ) ≤ (γ.1.card : ℝ)) ∧
      ∑ γ : Polymer C.HX, zMaj θ b γ.1 * Real.exp (γ.1.card : ℝ) ≤
        (n : ℝ) * (xb θ b / (1 - Real.exp 1 * Δ * xb θ b))) := by
  classical
  have hD : 0 < (Real.exp 1 + 1) * Δ + 1 := by have := Real.exp_pos 1; positivity
  have hEb : 0 < Real.exp (b + 1) := Real.exp_pos _
  refine ⟨?_, ?_⟩
  · unfold xb
    rw [show Real.exp (-(b + 1)) / ((Real.exp 1 + 1) * Δ + 1) =
        (1 / ((Real.exp 1 + 1) * Δ + 1)) / Real.exp (b + 1) by
      rw [Real.exp_neg]; field_simp, lt_div_iff₀ hEb]
  · intro hx
    set x := xb θ b with hxdef
    have hdm0 : 0 ≤ deltaMax θ := by
      unfold deltaMax
      exact Real.iSup_nonneg (fun j => abs_nonneg _)
    have hx0 : 0 ≤ x := by rw [hxdef]; unfold xb; positivity
    have hx1 : x * ((Real.exp 1 + 1) * Δ + 1) < 1 := by
      rw [← lt_div_iff₀ hD]; exact hx
    set E := Real.exp 1 * Δ with hEdef
    have he0 : 0 < Real.exp 1 := Real.exp_pos 1
    have hE0 : 0 ≤ E := by rw [hEdef]; positivity
    have hEx : E * x < 1 := by
      have : E * x ≤ x * ((Real.exp 1 + 1) * Δ + 1) := by
        rw [hEdef]; nlinarith
      linarith
    -- integer degree bound
    set Δ' := ⌊Δ⌋₊ with hΔ'def
    have hΔ'1 : 1 ≤ Δ' := Nat.le_floor (by simpa using hΔ)
    have hdeg' : ∀ j, degree C.HX j ≤ Δ' := fun j => Nat.le_floor (hdeg j)
    have hΔ'Δ : (Δ' : ℝ) ≤ Δ := Nat.floor_le (by linarith)
    have hcount : ∀ u t, 1 ≤ t →
        (((Finset.univ.filter (fun γ : Polymer C.HX => u ∈ γ.1 ∧ γ.1.card = t)).card : ℕ) : ℝ) ≤ E ^ (t - 1) := by
      intro u t ht
      refine (poly_count C.HX u t ht Δ' hΔ'1 hdeg').trans ?_
      apply pow_le_pow_left₀ (by positivity)
      rw [hEdef]
      exact mul_le_mul_of_nonneg_left hΔ'Δ he0.le
    have hv : ∀ u, ∑ γ ∈ Finset.univ.filter (fun γ : Polymer C.HX => u ∈ γ.1), x ^ γ.1.card ≤
        x / (1 - E * x) := fun u => vtx_sum C.HX u x E hx0 hE0 hEx (hcount u)
    have hz : ∀ S : Finset (Fin n), zMaj θ b S * Real.exp (S.card : ℝ) = x ^ S.card := by
      intro S
      unfold zMaj
      rw [hxdef]; unfold xb
      rw [← Real.exp_one_pow, ← mul_pow, Real.exp_add, mul_assoc]
    simp_rw [hz]
    have hbound0 : 0 ≤ x / (1 - E * x) := div_nonneg hx0 (by linarith)
    refine ⟨fun γ => ?_, ?_⟩
    · set N : Finset (Fin n) := γ.1 ∪ γ.1.biUnion
        (fun j => Finset.univ.filter (fun j' => (adjGraph C.HX).Adj j j')) with hNdef
      have hcov : ∀ γ' ∈ Finset.univ.filter (fun γ' : Polymer C.HX => Incompatible C.HX γ' γ),
          ∃ u ∈ N, u ∈ γ'.1 := by
        intro γ' hγ'
        have hinc := (Finset.mem_filter.mp hγ').2
        unfold Incompatible at hinc
        by_cases hd : Disjoint γ'.1 γ.1
        · have hadj : AdjacentSets C.HX γ'.1 γ.1 := by
            by_contra hna; exact hinc ⟨hd, hna⟩
          obtain ⟨j, hj, j', hj', hA⟩ := hadj
          refine ⟨j, ?_, hj⟩
          rw [hNdef, Finset.mem_union]
          right
          rw [Finset.mem_biUnion]
          exact ⟨j', hj', by simpa using hA.symm⟩
        · rw [Finset.not_disjoint_iff] at hd
          obtain ⟨u, hu1, hu2⟩ := hd
          exact ⟨u, by rw [hNdef]; exact Finset.mem_union_left _ hu2, hu1⟩
      have h1 := cover_sum (Finset.univ.filter (fun γ' : Polymer C.HX => Incompatible C.HX γ' γ))
        (fun γ' => x ^ γ'.1.card) (fun γ' => pow_nonneg hx0 _) N (fun γ' u => u ∈ γ'.1) hcov
      have h2 : ∑ u ∈ N, ∑ γ' ∈ Finset.univ.filter (fun γ' : Polymer C.HX => u ∈ γ'.1), x ^ γ'.1.card ≤
          (N.card : ℝ) * (x / (1 - E * x)) := by
        calc ∑ u ∈ N, ∑ γ' ∈ Finset.univ.filter (fun γ' : Polymer C.HX => u ∈ γ'.1), x ^ γ'.1.card
            ≤ ∑ u ∈ N, x / (1 - E * x) := Finset.sum_le_sum (fun u _ => hv u)
          _ = (N.card : ℝ) * (x / (1 - E * x)) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hNcard : (N.card : ℝ) ≤ (γ.1.card : ℝ) * (1 + Δ) := by
        have c1 : N.card ≤ γ.1.card + ∑ j ∈ γ.1, degree C.HX j := by
          calc N.card ≤ γ.1.card + (γ.1.biUnion
                (fun j => Finset.univ.filter (fun j' => (adjGraph C.HX).Adj j j'))).card :=
                Finset.card_union_le _ _
            _ ≤ γ.1.card + ∑ j ∈ γ.1, degree C.HX j := by
                apply Nat.add_le_add_left
                exact Finset.card_biUnion_le
        have c2 : ((∑ j ∈ γ.1, degree C.HX j : ℕ) : ℝ) ≤ (γ.1.card : ℝ) * Δ := by
          push_cast
          calc ∑ j ∈ γ.1, (degree C.HX j : ℝ) ≤ ∑ j ∈ γ.1, Δ := Finset.sum_le_sum (fun j _ => hdeg j)
            _ = (γ.1.card : ℝ) * Δ := by rw [Finset.sum_const, nsmul_eq_mul]
        have c1' : (N.card : ℝ) ≤ (γ.1.card : ℝ) + ((∑ j ∈ γ.1, degree C.HX j : ℕ) : ℝ) := by
          exact_mod_cast c1
        linarith
      have hfin : (γ.1.card : ℝ) * (1 + Δ) * (x / (1 - E * x)) ≤ (γ.1.card : ℝ) := by
        have hden : 0 < 1 - E * x := by linarith
        have hq : (1 + Δ) * (x / (1 - E * x)) ≤ 1 := by
          rw [mul_div_assoc', div_le_one hden]
          rw [hEdef]; nlinarith
        have hc0 : (0 : ℝ) ≤ γ.1.card := Nat.cast_nonneg _
        calc (γ.1.card : ℝ) * (1 + Δ) * (x / (1 - E * x)) = (γ.1.card : ℝ) * ((1 + Δ) * (x / (1 - E * x))) := by ring
          _ ≤ (γ.1.card : ℝ) * 1 := mul_le_mul_of_nonneg_left hq hc0
          _ = (γ.1.card : ℝ) := mul_one _
      calc ∑ γ' ∈ Finset.univ.filter (fun γ' : Polymer C.HX => Incompatible C.HX γ' γ), x ^ γ'.1.card
          ≤ ∑ u ∈ N, ∑ γ' ∈ Finset.univ.filter (fun γ' : Polymer C.HX => u ∈ γ'.1), x ^ γ'.1.card := h1
        _ ≤ (N.card : ℝ) * (x / (1 - E * x)) := h2
        _ ≤ (γ.1.card : ℝ) * (1 + Δ) * (x / (1 - E * x)) := mul_le_mul_of_nonneg_right hNcard hbound0
        _ ≤ (γ.1.card : ℝ) := hfin
    · have hcov : ∀ γ ∈ (Finset.univ : Finset (Polymer C.HX)), ∃ u ∈ (Finset.univ : Finset (Fin n)), u ∈ γ.1 := by
        intro γ _
        obtain ⟨u, hu⟩ := γ.2.1
        exact ⟨u, Finset.mem_univ u, hu⟩
      have h1 := cover_sum (Finset.univ : Finset (Polymer C.HX)) (fun γ => x ^ γ.1.card)
        (fun γ => pow_nonneg hx0 _) Finset.univ (fun γ u => u ∈ γ.1) hcov
      calc ∑ γ : Polymer C.HX, x ^ γ.1.card
          ≤ ∑ u : Fin n, ∑ γ ∈ Finset.univ.filter (fun γ : Polymer C.HX => u ∈ γ.1), x ^ γ.1.card := h1
        _ ≤ ∑ u : Fin n, x / (1 - E * x) := Finset.sum_le_sum (fun u _ => hv u)
        _ = (n : ℝ) * (x / (1 - E * x)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
