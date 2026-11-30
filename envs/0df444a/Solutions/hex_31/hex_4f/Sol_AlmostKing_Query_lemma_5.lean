-- Prove2me | solution 1 for AlmostKing.Query.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:46:13.307425+00:00
-- url     : https://prove2.me/submissions/59d27d7b-4a4a-4d40-810f-4c9e24afc5d6

import Mathlib
import Definitions.hex_be.hex_c7.Def_AlmostKing_Query_Regularity
open AlmostKing.Query
namespace L5
open Finset
lemma mgf {α : Type*} [DecidableEq α] (P S : Finset α) (p a : ℝ) :
    ∑ F ∈ P.powerset, p ^ F.card * (1 - p) ^ (P \ F).card * a ^ (F.filter (· ∈ S)).card
      = (p * a + (1 - p)) ^ (P.filter (· ∈ S)).card := by
  have h := Finset.prod_add (fun i => p * (if i ∈ S then a else 1)) (fun _ => 1 - p) P
  have hL : ∏ i ∈ P, (p * (if i ∈ S then a else 1) + (1 - p))
      = (p * a + (1 - p)) ^ (P.filter (· ∈ S)).card := by
    rw [Finset.prod_congr rfl (fun i _ => (show p * (if i ∈ S then a else 1) + (1 - p)
        = if i ∈ S then p * a + (1 - p) else 1 by split_ifs <;> ring))]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [← hL, h]
  refine Finset.sum_congr rfl (fun F _ => ?_)
  rw [Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite,
    Finset.prod_const, Finset.prod_const_one, mul_one]
  ring
lemma one_add_le_exp_pow (x : ℝ) (hx : 0 ≤ 1 + x) (m : ℕ) : (1 + x) ^ m ≤ Real.exp (m * x) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hx (by linarith [Real.add_one_le_exp x]) m
lemma upper_tail (κ p : ℝ) (m : ℕ) (hκ : 0 < κ) (hκ1 : κ < 1) (hp : 0 ≤ p) :
    Real.exp (-(κ/2) * ((1 + κ) * p * m)) * (p * Real.exp (κ/2) + (1 - p)) ^ m
      ≤ Real.exp (-(κ^2/4) * (p * m)) := by
  have he : Real.exp (κ/2) - 1 - κ/2 ≤ (κ/2)^2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := κ/2) (by rw [abs_le]; constructor <;> linarith)
    exact (abs_le.mp this).2
  have h1 : (p * Real.exp (κ/2) + (1 - p)) = 1 + p * (Real.exp (κ/2) - 1) := by ring
  have hpos : 0 ≤ 1 + p * (Real.exp (κ/2) - 1) := by
    have : 0 ≤ Real.exp (κ/2) - 1 := by linarith [Real.add_one_le_exp (κ/2)]
    positivity
  rw [h1]
  have hpm : 0 ≤ p * m := by positivity
  calc _ ≤ Real.exp (-(κ/2) * ((1 + κ) * p * m)) * Real.exp (m * (p * (Real.exp (κ/2) - 1))) :=
        mul_le_mul_of_nonneg_left (one_add_le_exp_pow _ hpos m) (Real.exp_pos _).le
    _ = Real.exp ((p * m) * (Real.exp (κ/2) - 1 - (κ/2) * (1 + κ))) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left he hpm
        nlinarith
lemma lower_tail (κ p : ℝ) (m : ℕ) (hκ : 0 < κ) (hκ1 : κ < 1) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.exp ((κ/2) * ((1 - κ) * p * m)) * (p * Real.exp (-(κ/2)) + (1 - p)) ^ m
      ≤ Real.exp (-(κ^2/4) * (p * m)) := by
  have he : Real.exp (-(κ/2)) - 1 - (-(κ/2)) ≤ (-(κ/2))^2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := -(κ/2)) (by rw [abs_le]; constructor <;> linarith)
    exact (abs_le.mp this).2
  have h1 : (p * Real.exp (-(κ/2)) + (1 - p)) = 1 + p * (Real.exp (-(κ/2)) - 1) := by ring
  have hpos : 0 ≤ 1 + p * (Real.exp (-(κ/2)) - 1) := by
    have : 0 < Real.exp (-(κ/2)) := Real.exp_pos _
    nlinarith
  rw [h1]
  have hpm : 0 ≤ p * m := by positivity
  calc _ ≤ Real.exp ((κ/2) * ((1 - κ) * p * m)) * Real.exp (m * (p * (Real.exp (-(κ/2)) - 1))) :=
        mul_le_mul_of_nonneg_left (one_add_le_exp_pow _ hpos m) (Real.exp_pos _).le
    _ = Real.exp ((p * m) * (Real.exp (-(κ/2)) - 1 + (κ/2) * (1 - κ))) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left he hpm
        nlinarith
lemma edge_tail (p N : ℝ) (M : ℕ) (hp : 0 ≤ p) (hpM : p * M ≤ N / 2) (hN : 0 ≤ N) :
    Real.exp (-N) * (p * Real.exp 1 + (1 - p)) ^ M ≤ Real.exp (-N / 8) := by
  have he := Real.exp_one_lt_d9
  have he1 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have h1 : (p * Real.exp 1 + (1 - p)) = 1 + p * (Real.exp 1 - 1) := by ring
  have hpos : 0 ≤ 1 + p * (Real.exp 1 - 1) := by positivity
  rw [h1]
  calc _ ≤ Real.exp (-N) * Real.exp (M * (p * (Real.exp 1 - 1))) :=
        mul_le_mul_of_nonneg_left (one_add_le_exp_pow _ hpos M) (Real.exp_pos _).le
    _ = Real.exp (-N + (p * M) * (Real.exp 1 - 1)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_right hpM he1
        nlinarith
def sortP {n : ℕ} (e : Fin n × Fin n) : Fin n × Fin n := if e.1 < e.2 then e else (e.2, e.1)
noncomputable def GF {n : ℕ} (F : Finset (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v => (u, v) ∈ F)
def Pairs (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter (fun e => e.1 < e.2)
lemma adj_iff {n : ℕ} {F : Finset (Fin n × Fin n)} (hF : F ⊆ Pairs n) {x y : Fin n} (hxy : x ≠ y) :
    (GF F).Adj x y ↔ sortP (x, y) ∈ F := by
  simp only [GF, SimpleGraph.fromRel_adj, sortP]
  rcases lt_or_gt_of_ne hxy with h | h
  · simp only [h, if_true]
    constructor
    · rintro ⟨-, h1 | h1⟩
      · exact h1
      · exact absurd (Finset.mem_filter.mp (hF h1)).2 (not_lt.mpr h.le)
    · intro h1; exact ⟨hxy, Or.inl h1⟩
  · have hn : ¬ x < y := not_lt.mpr h.le
    simp only [hn, if_false]
    constructor
    · rintro ⟨-, h1 | h1⟩
      · exact absurd (Finset.mem_filter.mp (hF h1)).2 hn
      · exact h1
    · intro h1; exact ⟨hxy, Or.inr h1⟩
lemma sortP_injOn {n : ℕ} {X Y : Finset (Fin n)} (hXY : Disjoint X Y) :
    Set.InjOn sortP (((X ×ˢ Y : Finset (Fin n × Fin n))) : Set (Fin n × Fin n)) := by
  rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' he
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hp hp'
  simp only [sortP] at he
  split_ifs at he with h1 h2 h2
  · exact he
  · simp only [Prod.mk.injEq] at he
    exact absurd hp.1 (Finset.disjoint_right.mp hXY (show x ∈ Y by rw [he.1]; exact hp'.2))
  · simp only [Prod.mk.injEq] at he
    exact absurd hp.2 (Finset.disjoint_left.mp hXY (show y ∈ X by rw [he.1]; exact hp'.1))
  · simp only [Prod.mk.injEq] at he
    exact Prod.ext he.2 he.1
lemma sortP_mem_pairs {n : ℕ} {e : Fin n × Fin n} (h : e.1 ≠ e.2) : sortP e ∈ Pairs n := by
  simp only [Pairs, Finset.mem_filter, Finset.mem_univ, true_and, sortP]
  split_ifs with h1
  · exact h1
  · exact lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h)
lemma ne_of_disj {n : ℕ} {X Y : Finset (Fin n)} (hXY : Disjoint X Y) {e : Fin n × Fin n}
    (he : e ∈ X ×ˢ Y) : e.1 ≠ e.2 := by
  rw [Finset.mem_product] at he
  intro h
  exact Finset.disjoint_left.mp hXY he.1 (h ▸ he.2)
lemma S_sub {n : ℕ} {X Y : Finset (Fin n)} (hXY : Disjoint X Y) :
    (X ×ˢ Y).image sortP ⊆ Pairs n := by
  intro e he
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
  exact sortP_mem_pairs (ne_of_disj hXY ha)
lemma S_card {n : ℕ} {X Y : Finset (Fin n)} (hXY : Disjoint X Y) :
    ((X ×ˢ Y).image sortP).card = X.card * Y.card := by
  rw [Finset.card_image_of_injOn (sortP_injOn hXY), Finset.card_product]
lemma edgeCount_GF {n : ℕ} {F : Finset (Fin n × Fin n)} (hF : F ⊆ Pairs n) {X Y : Finset (Fin n)}
    (hXY : Disjoint X Y) :
    edgeCount (GF F).Adj X Y = (F.filter (· ∈ (X ×ˢ Y).image sortP)).card := by
  classical
  unfold edgeCount crossing
  rw [Finset.filter_mem_eq_inter, Finset.inter_comm, ← Finset.filter_mem_eq_inter,
    Finset.filter_image]
  rw [Finset.card_image_of_injOn ((sortP_injOn hXY).mono
    (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
  congr 1
  apply Finset.filter_congr
  intro e he
  exact adj_iff hF (ne_of_disj hXY he)
lemma totalEdges_GF {n : ℕ} {F : Finset (Fin n × Fin n)} (hF : F ⊆ Pairs n) :
    totalEdges (GF F) = F.card := by
  unfold totalEdges
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, GF, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h, -, h1 | h1⟩
    · exact h1
    · exact absurd (Finset.mem_filter.mp (hF h1)).2 (not_lt.mpr h.le)
  · intro h1
    have := (Finset.mem_filter.mp (hF h1)).2
    exact ⟨this, this.ne, Or.inl h1⟩
lemma two_card_pairs (n : ℕ) : 2 * (Pairs n).card ≤ n * n := by
  have hd : Disjoint (Pairs n) ((Pairs n).map (Equiv.prodComm (Fin n) (Fin n)).toEmbedding) := by
    rw [Finset.disjoint_left]
    intro e he he'
    rw [Finset.mem_map] at he'
    obtain ⟨a, ha, rfl⟩ := he'
    simp only [Pairs, Finset.mem_filter, Finset.mem_univ, true_and] at he ha
    simp only [Equiv.toEmbedding_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] at he
    exact absurd he (not_lt.mpr ha.le)
  have := Finset.card_le_univ (Pairs n ∪ (Pairs n).map (Equiv.prodComm (Fin n) (Fin n)).toEmbedding)
  rw [Finset.card_union_of_disjoint hd, Finset.card_map, Fintype.card_prod, Fintype.card_fin] at this
  omega
lemma core (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ < 1) (n : ℕ) (hn : 1 ≤ n)
    (hsmall : (1 + 2 * (4:ℝ) ^ n) * Real.exp (-(κ ^ 4 / 8) * (n:ℝ) ^ ((4:ℝ) / 3)) < 1) :
    ∃ G : SimpleGraph (Fin n), IsTemplate κ G := by
  classical
  set p : ℝ := (n:ℝ) ^ (-(2:ℝ) / 3) with hp
  set N : ℝ := (n:ℝ) ^ ((4:ℝ) / 3) with hN
  set c : ℝ := κ ^ 4 / 8 with hc
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hp0 : 0 ≤ p := Real.rpow_nonneg hn0.le _
  have hp1 : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)
  have h1p : 0 ≤ 1 - p := by linarith
  have hpn2 : p * ((n:ℝ) * n) = N := by
    rw [hp, hN, show ((n:ℝ) * n) = (n:ℝ) ^ (2:ℝ) by rw [Real.rpow_two]; ring, ← Real.rpow_add hn0]
    norm_num
  have hN0 : 0 ≤ N := by positivity
  set P := Pairs n with hPdef
  set w : Finset (Fin n × Fin n) → ℝ := fun F => p ^ F.card * (1 - p) ^ (P \ F).card with hw
  have hw0 : ∀ F, 0 ≤ w F := fun F => by positivity
  have hsum : ∑ F ∈ P.powerset, w F = 1 := by
    have := mgf P P p 1
    simp only [one_pow, mul_one] at this
    rw [this, show p + (1 - p) = 1 by ring, one_pow]
  set Q : Finset (Finset (Fin n) × Finset (Fin n)) :=
    (univ ×ˢ univ).filter (fun XY => Disjoint XY.1 XY.2 ∧ κ * n ≤ (XY.1.card : ℝ) ∧
      κ * n ≤ (XY.2.card : ℝ)) with hQ
  let S : Finset (Fin n) × Finset (Fin n) → Finset (Fin n × Fin n) :=
    fun XY => (XY.1 ×ˢ XY.2).image sortP
  let k : Finset (Fin n) × Finset (Fin n) → Finset (Fin n × Fin n) → ℕ :=
    fun XY F => (F.filter (· ∈ S XY)).card
  let m : Finset (Fin n) × Finset (Fin n) → ℝ := fun XY => (XY.1.card : ℝ) * XY.2.card
  let h0 : Finset (Fin n × Fin n) → ℝ := fun F => Real.exp ((F.card : ℝ) - N)
  let hU : Finset (Fin n) × Finset (Fin n) → Finset (Fin n × Fin n) → ℝ :=
    fun XY F => Real.exp (κ / 2 * ((k XY F : ℝ) - (1 + κ) * p * m XY))
  let hL : Finset (Fin n) × Finset (Fin n) → Finset (Fin n × Fin n) → ℝ :=
    fun XY F => Real.exp (κ / 2 * ((1 - κ) * p * m XY - (k XY F : ℝ)))
  let H : Finset (Fin n × Fin n) → ℝ := fun F => h0 F + ∑ XY ∈ Q, (hU XY F + hL XY F)
  have hA : ∀ F ∈ P.powerset, ¬ IsTemplate κ (GF F) → 1 ≤ H F := by
    intro F hF hbad
    have hFP : F ⊆ P := Finset.mem_powerset.mp hF
    have hsumnn : 0 ≤ ∑ XY ∈ Q, (hU XY F + hL XY F) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    by_cases hAe : (totalEdges (GF F) : ℝ) ≤ (n:ℝ) ^ ((4:ℝ) / 3)
    · have hex : ¬ ∀ X Y : Finset (Fin n), Disjoint X Y →
          κ * n ≤ (X.card : ℝ) → κ * n ≤ (Y.card : ℝ) →
          (1 - κ) * (n : ℝ) ^ (-(2 : ℝ) / 3) * X.card * Y.card ≤ (edgeCount (GF F).Adj X Y : ℝ) ∧
          (edgeCount (GF F).Adj X Y : ℝ) ≤ (1 + κ) * (n : ℝ) ^ (-(2 : ℝ) / 3) * X.card * Y.card :=
        fun h => hbad ⟨hAe, h⟩
      push Not at hex
      obtain ⟨X, Y, hd, hX, hY, hviol⟩ := hex
      have hmem : (X, Y) ∈ Q := by
        simp only [hQ, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact ⟨hd, hX, hY⟩
      have hle : hU (X, Y) F + hL (X, Y) F ≤ ∑ XY ∈ Q, (hU XY F + hL XY F) :=
        Finset.single_le_sum (f := fun XY => hU XY F + hL XY F)
          (fun _ _ => by positivity) hmem
      have hec : (edgeCount (GF F).Adj X Y : ℝ) = (k (X, Y) F : ℝ) := by
        rw [edgeCount_GF hFP hd]
      rw [hec] at hviol
      have h0nn : 0 ≤ h0 F := by positivity
      by_cases hLo : (1 - κ) * p * X.card * Y.card ≤ (k (X, Y) F : ℝ)
      · have hUp : (1 + κ) * p * X.card * Y.card < (k (X, Y) F : ℝ) := hviol hLo
        have : 1 ≤ hU (X, Y) F := by
          apply Real.one_le_exp
          have : 0 ≤ (k (X, Y) F : ℝ) - (1 + κ) * p * m (X, Y) := by
            simp only [m]; linarith
          positivity
        have : 0 ≤ hL (X, Y) F := by positivity
        simp only [H]; linarith
      · push Not at hLo
        have : 1 ≤ hL (X, Y) F := by
          apply Real.one_le_exp
          have : 0 ≤ (1 - κ) * p * m (X, Y) - (k (X, Y) F : ℝ) := by
            simp only [m]; nlinarith
          positivity
        have : 0 ≤ hU (X, Y) F := by positivity
        simp only [H]; linarith
    · push Not at hAe
      rw [totalEdges_GF hFP] at hAe
      have : 1 ≤ h0 F := Real.one_le_exp (by simp only [hN]; linarith)
      simp only [H]; linarith
  have hE0 : ∑ F ∈ P.powerset, w F * h0 F ≤ Real.exp (-c * N) := by
    have hrw : ∀ F ∈ P.powerset, w F * h0 F =
        Real.exp (-N) * (p ^ F.card * (1 - p) ^ (P \ F).card * (Real.exp 1) ^ (F.filter (· ∈ P)).card) := by
      intro F hF
      have hFP : F ⊆ P := Finset.mem_powerset.mp hF
      rw [Finset.filter_true_of_mem (fun x hx => hFP hx)]
      simp only [w, h0]
      rw [← Real.exp_nat_mul, mul_one]
      have : Real.exp ((F.card : ℝ) - N) = Real.exp (-N) * Real.exp (F.card) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]; ring
    rw [Finset.sum_congr rfl hrw, ← Finset.mul_sum, mgf]
    rw [Finset.filter_true_of_mem (fun x hx => hx)]
    have hpM : p * ((P.card : ℕ) : ℝ) ≤ N / 2 := by
      have h2 := two_card_pairs n
      have h2' : (2:ℝ) * P.card ≤ (n:ℝ) * n := by exact_mod_cast h2
      nlinarith
    calc _ ≤ Real.exp (-N / 8) := edge_tail p N P.card hp0 hpM hN0
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have : κ ^ 4 ≤ 1 := pow_le_one₀ hκ.le hκ1.le
        simp only [hc]; nlinarith
  have hmN : ∀ XY ∈ Q, κ ^ 2 * N ≤ p * m XY := by
    intro XY hXY
    simp only [hQ, Finset.mem_filter] at hXY
    obtain ⟨-, -, h1, h2⟩ := hXY
    have : (κ * n) * (κ * n) ≤ m XY := by
      simp only [m]; exact mul_le_mul h1 h2 (by positivity) (by positivity)
    rw [← hpn2]; nlinarith
  have hEU : ∀ XY ∈ Q, ∑ F ∈ P.powerset, w F * hU XY F ≤ Real.exp (-c * N) := by
    intro XY hXY
    have hd : Disjoint XY.1 XY.2 := (Finset.mem_filter.mp hXY).2.1
    have hSP : S XY ⊆ P := S_sub hd
    have hrw : ∀ F ∈ P.powerset, w F * hU XY F =
        Real.exp (-(κ/2) * ((1 + κ) * p * m XY)) *
          (p ^ F.card * (1 - p) ^ (P \ F).card * (Real.exp (κ/2)) ^ (F.filter (· ∈ S XY)).card) := by
      intro F _
      simp only [w, hU]
      rw [← Real.exp_nat_mul]
      have : Real.exp (κ / 2 * ((k XY F : ℝ) - (1 + κ) * p * m XY)) =
          Real.exp (-(κ/2) * ((1 + κ) * p * m XY)) * Real.exp ((k XY F : ℝ) * (κ / 2)) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]; ring
    rw [Finset.sum_congr rfl hrw, ← Finset.mul_sum, mgf]
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSP]
    have hcard : ((S XY).card : ℝ) = m XY := by
      simp only [S, m]; rw [S_card hd]; push_cast; ring
    have := upper_tail κ p (S XY).card hκ hκ1 hp0
    rw [hcard] at this
    refine this.trans (Real.exp_le_exp.mpr ?_)
    have := hmN XY hXY
    have h1 := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ κ ^ 2 / 4)
    have h2 : 0 ≤ κ ^ 4 * N := by positivity
    simp only [hc]; nlinarith
  have hEL : ∀ XY ∈ Q, ∑ F ∈ P.powerset, w F * hL XY F ≤ Real.exp (-c * N) := by
    intro XY hXY
    have hd : Disjoint XY.1 XY.2 := (Finset.mem_filter.mp hXY).2.1
    have hSP : S XY ⊆ P := S_sub hd
    have hrw : ∀ F ∈ P.powerset, w F * hL XY F =
        Real.exp ((κ/2) * ((1 - κ) * p * m XY)) *
          (p ^ F.card * (1 - p) ^ (P \ F).card * (Real.exp (-(κ/2))) ^ (F.filter (· ∈ S XY)).card) := by
      intro F _
      simp only [w, hL]
      rw [← Real.exp_nat_mul]
      have : Real.exp (κ / 2 * ((1 - κ) * p * m XY - (k XY F : ℝ))) =
          Real.exp ((κ/2) * ((1 - κ) * p * m XY)) * Real.exp ((k XY F : ℝ) * (-(κ / 2))) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]; ring
    rw [Finset.sum_congr rfl hrw, ← Finset.mul_sum, mgf]
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSP]
    have hcard : ((S XY).card : ℝ) = m XY := by
      simp only [S, m]; rw [S_card hd]; push_cast; ring
    have := lower_tail κ p (S XY).card hκ hκ1 hp0 hp1
    rw [hcard] at this
    refine this.trans (Real.exp_le_exp.mpr ?_)
    have := hmN XY hXY
    have h1 := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ κ ^ 2 / 4)
    have h2 : 0 ≤ κ ^ 4 * N := by positivity
    simp only [hc]; nlinarith
  by_contra hno
  push Not at hno
  have hQcard : (Q.card : ℝ) ≤ (4:ℝ) ^ n := by
    have : Q.card ≤ 4 ^ n := by
      calc Q.card ≤ (univ ×ˢ univ : Finset (Finset (Fin n) × Finset (Fin n))).card :=
            Finset.card_filter_le _ _
        _ = 4 ^ n := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
              ← mul_pow]
            norm_num
    exact_mod_cast this
  have h1 : (1:ℝ) ≤ ∑ F ∈ P.powerset, w F * H F := by
    rw [← hsum]
    apply Finset.sum_le_sum
    intro F hF
    have := hA F hF (hno (GF F))
    nlinarith [hw0 F]
  have h2 : ∑ F ∈ P.powerset, w F * H F =
      ∑ F ∈ P.powerset, w F * h0 F +
        ∑ XY ∈ Q, (∑ F ∈ P.powerset, w F * hU XY F + ∑ F ∈ P.powerset, w F * hL XY F) := by
    simp only [H, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (s := P.powerset) (t := Q) (f := fun F XY => w F * hU XY F),
      Finset.sum_comm (s := P.powerset) (t := Q) (f := fun F XY => w F * hL XY F)]
  have h3 : ∑ XY ∈ Q, (∑ F ∈ P.powerset, w F * hU XY F + ∑ F ∈ P.powerset, w F * hL XY F)
      ≤ Q.card * (2 * Real.exp (-c * N)) := by
    have := Finset.sum_le_card_nsmul Q
      (fun XY => ∑ F ∈ P.powerset, w F * hU XY F + ∑ F ∈ P.powerset, w F * hL XY F)
      (2 * Real.exp (-c * N))
      (fun XY hXY => by have := hEU XY hXY; have := hEL XY hXY; linarith)
    simpa [nsmul_eq_mul] using this
  have hexp : 0 ≤ Real.exp (-c * N) := (Real.exp_pos _).le
  have : (1:ℝ) ≤ (1 + 2 * (4:ℝ) ^ n) * Real.exp (-c * N) := by
    nlinarith
  linarith
end L5
theorem solution : ∀ κ : ℝ, 0 < κ → κ < 1 →
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∃ G : SimpleGraph (Fin n), AlmostKing.Query.IsTemplate κ G := by
  intro κ hκ hκ1
  set c : ℝ := κ ^ 4 / 8 with hc
  have hcpos : 0 < c := by positivity
  set A : ℝ := (Real.log 4 + 2) / c with hA
  have hA0 : 0 ≤ A := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  refine ⟨⌈A ^ 3⌉₊ + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  apply L5.core κ hκ hκ1 n hn1
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
  have hnA : A ^ 3 ≤ (n:ℝ) := by
    have := Nat.le_ceil (A ^ 3)
    have : ((⌈A ^ 3⌉₊ : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hn
    linarith
  have hcube : A ≤ (n:ℝ) ^ ((1:ℝ) / 3) := by
    have h := Real.rpow_le_rpow (by positivity) hnA (by norm_num : (0:ℝ) ≤ ((3:ℕ):ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast hA0 (by norm_num)] at h
    simpa using h
  have hsplit : (n:ℝ) ^ ((4:ℝ) / 3) = n * (n:ℝ) ^ ((1:ℝ) / 3) := by
    rw [show (4:ℝ) / 3 = 1 + 1 / 3 by norm_num, Real.rpow_add hn0, Real.rpow_one]
  have hkey : c * (n:ℝ) ^ ((4:ℝ) / 3) ≥ n * (Real.log 4 + 2) := by
    rw [hsplit]
    have : c * A = Real.log 4 + 2 := by rw [hA]; field_simp
    have h5 : (n:ℝ) * (c * A) = n * (Real.log 4 + 2) := by rw [this]
    have h6 := mul_le_mul_of_nonneg_left hcube (by positivity : (0:ℝ) ≤ c * n)
    nlinarith
  have h4 : (4:ℝ) ^ n = Real.exp (n * Real.log 4) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf
  have hle : (1 + 2 * (4:ℝ) ^ n) ≤ 3 * Real.exp (n * Real.log 4) := by
    rw [← h4]
    have : (1:ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
    linarith
  calc (1 + 2 * (4:ℝ) ^ n) * Real.exp (-(κ ^ 4 / 8) * (n:ℝ) ^ ((4:ℝ) / 3))
      ≤ 3 * Real.exp (n * Real.log 4) * Real.exp (-(κ ^ 4 / 8) * (n:ℝ) ^ ((4:ℝ) / 3)) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = 3 * Real.exp (n * Real.log 4 - c * (n:ℝ) ^ ((4:ℝ) / 3)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; rw [hc]; ring
    _ ≤ 3 * Real.exp (-2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        have : (1:ℝ) ≤ n := by exact_mod_cast hn1
        nlinarith
    _ < 1 := by
        have := Real.add_one_le_exp (1:ℝ)
        have h2 : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; norm_num
        have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (-2)]
