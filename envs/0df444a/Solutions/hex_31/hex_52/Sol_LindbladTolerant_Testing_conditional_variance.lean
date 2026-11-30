-- Prove2me | solution 1 for LindbladTolerant.Testing.conditional_variance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:34:22.936515+00:00
-- url     : https://prove2.me/submissions/18200a79-729f-4534-8fde-b96368829eca

import Definitions.hex_b1.hex_c5.Def_LindbladTolerant_Testing_estimator
import Definitions.hex_83.hex_b0.Def_LindbladTolerant_Testing_PauliLib
import Theorems.hex_12.hex_8b.Thm_LindbladTolerant_Testing_jump_state_locality_bounds
import Theorems.hex_a4.hex_dd.Thm_LindbladTolerant_Testing_candidate_approximation
import Theorems.hex_bf.hex_ac.Thm_LindbladTolerant_Testing_canonical_jump_block
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace LindbladTolerant.Testing.E42
section UStat
variable {α ι : Type*} [Fintype α]
def sel {N : ℕ} (t : Fin N) (g : α → ℝ) : Fin N → α → ℝ :=
  fun s x => if s = t then g x else 1
theorem prod_sel {N : ℕ} (t : Fin N) (g : α → ℝ) (rec : Fin N → α) :
    ∏ s, sel t g s (rec s) = g (rec t) := by
  simp [sel, Finset.prod_ite_eq']
def EW {N : ℕ} (μ : α → ℝ) (F : (Fin N → α) → ℝ) : ℝ :=
  ∑ rec : Fin N → α, (∏ t, μ (rec t)) * F rec
theorem EW_add {N : ℕ} (μ : α → ℝ) (F G : (Fin N → α) → ℝ) :
    EW μ (fun r => F r + G r) = EW μ F + EW μ G := by
  simp [EW, mul_add, Finset.sum_add_distrib]
theorem EW_mul_const {N : ℕ} (μ : α → ℝ) (c : ℝ) (F : (Fin N → α) → ℝ) :
    EW μ (fun r => c * F r) = c * EW μ F := by
  simp only [EW, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => by ring)
theorem EW_sum {N : ℕ} {β : Type*} (μ : α → ℝ) (s : Finset β) (F : β → (Fin N → α) → ℝ) :
    EW μ (fun r => ∑ i ∈ s, F i r) = ∑ i ∈ s, EW μ (F i) := by
  simp only [EW, Finset.mul_sum]
  rw [Finset.sum_comm]
theorem EW_ite {N : ℕ} (μ : α → ℝ) (p : Prop) [Decidable p] (F : (Fin N → α) → ℝ) :
    EW μ (fun r => if p then F r else 0) = if p then EW μ F else 0 := by
  split_ifs <;> simp [EW]
theorem expect_prod {N : ℕ} (μ : α → ℝ) (f : Fin N → α → ℝ) :
    ∑ rec : Fin N → α, (∏ t, μ (rec t)) * ∏ t, f t (rec t) = ∏ t, ∑ x, μ x * f t x := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun rec _ => ?_)
  rw [Finset.prod_mul_distrib]
theorem slot4 {N : ℕ} (μ : α → ℝ) (t1 t2 t3 t4 : Fin N) (g1 g2 g3 g4 : α → ℝ) :
    EW μ (fun rec => g1 (rec t1) * g2 (rec t2) * g3 (rec t3) * g4 (rec t4)) =
      ∏ s, ∑ x, μ x * (sel t1 g1 s x * sel t2 g2 s x * sel t3 g3 s x * sel t4 g4 s x) := by
  rw [EW, ← expect_prod]
  refine Finset.sum_congr rfl (fun rec _ => ?_)
  congr 1
  simp only [Finset.prod_mul_distrib, prod_sel]
theorem lonely1 {N : ℕ} (μ : α → ℝ) (t1 t2 t3 t4 : Fin N) (g1 g2 g3 g4 : α → ℝ)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h14 : t1 ≠ t4) (h : ∑ x, μ x * g1 x = 0) :
    EW μ (fun rec => g1 (rec t1) * g2 (rec t2) * g3 (rec t3) * g4 (rec t4)) = 0 := by
  rw [slot4]
  apply Finset.prod_eq_zero (Finset.mem_univ t1)
  simpa [sel, h12, h13, h14] using h
theorem one_slot {N : ℕ} (μ : α → ℝ) (hμ1 : ∑ x, μ x = 1) (t : Fin N) (g : α → ℝ) :
    EW μ (fun rec => g (rec t)) = ∑ x, μ x * g x := by
  have h := slot4 μ t t t t g (fun _ => (1:ℝ)) (fun _ => (1:ℝ)) (fun _ => (1:ℝ))
  simp only [mul_one] at h
  rw [h]
  have : ∀ s, ∑ x, μ x * (sel t g s x * sel t (fun _ => (1:ℝ)) s x * sel t (fun _ => (1:ℝ)) s x *
      sel t (fun _ => (1:ℝ)) s x) = if s = t then ∑ x, μ x * g x else 1 := by
    intro s
    by_cases hs : s = t
    · subst hs; simp [sel]
    · simp [sel, hs, hμ1]
  rw [Finset.prod_congr rfl (fun s _ => this s)]
  simp [Finset.prod_ite_eq']
theorem pair_slot {N : ℕ} (μ : α → ℝ) (hμ1 : ∑ x, μ x = 1) (t u : Fin N) (htu : t ≠ u)
    (g1 g2 g3 g4 : α → ℝ) :
    EW μ (fun rec => g1 (rec t) * g2 (rec u) * g3 (rec t) * g4 (rec u)) =
      (∑ x, μ x * (g1 x * g3 x)) * (∑ x, μ x * (g2 x * g4 x)) := by
  rw [slot4]
  have : ∀ s, ∑ x, μ x * (sel t g1 s x * sel u g2 s x * sel t g3 s x * sel u g4 s x) =
      (if s = t then ∑ x, μ x * (g1 x * g3 x) else 1) *
        (if s = u then ∑ x, μ x * (g2 x * g4 x) else 1) := by
    intro s
    by_cases hst : s = t
    · subst hst
      simp only [sel, if_neg htu, mul_one, if_true]
    · by_cases hsu : s = u
      · subst hsu
        simp only [sel, if_neg hst, mul_one, one_mul, if_true]
      · simp [sel, hst, hsu, hμ1]
  rw [Finset.prod_congr rfl (fun s _ => this s), Finset.prod_mul_distrib]
  simp [Finset.prod_ite_eq']
theorem two_slot {N : ℕ} (μ : α → ℝ) (hμ1 : ∑ x, μ x = 1) (t u : Fin N) (htu : t ≠ u)
    (g1 g2 : α → ℝ) :
    EW μ (fun rec => g1 (rec t) * g2 (rec u)) = (∑ x, μ x * g1 x) * (∑ x, μ x * g2 x) := by
  have h := pair_slot μ hμ1 t u htu g1 g2 (fun _ => (1:ℝ)) (fun _ => (1:ℝ))
  simp only [mul_one] at h
  exact h
theorem sum_ne (N : ℕ) (t : Fin N) (f : Fin N → ℝ) :
    ∑ u, (if t ≠ u then f u else 0) = ∑ u, f u - f t := by
  have h : ∀ u, (if t ≠ u then f u else 0) = f u - (if t = u then f u else 0) := by
    intro u; by_cases h : t = u <;> simp [h]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
theorem count_pairs (N : ℕ) (c : ℝ) :
    ∑ t : Fin N, ∑ u : Fin N, (if t ≠ u then c else 0) = (N:ℝ) * ((N:ℝ) - 1) * c := by
  simp only [sum_ne N _ (fun _ => c)]
  simp [Finset.sum_const, Finset.card_univ]
  ring
theorem sum_pairs_decomp (N : ℕ) (A : Fin N → Fin N → ℝ) (B : Fin N → ℝ) (c : ℝ) :
    ∑ t : Fin N, ∑ u : Fin N, (if t ≠ u then A t u + B t + B u + c else 0) =
      (∑ t : Fin N, ∑ u : Fin N, (if t ≠ u then A t u else 0)) +
        2 * ((N:ℝ) - 1) * ∑ t, B t + (N:ℝ) * ((N:ℝ) - 1) * c := by
  have h1 : ∀ t u : Fin N, (if t ≠ u then A t u + B t + B u + c else 0) =
      (if t ≠ u then A t u else 0) + (if t ≠ u then B t else 0) + (if t ≠ u then B u else 0) +
        (if t ≠ u then c else 0) := by
    intro t u; by_cases h : t ≠ u <;> simp [h]
  simp only [h1, Finset.sum_add_distrib]
  rw [count_pairs]
  simp only [sum_ne N _ (fun _ => B _), sum_ne N _ B, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : ∀ t : Fin N, ∑ _u : Fin N, B t = (N:ℝ) * B t := by
    intro t; simp [Finset.sum_const, Finset.card_univ]
  simp only [this, ← Finset.mul_sum]
  ring
theorem swap3 (C : Finset ι) (f : ι → ι → α → ℝ) :
    ∑ P ∈ C, ∑ P' ∈ C, ∑ x, f P P' x = ∑ x, ∑ P ∈ C, ∑ P' ∈ C, f P P' x :=
  calc ∑ P ∈ C, ∑ P' ∈ C, ∑ x, f P P' x = ∑ P ∈ C, ∑ x, ∑ P' ∈ C, f P P' x :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ x, ∑ P ∈ C, ∑ P' ∈ C, f P P' x := Finset.sum_comm
theorem sum_sum_ite (N : ℕ) (a b : Fin N) (c : ℝ) :
    ∑ x : Fin N, ∑ y : Fin N, (if x = a then (if y = b then c else 0) else 0) = c := by
  rw [Finset.sum_eq_single a (by intro x _ hx; simp [hx]) (by simp)]
  simp
variable (μ : α → ℝ) (C : Finset ι) (X : ι → α → ℝ)
def amean (P : ι) : ℝ := ∑ x, μ x * X P x
def Ustat (N : ℕ) (rec : Fin N → α) : ℝ :=
  (∑ t, ∑ u, if t ≠ u then ∑ P ∈ C, X P (rec t) * X P (rec u) else 0) /
    ((N : ℝ) * ((N : ℝ) - 1))
theorem ustat_mean (hμ1 : ∑ x, μ x = 1) {N : ℕ} (hN : 2 ≤ N) :
    EW μ (Ustat C X N) = ∑ P ∈ C, (amean μ X P)^2 := by
  have hD : (N : ℝ) * ((N : ℝ) - 1) ≠ 0 := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    have h1 : (N:ℝ) ≠ 0 := by linarith
    have h2 : (N:ℝ) - 1 ≠ 0 := by linarith
    exact mul_ne_zero h1 h2
  have e : Ustat C X N = fun rec => (1 / ((N : ℝ) * ((N : ℝ) - 1))) *
      ∑ t, ∑ u, if t ≠ u then ∑ P ∈ C, X P (rec t) * X P (rec u) else 0 := by
    funext rec; rw [Ustat]; ring
  rw [e, EW_mul_const, EW_sum]
  simp_rw [EW_sum, EW_ite, EW_sum]
  have h2 : ∀ t u : Fin N, (if t ≠ u then ∑ P ∈ C, EW μ (fun rec => X P (rec t) * X P (rec u))
      else 0) = if t ≠ u then ∑ P ∈ C, (amean μ X P)^2 else 0 := by
    intro t u
    by_cases h : t ≠ u
    · rw [if_pos h, if_pos h]
      refine Finset.sum_congr rfl (fun P _ => ?_)
      rw [two_slot μ hμ1 t u h, amean]; ring
    · rw [if_neg h, if_neg h]
  simp only [h2, count_pairs]
  have hN1 : (N:ℝ) - 1 ≠ 0 := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN0 : (N:ℝ) ≠ 0 := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  field_simp
theorem ustat_var (hμ1 : ∑ x, μ x = 1) {N : ℕ} (hN : 2 ≤ N) :
    EW μ (fun rec => (Ustat C X N rec - ∑ P ∈ C, (amean μ X P)^2)^2) =
      4 / (N:ℝ) * (∑ x, μ x * (∑ P ∈ C, amean μ X P * (X P x - amean μ X P))^2) +
      2 / ((N:ℝ) * ((N:ℝ) - 1)) * ∑ P ∈ C, ∑ P' ∈ C,
        (∑ x, μ x * ((X P x - amean μ X P) * (X P' x - amean μ X P')))^2 := by
  set a := amean μ X with ha
  set G := ∑ P ∈ C, (a P)^2 with hG
  set Y : ι → α → ℝ := fun P x => X P x - a P with hY
  set h : α → α → ℝ := fun x y => ∑ P ∈ C, Y P x * Y P y with hh
  set l : α → ℝ := fun x => ∑ P ∈ C, a P * Y P x with hl
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (N:ℝ) ≠ 0 := by linarith
  have hN1 : (N:ℝ) - 1 ≠ 0 := by linarith
  set D := (N:ℝ) * ((N:ℝ) - 1) with hDdef
  have hD : D ≠ 0 := mul_ne_zero hN0 hN1
  have hYmean : ∀ P, ∑ x, μ x * Y P x = 0 := by
    intro P
    simp only [hY, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ1, one_mul, ha, amean]
    ring
  have hlmean : ∑ x, μ x * l x = 0 := by
    simp only [hl, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun P _ => ?_)
    have := hYmean P
    calc ∑ x, μ x * (a P * Y P x) = a P * ∑ x, μ x * Y P x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => by ring)
      _ = 0 := by rw [this, mul_zero]
  have hpt : ∀ x y, ∑ P ∈ C, X P x * X P y = h x y + l x + l y + G := by
    intro x y
    simp only [hh, hl, hG, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    simp only [hY]; ring
  set Q : (Fin N → α) → ℝ := fun rec =>
    (1 / D) * ∑ t, ∑ u, if t ≠ u then h (rec t) (rec u) else 0 with hQ
  set L : (Fin N → α) → ℝ := fun rec => (2 / (N:ℝ)) * ∑ t, l (rec t) with hL
  have hdec : ∀ rec, Ustat C X N rec - G = Q rec + L rec := by
    intro rec
    rw [Ustat]
    simp only [hpt]
    rw [sum_pairs_decomp N (fun t u => h (rec t) (rec u)) (fun t => l (rec t)) G]
    simp only [hQ, hL]
    rw [← hDdef]
    field_simp
    ring
  have e1 : (fun rec => (Ustat C X N rec - G)^2) =
      fun rec => Q rec * Q rec + 2 * (Q rec * L rec) + L rec * L rec := by
    funext rec; rw [hdec]; ring
  rw [e1, EW_add, EW_add, EW_mul_const]
  have hLL : EW μ (fun rec => L rec * L rec) = 4 / (N:ℝ) * ∑ x, μ x * (l x)^2 := by
    have : (fun rec => L rec * L rec) = fun rec => (4 / (N:ℝ)^2) *
        ∑ v, ∑ v', l (rec v) * l (rec v') := by
      funext rec; simp only [hL]; rw [mul_mul_mul_comm, Finset.sum_mul_sum]; ring
    rw [this, EW_mul_const]
    simp_rw [EW_sum]
    have h3 : ∀ v v' : Fin N, EW μ (fun rec => l (rec v) * l (rec v')) =
        if v = v' then ∑ x, μ x * (l x)^2 else 0 := by
      intro v v'
      by_cases hv : v = v'
      · subst hv; rw [if_pos rfl]
        have := one_slot μ hμ1 v (fun x => (l x)^2)
        simpa [sq] using this
      · rw [if_neg hv]
        have := lonely1 μ v v' v' v' l l (fun _ => 1) (fun _ => 1) hv hv hv hlmean
        simpa using this
    simp only [h3, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hQL : EW μ (fun rec => Q rec * L rec) = 0 := by
    have : (fun rec => Q rec * L rec) = fun rec => (1 / D * (2 / (N:ℝ))) *
        ∑ t, ∑ u, if t ≠ u then ∑ v, ∑ P ∈ C, Y P (rec t) * Y P (rec u) * l (rec v) *
          (fun _ => (1:ℝ)) (rec u) else 0 := by
      funext rec
      simp only [hQ, hL, hh]
      rw [mul_mul_mul_comm, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      split_ifs
      · simp only [Finset.sum_mul, Finset.mul_sum, mul_one]
        try exact Finset.sum_comm
      · simp
    rw [this, EW_mul_const]
    simp_rw [EW_sum, EW_ite, EW_sum]
    have h4 : ∀ t u v : Fin N, ∀ P, t ≠ u → EW μ (fun rec => Y P (rec t) * Y P (rec u) * l (rec v) *
        (fun _ => (1:ℝ)) (rec u)) = 0 := by
      intro t u v P htu
      by_cases hvt : t = v
      · subst hvt
        have e : (fun rec : Fin N → α => Y P (rec t) * Y P (rec u) * l (rec t) *
            (fun _ => (1:ℝ)) (rec u)) =
            fun rec => Y P (rec u) * Y P (rec t) * l (rec t) * (fun _ => (1:ℝ)) (rec t) := by
          funext rec; beta_reduce; ring
        rw [e]
        exact lonely1 μ u t t t (Y P) (Y P) l (fun _ => 1) (Ne.symm htu) (Ne.symm htu) (Ne.symm htu) (hYmean P)
      · exact lonely1 μ t u v u (Y P) (Y P) l (fun _ => 1) htu hvt htu (hYmean P)
    have h5 : ∀ t u : Fin N, (if t ≠ u then ∑ v, ∑ P ∈ C, EW μ (fun rec => Y P (rec t) *
        Y P (rec u) * l (rec v) * (fun _ => (1:ℝ)) (rec u)) else 0) = 0 := by
      intro t u
      split_ifs with htu
      · exact Finset.sum_eq_zero (fun v _ => Finset.sum_eq_zero (fun P _ => h4 t u v P htu))
      · rfl
    simp only [h5, Finset.sum_const_zero, mul_zero]
  have hQQ : EW μ (fun rec => Q rec * Q rec) = 2 / D * ∑ P ∈ C, ∑ P' ∈ C,
      (∑ x, μ x * (Y P x * Y P' x))^2 := by
    set S2 := ∑ P ∈ C, ∑ P' ∈ C, (∑ x, μ x * (Y P x * Y P' x))^2 with hS2
    have : (fun rec => Q rec * Q rec) = fun rec => (1 / D)^2 *
        ∑ t, ∑ u, ∑ t', ∑ u', if t ≠ u then (if t' ≠ u' then ∑ P ∈ C, ∑ P' ∈ C,
          Y P (rec t) * Y P (rec u) * Y P' (rec t') * Y P' (rec u') else 0) else 0 := by
      funext rec
      simp only [hQ, hh]
      rw [mul_mul_mul_comm, ← sq]
      congr 1
      simp only [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun t' _ =>
        Finset.sum_congr rfl (fun u' _ => ?_)))
      by_cases h1 : t ≠ u
      · by_cases h2 : t' ≠ u'
        · simp only [if_pos h1, if_pos h2]
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl (fun P _ => Finset.sum_congr rfl (fun P' _ => by ring))
        · simp [h1, h2]
      · simp [h1]
    rw [this, EW_mul_const]
    simp_rw [EW_sum, EW_ite, EW_sum]
    have hquad : ∀ t u t' u' : Fin N, ∀ P P', t ≠ u → t' ≠ u' →
        EW μ (fun rec => Y P (rec t) * Y P (rec u) * Y P' (rec t') * Y P' (rec u')) =
          (if t' = t then (if u' = u then (∑ x, μ x * (Y P x * Y P' x))^2 else 0) else 0) +
          (if t' = u then (if u' = t then (∑ x, μ x * (Y P x * Y P' x))^2 else 0) else 0) := by
      intro t u t' u' P P' htu htu'
      by_cases c1 : t' = t ∧ u' = u
      · obtain ⟨rfl, rfl⟩ := c1
        rw [pair_slot μ hμ1 t' u' htu]
        simp [Ne.symm htu, sq]
      · by_cases c2 : t' = u ∧ u' = t
        · obtain ⟨rfl, rfl⟩ := c2
          have e : (fun rec : Fin N → α => Y P (rec u') * Y P (rec t') * Y P' (rec t') *
              Y P' (rec u')) =
              fun rec => Y P (rec u') * Y P (rec t') * Y P' (rec u') * Y P' (rec t') := by
            funext rec; ring
          rw [e, pair_slot μ hμ1 u' t' htu]
          simp [htu, sq]
        · have hz : EW μ (fun rec => Y P (rec t) * Y P (rec u) * Y P' (rec t') *
              Y P' (rec u')) = 0 := by
            by_cases d1 : t ≠ t' ∧ t ≠ u'
            · exact lonely1 μ t u t' u' _ _ _ _ htu d1.1 d1.2 (hYmean P)
            · by_cases d2 : u ≠ t' ∧ u ≠ u'
              · have e : (fun rec : Fin N → α => Y P (rec t) * Y P (rec u) * Y P' (rec t') *
                    Y P' (rec u')) =
                    fun rec => Y P (rec u) * Y P (rec t) * Y P' (rec t') * Y P' (rec u') := by
                  funext rec; ring
                rw [e]
                exact lonely1 μ u t t' u' _ _ _ _ (Ne.symm htu) d2.1 d2.2 (hYmean P)
              · exfalso
                simp only [not_and_or, not_not] at d1 d2
                rcases d1 with d1 | d1 <;> rcases d2 with d2 | d2
                · exact htu (d1.trans d2.symm)
                · exact c1 ⟨d1.symm, d2.symm⟩
                · exact c2 ⟨d2.symm, d1.symm⟩
                · exact htu (d1.trans d2.symm)
          rw [hz]
          have n1 : ¬ (t' = t ∧ u' = u) := c1
          have n2 : ¬ (t' = u ∧ u' = t) := c2
          by_cases e1 : t' = t
          · by_cases e2 : u' = u
            · exact absurd ⟨e1, e2⟩ n1
            · by_cases e3 : t' = u
              · exact absurd (e1.symm.trans e3) htu
              · simp [e1, e2, e3, htu, Ne.symm htu]
          · by_cases e3 : t' = u
            · by_cases e4 : u' = t
              · exact absurd ⟨e3, e4⟩ n2
              · simp [e1, e3, e4, htu, Ne.symm htu]
            · simp [e1, e3, htu, Ne.symm htu]
    have h6 : ∀ t u : Fin N, (∑ t', ∑ u', if t ≠ u then (if t' ≠ u' then ∑ P ∈ C, ∑ P' ∈ C,
        EW μ (fun rec => Y P (rec t) * Y P (rec u) * Y P' (rec t') * Y P' (rec u')) else 0)
          else 0) = if t ≠ u then 2 * S2 else 0 := by
      intro t u
      by_cases htu : t ≠ u
      · simp only [if_pos htu]
        have h7 : ∀ t' u' : Fin N, (if t' ≠ u' then ∑ P ∈ C, ∑ P' ∈ C,
            EW μ (fun rec => Y P (rec t) * Y P (rec u) * Y P' (rec t') * Y P' (rec u')) else 0) =
            (if t' = t then (if u' = u then S2 else 0) else 0) +
            (if t' = u then (if u' = t then S2 else 0) else 0) := by
          intro t' u'
          by_cases htu' : t' ≠ u'
          · rw [if_pos htu']
            simp only [hquad t u t' u' _ _ htu htu', Finset.sum_add_distrib]
            by_cases e1 : t' = t <;> by_cases e2 : u' = u <;> by_cases e3 : t' = u <;>
              by_cases e4 : u' = t <;> simp [e1, e2, e3, e4, hS2]
          · rw [if_neg htu']
            simp only [not_not] at htu'
            subst htu'
            by_cases e1 : t' = t
            · subst e1
              have : ¬ t' = u := htu
              simp [this, Ne.symm htu]
            · simp [e1]
        simp only [h7, Finset.sum_add_distrib, sum_sum_ite]
        ring
      · simp only [if_neg htu, Finset.sum_const_zero]
    simp only [h6, count_pairs]
    rw [← hDdef]
    field_simp
  rw [hQQ, hQL, hLL]
  simp only [hl, hY, ← hDdef]
  ring
theorem ustat_var_le (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) {N : ℕ} (hN : 2 ≤ N) :
    EW μ (fun rec => (Ustat C X N rec - ∑ P ∈ C, (amean μ X P)^2)^2) ≤
      4 / (N:ℝ) * (∑ x, μ x * (∑ P ∈ C, amean μ X P * X P x)^2) +
      2 / ((N:ℝ) * ((N:ℝ) - 1)) * ∑ P ∈ C, ∑ P' ∈ C, (∑ x, μ x * (X P x * X P' x))^2 := by
  rw [ustat_var μ C X hμ1 hN]
  set a := amean μ X with ha
  set G := ∑ P ∈ C, (a P)^2 with hG
  set A : α → ℝ := fun x => ∑ P ∈ C, a P * X P x with hA
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hD : 0 < 2 / ((N:ℝ) * ((N:ℝ) - 1)) := by
    apply div_pos (by norm_num); apply mul_pos <;> linarith
  have h4 : 0 < 4 / (N:ℝ) := div_pos (by norm_num) (by linarith)
  have hAmean : ∑ x, μ x * A x = G := by
    simp only [hA, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    rw [sq, ha, amean, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => by ring)
  have hlA : ∀ x, ∑ P ∈ C, a P * (X P x - a P) = A x - G := by
    intro x; simp only [hA, hG, mul_sub, Finset.sum_sub_distrib, sq]
  have hvar : ∑ x, μ x * (A x - G)^2 = ∑ x, μ x * (A x)^2 - G^2 := by
    have : ∀ x, μ x * (A x - G)^2 = μ x * (A x)^2 - 2 * G * (μ x * A x) + G^2 * μ x := by
      intro x; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hAmean,
      hμ1]
    ring
  have hvar0 : 0 ≤ ∑ x, μ x * (A x - G)^2 :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (hμ0 x) (sq_nonneg _))
  have hM : ∀ P P', ∑ x, μ x * ((X P x - a P) * (X P' x - a P')) =
      ∑ x, μ x * (X P x * X P' x) - a P * a P' := by
    intro P P'
    have : ∀ x, μ x * ((X P x - a P) * (X P' x - a P')) = μ x * (X P x * X P' x) -
        a P' * (μ x * X P x) - a P * (μ x * X P' x) + a P * a P' * μ x := by
      intro x; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hμ1]
    simp only [ha, amean]; ring
  have hcross : ∑ P ∈ C, ∑ P' ∈ C, (∑ x, μ x * (X P x * X P' x)) * (a P * a P') =
      ∑ x, μ x * (A x)^2 := by
    have e1 : ∀ x, μ x * (A x)^2 = ∑ P ∈ C, ∑ P' ∈ C, μ x * (X P x * X P' x) * (a P * a P') := by
      intro x
      simp only [hA]
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun P _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun P' _ => by ring)
    simp only [e1, Finset.sum_mul]
    exact swap3 C _
  have hGG : ∑ P ∈ C, ∑ P' ∈ C, (a P * a P')^2 = G^2 := by
    rw [hG, sq (∑ P ∈ C, a P ^ 2), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun P _ => Finset.sum_congr rfl (fun P' _ => by ring))
  have hS2 : ∑ P ∈ C, ∑ P' ∈ C, (∑ x, μ x * ((X P x - a P) * (X P' x - a P')))^2 =
      ∑ P ∈ C, ∑ P' ∈ C, (∑ x, μ x * (X P x * X P' x))^2 - 2 * ∑ x, μ x * (A x)^2 + G^2 := by
    simp only [hM]
    have : ∀ P P', (∑ x, μ x * (X P x * X P' x) - a P * a P')^2 =
        (∑ x, μ x * (X P x * X P' x))^2 - 2 * ((∑ x, μ x * (X P x * X P' x)) * (a P * a P')) +
          (a P * a P')^2 := by intro P P'; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcross,
      hGG]
  simp only [hlA, hvar, hS2]
  have hGA : G^2 ≤ ∑ x, μ x * (A x)^2 := by linarith
  have k1 : 4 / (N:ℝ) * (∑ x, μ x * (A x)^2 - G^2) ≤ 4 / (N:ℝ) * ∑ x, μ x * (A x)^2 := by
    apply mul_le_mul_of_nonneg_left _ h4.le; nlinarith [sq_nonneg G]
  have k2 : 2 / ((N:ℝ) * ((N:ℝ) - 1)) * (∑ P ∈ C, ∑ P' ∈ C, (∑ x, μ x * (X P x * X P' x))^2 -
      2 * ∑ x, μ x * (A x)^2 + G^2) ≤
      2 / ((N:ℝ) * ((N:ℝ) - 1)) * ∑ P ∈ C, ∑ P' ∈ C, (∑ x, μ x * (X P x * X P' x))^2 := by
    apply mul_le_mul_of_nonneg_left _ hD.le; nlinarith [sq_nonneg G]
  linarith
theorem double_moment (ν : α → ℝ) :
    ∑ P ∈ C, ∑ P' ∈ C, (∑ x, ν x * (X P x * X P' x))^2 =
      ∑ x, ∑ y, ν x * ν y * (∑ P ∈ C, X P x * X P y)^2 := by
  have h1 : ∀ x y, ν x * ν y * (∑ P ∈ C, X P x * X P y)^2 =
      ∑ P ∈ C, ∑ P' ∈ C, (ν x * (X P x * X P' x)) * (ν y * (X P y * X P' y)) := by
    intro x y
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun P' _ => by ring)
  simp only [h1]
  have h2 : ∀ P P', (∑ x, ν x * (X P x * X P' x))^2 =
      ∑ x, ∑ y, (ν x * (X P x * X P' x)) * (ν y * (X P y * X P' y)) := by
    intro P P'; rw [sq, Finset.sum_mul_sum]
  simp only [h2]
  rw [swap3]
  exact Finset.sum_congr rfl (fun x _ => swap3 C _)
theorem compare1 (ν : α → ℝ) (K : ℝ) (hμ0 : ∀ x, 0 ≤ μ x) (hμν : ∀ x, μ x ≤ K * ν x)
    (f : α → ℝ) : ∑ x, μ x * (f x)^2 ≤ K * ∑ x, ν x * (f x)^2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun x _ => ?_)
  have := mul_le_mul_of_nonneg_right (hμν x) (sq_nonneg (f x))
  linarith
theorem compare2 (ν : α → ℝ) (K : ℝ) (hμ0 : ∀ x, 0 ≤ μ x) (hμν : ∀ x, μ x ≤ K * ν x)
    (F : α → α → ℝ) :
    ∑ x, ∑ y, μ x * μ y * (F x y)^2 ≤ K^2 * ∑ x, ∑ y, ν x * ν y * (F x y)^2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun y _ => ?_)
  have h1 : μ x * μ y ≤ (K * ν x) * (K * ν y) :=
    mul_le_mul (hμν x) (hμν y) (hμ0 y) (le_trans (hμ0 x) (hμν x))
  have := mul_le_mul_of_nonneg_right h1 (sq_nonneg (F x y))
  nlinarith
end UStat
end LindbladTolerant.Testing.E42
end
set_option autoImplicit false
open scoped ComplexOrder
noncomputable section
open scoped BigOperators Matrix
namespace LindbladTolerant.Testing.E42
open LindbladTolerant.Testing
attribute [local instance] Classical.propDecidable Classical.decEq
variable {n : ℕ}
def site (s : Finset (Fin n)) (i : Fin n) (b : Fin 3) (σ : Bool) : Matrix Bool Bool ℂ :=
  fun u v => if i ∈ s then ((if u = v then 1 else 0) +
      (sign σ : ℂ) * onePauli ⟨b.val+1, by omega⟩ u v) / 2
    else if u = v then 1 else 0
theorem recordEffect_eq (s : Finset (Fin n)) (r : ProductRecord n) :
    recordEffect s r = PL.prodMat (fun i => site s i (r.1 i) (r.2 i)) := rfl
def v3 (s : Finset (Fin n)) (i : Fin n) (b : Fin 3) (σ : Bool) : ℝ :=
  if i ∈ s then 1/3 else if b = 0 ∧ σ = false then 1 else 0
def v6 (s : Finset (Fin n)) (i : Fin n) (b : Fin 3) (σ : Bool) : ℝ :=
  if i ∈ s then 1/6 else if b = 0 ∧ σ = false then 1 else 0
def xi (P : Pauli n) (i : Fin n) (b : Fin 3) (σ : Bool) : ℝ :=
  if P i = 0 then 1 else if b.val + 1 = (P i).val then 3 * sign σ else 0
def mixW (s : Finset (Fin n)) (r : ProductRecord n) : ℝ := ∏ i, v6 s i (r.1 i) (r.2 i)
theorem record_sum {R : Type*} [CommSemiring R] (f : Fin n → Fin 3 → Bool → R) :
    ∑ r : ProductRecord n, ∏ i, f i (r.1 i) (r.2 i) = ∏ i, ∑ b, ∑ σ, f i b σ := by
  have e1 : ∀ i, ∑ b, ∑ σ, f i b σ = ∑ w : Fin 3 × Bool, f i w.1 w.2 := by
    intro i; rw [Fintype.sum_prod_type]
  simp only [e1]
  rw [Fintype.prod_sum]
  exact (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin 3) (fun _ => Bool))
    _ _ (fun w => rfl)).symm
theorem valid_eq (s : Finset (Fin n)) (r : ProductRecord n) :
    (if ∀ i, i ∉ s → r.1 i = 0 ∧ r.2 i = false then (3 : ℝ)^(-(s.card : ℤ)) else 0) =
      ∏ i, v3 s i (r.1 i) (r.2 i) := by
  split_ifs with h
  · have : ∀ i, v3 s i (r.1 i) (r.2 i) = if i ∈ s then (3:ℝ)⁻¹ else 1 := by
      intro i
      by_cases hi : i ∈ s
      · simp [v3, hi]
      · simp [v3, hi, (h i hi).1, (h i hi).2]
    rw [Finset.prod_congr rfl (fun i _ => this i), Finset.prod_ite, Finset.prod_const_one,
      mul_one, Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter, zpow_neg,
      zpow_natCast, inv_pow]
  · push Not at h
    obtain ⟨i, hi, hr⟩ := h
    refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
    simp only [v3, hi, if_false]
    rw [if_neg]
    intro hc; exact hr hc.1 hc.2
theorem entry_eq (r : ProductRecord n) (P : Pauli n) :
    recordEntry r P = ∏ i, xi P i (r.1 i) (r.2 i) := by
  unfold recordEntry
  split_ifs with h
  · have : ∀ i, xi P i (r.1 i) (r.2 i) = if P i = 0 then 1 else 3 * sign (r.2 i) := by
      intro i
      by_cases hp : P i = 0
      · simp [xi, hp]
      · have hs : i ∈ support P := by simp [support, hp]
        simp [xi, hp, h i hs]
    rw [Finset.prod_congr rfl (fun i _ => this i), Finset.prod_ite, Finset.prod_const_one,
      one_mul, Finset.prod_mul_distrib, Finset.prod_const]
    have hsupp : Finset.univ.filter (fun i => ¬ P i = 0) = support P := rfl
    rw [hsupp, weight]
  · push Not at h
    obtain ⟨i, hi, hr⟩ := h
    refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
    have hp : P i ≠ 0 := by simpa [support] using hi
    simp [xi, hp, hr]
theorem weight_eq (sigma : Op (Qubits n × Qubits n)) (s : Finset (Fin n)) (r : ProductRecord n) :
    recordWeight sigma s r = (∏ i, v3 s i (r.1 i) (r.2 i)) *
      (recordEffect s r * traceSystem sigma).trace.re := by
  rw [← valid_eq, recordWeight]
  split_ifs <;> simp
theorem effect_sum (s : Finset (Fin n)) (w : Fin n → Fin 3 → Bool → ℝ) :
    ∑ r : ProductRecord n, (((∏ i, w i (r.1 i) (r.2 i) : ℝ)) : ℂ) • recordEffect s r =
      PL.prodMat (fun i => ∑ b, ∑ σ, ((w i b σ : ℝ) : ℂ) • site s i b σ) := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, recordEffect_eq, PL.prodMat,
    Complex.ofReal_prod]
  simp only [← Finset.prod_mul_distrib]
  exact record_sum (fun i b σ => ((w i b σ : ℝ) : ℂ) * site s i b σ (x i) (y i))
theorem re_trace_sum (s : Finset (Fin n)) (c : ProductRecord n → ℝ) (ρ : Op (Qubits n)) :
    ∑ r, c r * (recordEffect s r * ρ).trace.re =
      ((∑ r, ((c r : ℝ) : ℂ) • recordEffect s r) * ρ).trace.re := by
  rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
theorem site_sum (s : Finset (Fin n)) (i : Fin n) (P : Pauli n) (hP : i ∉ s → P i = 0) :
    ∑ b, ∑ σ, (((v3 s i b σ * xi P i b σ : ℝ)) : ℂ) • site s i b σ = onePauli (P i) := by
  ext u v
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hi : i ∈ s
  · simp only [v3, xi, site, hi, if_true]
    generalize P i = p
    fin_cases p <;> cases u <;> cases v <;>
      simp [Fin.sum_univ_three, onePauli, sign] <;> norm_num <;> ring_nf
  · have hp := hP hi
    simp only [v3, xi, site, hi, hp, if_false, if_true]
    cases u <;> cases v <;> simp [Fin.sum_univ_three, onePauli]
theorem weight_entry_sum (sigma : Op (Qubits n × Qubits n)) (s : Finset (Fin n)) (P : Pauli n)
    (hP : support P ⊆ s) :
    ∑ r, recordWeight sigma s r * recordEntry r P = marginalCoefficient sigma P := by
  have e : ∀ r, recordWeight sigma s r * recordEntry r P =
      (∏ i, (v3 s i (r.1 i) (r.2 i) * xi P i (r.1 i) (r.2 i))) *
        (recordEffect s r * traceSystem sigma).trace.re := by
    intro r; rw [weight_eq, entry_eq, Finset.prod_mul_distrib]; ring
  simp only [e]
  rw [re_trace_sum s (fun r => ∏ i, (v3 s i (r.1 i) (r.2 i) * xi P i (r.1 i) (r.2 i))),
    effect_sum s (fun i b σ => v3 s i b σ * xi P i b σ)]
  have hP' : ∀ i, i ∉ s → P i = 0 := by
    intro i hi
    by_contra hc
    exact hi (hP (by simp [support, hc]))
  simp only [site_sum s _ P (hP' _)]
  rfl
theorem entry_zero (r : ProductRecord n) : recordEntry r (0 : Pauli n) = 1 := by
  simp [recordEntry, support, weight]
theorem weight_total (sigma : Op (Qubits n × Qubits n)) (s : Finset (Fin n)) :
    ∑ r, recordWeight sigma s r = (traceSystem sigma).trace.re := by
  have := weight_entry_sum sigma s 0 (by simp [support])
  simp only [entry_zero, mul_one] at this
  rw [this, marginalCoefficient, PL.pauliMatrix_zero, one_mul]
theorem mix_site (s : Finset (Fin n)) (i : Fin n) (P Q : Pauli n)
    (hP : i ∉ s → P i = 0 ∧ Q i = 0) :
    ∑ b, ∑ σ, v6 s i b σ * (xi P i b σ * xi Q i b σ) =
      if P i = Q i then (if P i = 0 then 1 else 3) else 0 := by
  by_cases hi : i ∈ s
  · simp only [v6, xi, hi, if_true]
    generalize P i = p
    generalize Q i = q
    fin_cases p <;> fin_cases q <;> simp [Fin.sum_univ_three, sign] <;> norm_num
  · obtain ⟨hp, hq⟩ := hP hi
    simp [v6, xi, hi, hp, hq, Fin.sum_univ_three, Fintype.sum_bool, Finset.filter_insert,
      Finset.filter_singleton]
theorem mix_orth (s : Finset (Fin n)) (P Q : Pauli n) (hP : support P ⊆ s) (hQ : support Q ⊆ s) :
    ∑ r, mixW s r * (recordEntry r P * recordEntry r Q) =
      if P = Q then (3 : ℝ)^(weight P) else 0 := by
  have e : ∀ r : ProductRecord n, mixW s r * (recordEntry r P * recordEntry r Q) =
      ∏ i, (v6 s i (r.1 i) (r.2 i) * (xi P i (r.1 i) (r.2 i) * xi Q i (r.1 i) (r.2 i))) := by
    intro r
    rw [mixW, entry_eq, entry_eq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp only [e]
  rw [record_sum (fun i b σ => v6 s i b σ * (xi P i b σ * xi Q i b σ))]
  have hPQ : ∀ i, i ∉ s → P i = 0 ∧ Q i = 0 := by
    intro i hi
    constructor
    · by_contra hc; exact hi (hP (by simp [support, hc]))
    · by_contra hc; exact hi (hQ (by simp [support, hc]))
  simp only [mix_site s _ P Q (hPQ _)]
  by_cases h : P = Q
  · subst h
    simp only [if_true, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    rfl
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, P i ≠ Q i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
end LindbladTolerant.Testing.E42
end
set_option autoImplicit false
open scoped ComplexOrder
noncomputable section
open scoped BigOperators Matrix
namespace LindbladTolerant.Testing.E42
open LindbladTolerant.Testing
variable {n : ℕ}
theorem site_herm (s : Finset (Fin n)) (i : Fin n) (b : Fin 3) (σ : Bool) :
    (site s i b σ)ᴴ = site s i b σ := by
  ext u v
  simp only [Matrix.conjTranspose_apply, site]
  by_cases hi : i ∈ s
  · simp only [hi, if_true]
    fin_cases b <;> cases σ <;> cases u <;> cases v <;> simp [onePauli, sign]
  · simp only [hi, if_false]
    cases u <;> cases v <;> simp
theorem site_idem (s : Finset (Fin n)) (i : Fin n) (b : Fin 3) (σ : Bool) :
    site s i b σ * site s i b σ = site s i b σ := by
  ext u v
  simp only [Matrix.mul_apply, Fintype.sum_bool, site]
  by_cases hi : i ∈ s
  · simp only [hi, if_true]
    fin_cases b <;> cases σ <;> cases u <;> cases v <;> simp [onePauli, sign] <;> ring_nf <;>
      simp [Complex.I_sq] <;> ring_nf
  · simp only [hi, if_false]
    cases u <;> cases v <;> simp
theorem site_trace (s : Finset (Fin n)) (i : Fin n) (b : Fin 3) (σ : Bool) :
    (site s i b σ).trace = Complex.ofReal (if i ∈ s then (1:ℝ) else 2) := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_bool, site]
  by_cases hi : i ∈ s
  · simp only [hi, if_true]
    fin_cases b <;> cases σ <;> simp [onePauli, sign] <;> ring_nf
  · simp only [hi, if_false]
    norm_num
theorem effect_herm (s : Finset (Fin n)) (r : ProductRecord n) :
    (recordEffect s r)ᴴ = recordEffect s r := by
  rw [recordEffect_eq, PL.prodMat_conjTranspose]
  simp only [site_herm]
theorem effect_idem (s : Finset (Fin n)) (r : ProductRecord n) :
    recordEffect s r * recordEffect s r = recordEffect s r := by
  rw [recordEffect_eq, PL.prodMat_mul]
  simp only [site_idem]
theorem effect_trace (s : Finset (Fin n)) (r : ProductRecord n) :
    (recordEffect s r).trace = Complex.ofReal (∏ i : Fin n, (if i ∈ s then (1:ℝ) else 2)) := by
  rw [recordEffect_eq, PL.trace_prodMat, Complex.ofReal_prod]
  simp only [site_trace]
theorem effect_re_trace_nonneg (s : Finset (Fin n)) (r : ProductRecord n) (M : Op (Qubits n))
    (hM : M.PosSemidef) : 0 ≤ (recordEffect s r * M).trace.re := by
  set E := recordEffect s r
  have h1 : (E * M).trace = (Eᴴ * M * E).trace := by
    calc (E * M).trace = ((E * E) * M).trace := by rw [effect_idem]
      _ = (E * (E * M)).trace := by rw [Matrix.mul_assoc]
      _ = ((E * M) * E).trace := Matrix.trace_mul_comm _ _
      _ = (Eᴴ * M * E).trace := by rw [effect_herm]
  rw [h1]
  have h2 := (hM.conjTranspose_mul_mul_same E).trace_nonneg
  exact (Complex.le_def.mp h2).1
theorem v3_nonneg (s : Finset (Fin n)) (i : Fin n) (b : Fin 3) (σ : Bool) : 0 ≤ v3 s i b σ := by
  unfold v3; split_ifs <;> norm_num
theorem weight_nonneg (sigma : Op (Qubits n × Qubits n)) (s : Finset (Fin n)) (r : ProductRecord n)
    (h : (traceSystem sigma).PosSemidef) : 0 ≤ recordWeight sigma s r := by
  rw [weight_eq]
  exact mul_nonneg (Finset.prod_nonneg (fun i _ => v3_nonneg _ _ _ _))
    (effect_re_trace_nonneg s r _ h)
theorem weight_le {k : ℕ} (sigma : Op (Qubits n × Qubits n)) (s : Finset (Fin n))
    (r : ProductRecord n)
    (h : (((2 : ℂ)^k / (2 : ℂ)^n) • (1 : Op (Qubits n)) - traceSystem sigma).PosSemidef) :
    recordWeight sigma s r ≤ (2:ℝ)^k * mixW s r := by
  have h0 := effect_re_trace_nonneg s r _ h
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    effect_trace, Complex.sub_re] at h0
  have hc : ((2 : ℂ)^k / (2 : ℂ)^n) = (((2:ℝ)^k / (2:ℝ)^n : ℝ) : ℂ) := by push_cast; ring
  rw [hc, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re] at h0
  rw [weight_eq]
  set V := ∏ i, v3 s i (r.1 i) (r.2 i)
  set T := ∏ i : Fin n, (if i ∈ s then 1 else 2 : ℝ)
  have hV : 0 ≤ V := Finset.prod_nonneg (fun i _ => v3_nonneg _ _ _ _)
  have h1 : V * (recordEffect s r * traceSystem sigma).trace.re ≤ V * ((2:ℝ)^k / (2:ℝ)^n * T) :=
    mul_le_mul_of_nonneg_left (by linarith) hV
  have h2 : V * ((2:ℝ)^k / (2:ℝ)^n * T) = (2:ℝ)^k * mixW s r := by
    have h2n : (2:ℝ)^n = ∏ _i : Fin n, (2:ℝ) := by simp
    have : V * T / (2:ℝ)^n = mixW s r := by
      rw [h2n, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib, mixW]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      unfold v3 v6
      split_ifs <;> norm_num
    rw [← this]; ring
  linarith
theorem traceSystem_psd {I J : Type*} [Fintype I] [Fintype J] (x : Op (I × J))
    (hx : x.PosSemidef) : (traceSystem x).PosSemidef := by
  have e : traceSystem x = ∑ a : I, x.submatrix (fun j => (a, j)) (fun j => (a, j)) := by
    ext i j; simp [traceSystem, Matrix.sum_apply]
  rw [e]
  exact Matrix.posSemidef_sum _ (fun a _ => hx.submatrix _)
theorem trace_traceSystem {I J : Type*} [Fintype I] [Fintype J] (x : Op (I × J)) :
    (traceSystem x).trace = x.trace := by
  simp only [Matrix.trace, Matrix.diag, traceSystem, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
theorem trace_pauli_real (ρ : Op (Qubits n)) (hH : ρ.IsHermitian) (p : Pauli n) :
    (((pauliMatrix p * ρ).trace.re : ℝ) : ℂ) = (pauliMatrix p * ρ).trace := by
  rw [← Complex.conj_eq_iff_re]
  have : star ((pauliMatrix p * ρ).trace) = (pauliMatrix p * ρ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hH.eq,
      (PL.pauliMatrix_isHermitian p).eq, Matrix.trace_mul_comm]
  exact this
theorem marginalG_eq (sigma : Op (Qubits n × Qubits n)) (hH : (traceSystem sigma).IsHermitian)
    (htr : (traceSystem sigma).trace.re = 1) :
    marginalG sigma = (2:ℝ)^n * (traceSystem sigma * traceSystem sigma).trace.re - 1 := by
  set ρ := traceSystem sigma
  have hpars : (2:ℝ)^n * (ρ * ρ).trace.re = ∑ p, (marginalCoefficient sigma p)^2 := by
    have hexp := PL.pauli_expansion ρ
    have h1 : (ρ * ρ).trace = ∑ p, pauliCoefficient ρ p * (pauliMatrix p * ρ).trace := by
      calc (ρ * ρ).trace = ((∑ p, pauliCoefficient ρ p • pauliMatrix p) * ρ).trace := by
            rw [← hexp]
        _ = _ := by
            rw [Matrix.sum_mul, Matrix.trace_sum]
            simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have h2 : ∀ p, pauliCoefficient ρ p * (pauliMatrix p * ρ).trace =
        ((((marginalCoefficient sigma p)^2 / (2:ℝ)^n : ℝ)) : ℂ) := by
      intro p
      rw [pauliCoefficient, ← trace_pauli_real ρ hH p, marginalCoefficient]
      push_cast; ring
    rw [h1]
    simp only [h2, ← Complex.ofReal_sum, Complex.ofReal_re, ← Finset.sum_div]
    field_simp
  rw [hpars, marginalG, Finset.sum_erase_eq_sub (Finset.mem_univ 0)]
  have h0 : marginalCoefficient sigma 0 = 1 := by
    rw [marginalCoefficient, PL.pauliMatrix_zero, Matrix.one_mul]; exact htr
  rw [h0]; ring
theorem final_arith (N : ℕ) (hN : 2 ≤ N) (a b G g0 c c0 : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hG : G ≤ g0) (hc0 : 0 ≤ c) (hc : c ≤ c0) :
    4 / (N:ℝ) * (a * G) + 2 / ((N:ℝ) * ((N:ℝ) - 1)) * (b * c) ≤
      4 * a * g0 / (N:ℝ) + 4 * b * c0 / (N:ℝ)^2 := by
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0:ℝ) < N := by linarith
  have h1 : 4 / (N:ℝ) * (a * G) ≤ 4 * a * g0 / (N:ℝ) := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hNp]
    nlinarith
  have hD : (0:ℝ) < (N:ℝ) * ((N:ℝ) - 1) := by nlinarith
  have h2 : 2 / ((N:ℝ) * ((N:ℝ) - 1)) ≤ 4 / (N:ℝ)^2 := by
    rw [div_le_div_iff₀ hD (by positivity)]
    nlinarith
  have h3 : 2 / ((N:ℝ) * ((N:ℝ) - 1)) * (b * c) ≤ 4 / (N:ℝ)^2 * (b * c0) := by
    apply mul_le_mul h2 (mul_le_mul_of_nonneg_left hc hb) (mul_nonneg hb hc0) (by positivity)
  have h4 : 4 / (N:ℝ)^2 * (b * c0) = 4 * b * c0 / (N:ℝ)^2 := by ring
  linarith
end LindbladTolerant.Testing.E42
end
open LindbladTolerant.Testing LindbladTolerant.Testing.E42 in
theorem solution {n k m N : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hN : 2 ≤ N)
    (g : Super (Qubits n) (Qubits n)) (hl : LocalGenerator k g) (hp : 0 < rate g) :
    ∀ q : Fin m → Pauli n, 0 < discoveryWeight (jumpState g hp) q →
      conditionalMean (jumpState g hp) k q N = candidateG (jumpState g hp) (candidateSet k q) ∧
      conditionalVariance (jumpState g hp) k q N ≤
        4 * (6 : ℝ)^k * ((2 : ℝ)^k - 1) / (N : ℝ) +
        4 * (16 : ℝ)^k * (6 : ℝ)^(2*k) * (m : ℝ)^2 / (N : ℝ)^2 := by
  intro q hq
  obtain ⟨hloc1, -, hloc3, -, -⟩ := jump_state_locality_bounds hn hk g hl hp
  have hcard := ((candidate_approximation hn hk hm g hl hp).1 q hq).2
  set σ := jumpState g hp with hσ
  set s := discoveredSupport q with hs
  set C := candidateSet k q with hC
  have hσpsd : σ.PosSemidef := by
    obtain ⟨r, hr, -⟩ := hl
    have hblock := (canonical_jump_block hn r).2.1
    rw [hr] at hblock
    have hCpsd : (canonicalC g).PosSemidef := by
      rw [← hblock, representationC]
      refine Matrix.posSemidef_sum _ (fun a _ => ?_)
      have : outer (ket (r.jump a)) (ket (r.jump a)) =
          Matrix.vecMulVec (ket (r.jump a)) (star (ket (r.jump a))) := by
        ext i j; rfl
      rw [this]
      exact Matrix.posSemidef_vecMulVec_self_star _
    have hσe : σ = ((rate g)⁻¹ : ℝ) • canonicalC g := by
      rw [hσ, jumpState]; ext i j; simp [Complex.ofReal_inv]
    rw [hσe]
    exact hCpsd.smul (inv_nonneg.mpr hp.le)
  have hpsd : (traceSystem σ).PosSemidef := traceSystem_psd σ hσpsd
  have htr : (traceSystem σ).trace.re = 1 := by
    rw [trace_traceSystem, hσ, jumpState, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_inv,
      Complex.re_ofReal_mul, rate.eq_def]
    exact inv_mul_cancel₀ hp.ne'
  set μ : ProductRecord n → ℝ := fun r => recordWeight σ s r with hμ
  have hμ0 : ∀ r, 0 ≤ μ r := fun r => weight_nonneg σ s r hpsd
  have hμ1 : ∑ r, μ r = 1 := by rw [hμ]; simp only; rw [weight_total, htr]
  have hμν : ∀ r, μ r ≤ (2:ℝ)^k * mixW s r := fun r => weight_le σ s r hloc1
  set X : Pauli n → ProductRecord n → ℝ := fun P r => recordEntry r P with hX
  have hsupp : ∀ P ∈ C, support P ⊆ s := by
    intro P hP
    rw [hC, candidateSet, Finset.mem_filter] at hP
    obtain ⟨i, j, hij⟩ := hP.2.2.2
    intro x hx
    rcases Finset.mem_union.mp (hij hx) with h | h
    · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩
    · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h⟩
  have hwt : ∀ P ∈ C, weight P ≤ k := by
    intro P hP
    rw [hC, candidateSet, Finset.mem_filter] at hP
    exact hP.2.2.1
  have ha : ∀ P ∈ C, amean μ X P = marginalCoefficient σ P := by
    intro P hP
    rw [amean]
    exact weight_entry_sum σ s P (hsupp P hP)
  have hGa : ∑ P ∈ C, (amean μ X P)^2 = candidateG σ C := by
    rw [candidateG]
    exact Finset.sum_congr rfl (fun P hP => by rw [ha P hP])
  have hU : ∀ rec : Fin N → ProductRecord n, uStatistic C rec = Ustat C X N rec := by
    intro rec
    unfold uStatistic Ustat
    congr 1
  have hmean : conditionalMean σ k q N = candidateG σ C := by
    have h1 := ustat_mean μ C X hμ1 hN
    rw [hGa] at h1
    rw [← h1, conditionalMean, EW]
    refine Finset.sum_congr rfl (fun rec _ => ?_)
    rw [hU]; rfl
  refine ⟨hmean, ?_⟩
  have hvar : conditionalVariance σ k q N =
      EW μ (fun rec => (Ustat C X N rec - ∑ P ∈ C, (amean μ X P)^2)^2) := by
    rw [conditionalVariance, EW, hmean, hGa]
    refine Finset.sum_congr rfl (fun rec _ => ?_)
    rw [hU]; rfl
  rw [hvar]
  refine le_trans (ustat_var_le μ C X hμ0 hμ1 hN) ?_
  have hmix : ∀ P ∈ C, ∀ P' ∈ C, ∑ r, mixW s r * (X P r * X P' r) =
      if P = P' then (3:ℝ)^(weight P) else 0 :=
    fun P hP P' hP' => mix_orth s P P' (hsupp P hP) (hsupp P' hP')
  have hB1 : ∑ r, μ r * (∑ P ∈ C, amean μ X P * X P r)^2 ≤
      ((2:ℝ)^k * (3:ℝ)^k) * candidateG σ C := by
    refine le_trans (compare1 μ (mixW s) _ hμ0 hμν _) ?_
    have e1 : ∑ r, mixW s r * (∑ P ∈ C, amean μ X P * X P r)^2 =
        ∑ P ∈ C, ∑ P' ∈ C, amean μ X P * amean μ X P' * ∑ r, mixW s r * (X P r * X P' r) := by
      have : ∀ r, mixW s r * (∑ P ∈ C, amean μ X P * X P r)^2 = ∑ P ∈ C, ∑ P' ∈ C,
          amean μ X P * amean μ X P' * (mixW s r * (X P r * X P' r)) := by
        intro r
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun P _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun P' _ => by ring)
      simp only [this, Finset.mul_sum]
      exact (swap3 C _).symm
    rw [e1]
    have e2 : ∑ P ∈ C, ∑ P' ∈ C, amean μ X P * amean μ X P' * ∑ r, mixW s r * (X P r * X P' r) =
        ∑ P ∈ C, (amean μ X P)^2 * (3:ℝ)^(weight P) := by
      refine Finset.sum_congr rfl (fun P hP => ?_)
      rw [Finset.sum_congr rfl (fun P' hP' => by rw [hmix P hP P' hP'])]
      simp only [mul_ite, mul_zero]
      rw [Finset.sum_ite_eq C P (fun P' => amean μ X P * amean μ X P' * 3 ^ weight P), if_pos hP]
      ring
    rw [e2, ← hGa, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun P hP => ?_)
    have h3 : (3:ℝ)^(weight P) ≤ (3:ℝ)^k := pow_le_pow_right₀ (by norm_num) (hwt P hP)
    have h2 : (0:ℝ) ≤ (2:ℝ)^k := by positivity
    have hsq : 0 ≤ (amean μ X P)^2 := sq_nonneg _
    calc (2:ℝ)^k * ((amean μ X P)^2 * 3^weight P) ≤ (2:ℝ)^k * ((amean μ X P)^2 * 3^k) := by
          apply mul_le_mul_of_nonneg_left _ h2
          exact mul_le_mul_of_nonneg_left h3 hsq
      _ = (2:ℝ)^k * (3:ℝ)^k * (amean μ X P)^2 := by ring
  have hB2 : ∑ P ∈ C, ∑ P' ∈ C, (∑ r, μ r * (X P r * X P' r))^2 ≤
      ((4:ℝ)^k * (9:ℝ)^k) * (C.card : ℝ) := by
    rw [double_moment C X μ]
    refine le_trans (compare2 μ (mixW s) _ hμ0 hμν _) ?_
    rw [← double_moment C X (mixW s)]
    have e2 : ∑ P ∈ C, ∑ P' ∈ C, (∑ r, mixW s r * (X P r * X P' r))^2 =
        ∑ P ∈ C, ((3:ℝ)^(weight P))^2 := by
      refine Finset.sum_congr rfl (fun P hP => ?_)
      rw [Finset.sum_congr rfl (fun P' hP' => by rw [hmix P hP P' hP'])]
      have : ∀ P', ((if P = P' then (3:ℝ)^(weight P) else 0))^2 =
          if P = P' then ((3:ℝ)^(weight P))^2 else 0 := by
        intro P'; split_ifs <;> simp
      simp only [this]
      rw [Finset.sum_ite_eq C P, if_pos hP]
    rw [e2, show ((2:ℝ)^k)^2 = (4:ℝ)^k by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun P hP => ?_)
    have h3 : (3:ℝ)^(weight P) ≤ (3:ℝ)^k := pow_le_pow_right₀ (by norm_num) (hwt P hP)
    have h9 : ((3:ℝ)^(weight P))^2 ≤ (9:ℝ)^k := by
      calc ((3:ℝ)^(weight P))^2 ≤ ((3:ℝ)^k)^2 := pow_le_pow_left₀ (by positivity) h3 2
        _ = (9:ℝ)^k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h4 : (0:ℝ) ≤ (4:ℝ)^k := by positivity
    calc (4:ℝ)^k * ((3:ℝ)^(weight P))^2 ≤ (4:ℝ)^k * (9:ℝ)^k :=
          mul_le_mul_of_nonneg_left h9 h4
      _ = (4:ℝ)^k * (9:ℝ)^k * ((1:ℕ):ℝ) := by simp
  have hG0 : 0 ≤ candidateG σ C := Finset.sum_nonneg (fun P _ => sq_nonneg _)
  have hGle : candidateG σ C ≤ (2:ℝ)^k - 1 := by
    have h1 : candidateG σ C ≤ marginalG σ := by
      rw [candidateG, marginalG]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro P hP
        rw [hC, candidateSet, Finset.mem_filter] at hP
        exact Finset.mem_erase.mpr ⟨hP.2.1, Finset.mem_univ _⟩
      · intro P _ _; exact sq_nonneg _
    rw [marginalG_eq σ hpsd.1 htr] at h1
    linarith
  have hC' : (C.card : ℝ) ≤ (16:ℝ)^k * (m:ℝ)^2 := by exact_mod_cast hcard
  have h6 : (6:ℝ)^k = (2:ℝ)^k * (3:ℝ)^k := by rw [← mul_pow]; norm_num
  have h36 : (6:ℝ)^(2*k) = (4:ℝ)^k * (9:ℝ)^k := by
    rw [← mul_pow, pow_mul]; norm_num
  have hfin := final_arith N hN ((2:ℝ)^k * (3:ℝ)^k) ((4:ℝ)^k * (9:ℝ)^k) (candidateG σ C)
    ((2:ℝ)^k - 1) (C.card : ℝ) ((16:ℝ)^k * (m:ℝ)^2) (by positivity) (by positivity) hGle
    (by positivity) hC'
  have h4N : (0:ℝ) ≤ 4 / (N:ℝ) := by positivity
  have h2D : (0:ℝ) ≤ 2 / ((N:ℝ) * ((N:ℝ) - 1)) := by
    have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
    apply div_nonneg (by norm_num); apply mul_nonneg <;> linarith
  have k1 := mul_le_mul_of_nonneg_left hB1 h4N
  have k2 := mul_le_mul_of_nonneg_left hB2 h2D
  rw [h6, h36]
  calc _ ≤ 4 / (N:ℝ) * (((2:ℝ)^k * (3:ℝ)^k) * candidateG σ C) +
        2 / ((N:ℝ) * ((N:ℝ) - 1)) * (((4:ℝ)^k * (9:ℝ)^k) * (C.card : ℝ)) := add_le_add k1 k2
    _ ≤ _ := hfin
    _ = _ := by ring
