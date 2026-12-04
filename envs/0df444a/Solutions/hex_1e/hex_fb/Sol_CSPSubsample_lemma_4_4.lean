-- Prove2me | solution 1 for CSPSubsample.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T20:39:29.823492+00:00
-- url     : https://prove2.me/submissions/ac383bde-9a1e-4929-a643-15a35fa4ce55

import Mathlib
import Definitions.hex_c4.hex_f2.Def_CSPSubsample_Instance
import Definitions.hex_04.hex_29.Def_CSPSubsample_probWR
import Definitions.hex_f5.hex_2d.Def_CSPSubsample_fPoly
import Definitions.hex_af.hex_41.Def_CSPSubsample_multinomialExp

open CSPSubsample

lemma csp43_desc_succ (c g : ℕ) :
    (c + 1).descFactorial g = c.descFactorial g + g * c.descFactorial (g - 1) := by
  cases g with
  | zero => simp
  | succ k =>
    rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ, Nat.add_sub_cancel]
    rcases Nat.lt_or_ge c k with h | h
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp
    · have : c + 1 = (c - k) + (k + 1) := by omega
      rw [this, add_mul]

lemma csp43_count_cons {N d : ℕ} (a : Fin d) (s : Fin N → Fin d) (j : Fin d) :
    countOf (Fin.cons a s : Fin (N + 1) → Fin d) j = countOf s j + if a = j then 1 else 0 := by
  unfold countOf
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  split_ifs <;> simp [add_comm]

lemma csp43_prod_step {d : ℕ} (c g : Fin d → ℕ) (a : Fin d) :
    ∏ j, (((c j + if a = j then 1 else 0).descFactorial (g j) : ℕ) : ℝ) =
      ∏ j, ((c j).descFactorial (g j) : ℝ) +
        (g a : ℝ) * ∏ j, ((c j).descFactorial (Function.update g a (g a - 1) j) : ℝ) := by
  rw [Fintype.prod_eq_mul_prod_compl a, Fintype.prod_eq_mul_prod_compl a,
    Fintype.prod_eq_mul_prod_compl a (fun j => ((c j).descFactorial _ : ℝ))]
  have hrest : ∀ j ∈ ({a}ᶜ : Finset (Fin d)),
      (((c j + if a = j then 1 else 0).descFactorial (g j) : ℕ) : ℝ) =
        ((c j).descFactorial (g j) : ℝ) := by
    intro j hj
    have : a ≠ j := fun h => by simp [h] at hj
    simp [this]
  have hrest' : ∀ j ∈ ({a}ᶜ : Finset (Fin d)),
      ((c j).descFactorial (Function.update g a (g a - 1) j) : ℝ) =
        ((c j).descFactorial (g j) : ℝ) := by
    intro j hj
    have : j ≠ a := fun h => by simp [h] at hj
    simp [Function.update_of_ne this]
  rw [Finset.prod_congr rfl hrest, Finset.prod_congr rfl hrest']
  simp only [↓reduceIte, Function.update_self]
  rw [csp43_desc_succ]
  push_cast
  ring

lemma csp43_key {d : ℕ} (y : Fin d → ℝ) (g : Fin d → ℕ) (a : Fin d) (N : ℕ) :
    y a * ((g a : ℝ) * ((N.descFactorial (∑ j, Function.update g a (g a - 1) j) : ℝ) *
        ∏ i, y i ^ Function.update g a (g a - 1) i)) =
      (g a : ℝ) * ((N.descFactorial (∑ j, g j - 1) : ℝ) * ∏ i, y i ^ g i) := by
  rcases Nat.eq_zero_or_pos (g a) with h | h
  · simp [h]
  have hs : ∑ j, Function.update g a (g a - 1) j = ∑ j, g j - 1 := by
    rw [Fintype.sum_eq_add_sum_compl a, Fintype.sum_eq_add_sum_compl a g, Function.update_self,
      Finset.sum_congr rfl (fun j hj => Function.update_of_ne
        (fun h' : j = a => by simp [h'] at hj) _ _)]
    omega
  have hp : y a * ∏ i, y i ^ Function.update g a (g a - 1) i = ∏ i, y i ^ g i := by
    rw [Fintype.prod_eq_mul_prod_compl a, Fintype.prod_eq_mul_prod_compl a (fun i => y i ^ g i),
      Function.update_self,
      Finset.prod_congr rfl (fun j hj => by
        rw [Function.update_of_ne (fun h' : j = a => by simp [h'] at hj)])]
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel h]
  rw [hs, ← hp]; ring

lemma csp43_main (d N : ℕ) (y : Fin d → ℝ) (hy1 : ∑ j, y j = 1) :
    ∀ g : Fin d → ℕ,
    multinomialExp d N y (fun c => ∏ j, ((c j).descFactorial (g j) : ℝ)) =
      (N.descFactorial (∑ j, g j) : ℝ) * ∏ i, y i ^ g i := by
  induction N with
  | zero =>
    intro g
    unfold multinomialExp
    rw [Fintype.sum_unique]
    have hc : ∀ s : Fin 0 → Fin d, ∀ j, countOf s j = 0 := fun s j => by simp [countOf]
    simp only [hc, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    by_cases h : ∀ j, g j = 0
    · simp [h]
    · push Not at h
      obtain ⟨j, hj⟩ := h
      have h1 : ∏ i, ((Nat.descFactorial 0 (g i) : ℕ) : ℝ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj
          simp [hk])
      have h2 : 0 < ∑ i, g i :=
        lt_of_lt_of_le (Nat.pos_of_ne_zero hj) (Finset.single_le_sum (by simp) (Finset.mem_univ j))
      rw [h1, Nat.descFactorial_eq_zero_iff_lt.mpr h2]; simp
  | succ N ih =>
    intro g
    unfold multinomialExp at ih ⊢
    rw [← (Fin.consEquiv fun _ : Fin (N + 1) => Fin d).sum_comp, Fintype.sum_prod_type]
    have hce : ∀ (a : Fin d) (s : Fin N → Fin d),
        (Fin.consEquiv fun _ : Fin (N + 1) => Fin d) (a, s) = Fin.cons a s := fun _ _ => rfl
    simp only [hce, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, csp43_count_cons,
      csp43_prod_step]
    have step : ∀ a : Fin d, ∑ s : Fin N → Fin d, (y a * ∏ t, y (s t)) *
        (∏ j, ((countOf s j).descFactorial (g j) : ℝ) + (g a : ℝ) *
          ∏ j, ((countOf s j).descFactorial (Function.update g a (g a - 1) j) : ℝ)) =
        y a * ((N.descFactorial (∑ j, g j) : ℝ) * ∏ i, y i ^ g i) +
          (g a : ℝ) * ((N.descFactorial (∑ j, g j - 1) : ℝ) * ∏ i, y i ^ g i) := by
      intro a
      rw [← csp43_key, ← ih g, ← ih (Function.update g a (g a - 1)), Finset.mul_sum,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    rw [Finset.sum_congr rfl fun a _ => step a, Finset.sum_add_distrib, ← Finset.sum_mul,
      hy1, ← Finset.sum_mul, ← Nat.cast_sum, csp43_desc_succ]
    push_cast; ring

lemma l44_ratio (N : ℕ) (hN : 1 ≤ N) :
    ∀ k : ℕ, 1 - (k : ℝ) ^ 2 / N ≤ (N.descFactorial k : ℝ) / (N : ℝ) ^ k := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, pow_succ (N : ℝ) k]
    rcases Nat.lt_or_ge k N with h | h
    · have hk : ((N - k : ℕ) : ℝ) = N - k := by rw [Nat.cast_sub h.le]
      push_cast [hk]
      have e : (((N : ℝ) - k) * N.descFactorial k) / ((N : ℝ) ^ k * N) =
          ((N.descFactorial k : ℝ) / (N : ℝ) ^ k) * (1 - k / N) := by
        field_simp
      rw [e]
      have hb0 : 0 ≤ 1 - (k : ℝ) / N := by
        rw [sub_nonneg, div_le_one hN0]; exact_mod_cast h.le
      have hb1 : 0 ≤ (k : ℝ) / N := by positivity
      have hk2 : ((k : ℝ) + 1) ^ 2 / N = (k : ℝ) ^ 2 / N + k / N + (k + 1) / N := by
        field_simp
      have hk3 : 0 ≤ ((k : ℝ) + 1) / N := by positivity
      have hk4 : 0 ≤ (k : ℝ) ^ 2 / N := by positivity
      nlinarith [mul_le_mul_of_nonneg_right ih hb0, mul_nonneg hk4 hb1]
    · rw [Nat.sub_eq_zero_of_le h]
      simp only [zero_mul, Nat.cast_zero, zero_div]
      rw [sub_nonpos, le_div_iff₀ hN0, one_mul]
      have : (N : ℝ) ≤ k := by exact_mod_cast h
      push_cast; nlinarith

lemma l44_Z {n q N : ℕ} (ϕ : Fin n → Fin q) (s : Fin N → Fin n) (i : Fin n) (a : Fin q) :
    Zemp ϕ s i a = (if ϕ i = a then (countOf s i : ℝ) else 0) / N := by
  unfold Zemp countOf
  split_ifs with h
  · congr 3; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h' => h'.1
    · intro h'; exact ⟨h', by rw [h', h]⟩
  · rw [Finset.filter_false_of_mem]; · simp
    intro t _ h'; exact h (h'.1 ▸ h'.2)

lemma l44_moment {n k N : ℕ} (hn : n ≠ 0) (w : Fin k ↪ Fin n) :
    expWR n N (fun s => ∏ j, (countOf s (w j) : ℝ)) = (N.descFactorial k : ℝ) / (n : ℝ) ^ k := by
  classical
  set S : Finset (Fin n) := Finset.univ.map w
  set g : Fin n → ℕ := fun i => if i ∈ S then 1 else 0
  have hy1 : ∑ _j : Fin n, (1 / (n : ℝ)) = 1 := by
    simp [Finset.card_univ]; field_simp
  have h := csp43_main n N (fun _ => 1 / (n : ℝ)) hy1 g
  have hprod : ∀ c : Fin n → ℕ, ∏ j, ((c j).descFactorial (g j) : ℝ) = ∏ j, (c (w j) : ℝ) := by
    intro c
    have e1 : ∀ i, ((c i).descFactorial (g i) : ℝ) = if i ∈ S then (c i : ℝ) else 1 := by
      intro i; simp only [g]; split_ifs <;> simp
    rw [Finset.prod_congr rfl (fun i _ => e1 i), Finset.prod_ite_mem, Finset.univ_inter,
      Finset.prod_map]
  have hg : ∑ j, g j = k := by
    simp only [g]; rw [Finset.sum_boole]; simp [S, Finset.card_image_of_injective _ w.injective]
  have hyp : ∏ i, (1 / (n : ℝ)) ^ g i = 1 / (n : ℝ) ^ k := by
    rw [Finset.prod_pow_eq_pow_sum, hg, one_div_pow]
  simp only [hprod, hg, hyp] at h
  unfold multinomialExp at h
  unfold expWR
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [← Finset.mul_sum] at h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have e : ↑(N.descFactorial k) / (n : ℝ) ^ k * (n : ℝ) ^ N =
      ((1 / (n : ℝ)) ^ N * ∑ s : Fin N → Fin n, ∏ j, (countOf s (w j) : ℝ)) * (n : ℝ) ^ N := by
    rw [h]; ring
  rw [div_eq_iff (by positivity), e, one_div_pow]
  field_simp

lemma l44_prod_ite {k : ℕ} (p : Fin k → Prop) [DecidablePred p] (x : Fin k → ℝ) (M : ℝ) :
    ∏ j, (if p j then x j else 0) / M =
      (∏ j, if p j then (1 : ℝ) else 0) * (∏ j, x j) / M ^ k := by
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem solution {n k q : ℕ} (I : Instance n k q) (ϕ : Fin n → Fin q) (N : ℕ) (hN1 : 1 ≤ N)
    (hNn : N ≤ n) :
    |expWR n N (fun s => fPoly I (Zemp ϕ s)) - fPoly I (xAlg ϕ)| ≤ (k : ℝ) ^ 2 / N := by
  classical
  have hn : n ≠ 0 := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  set c : (Fin k ↪ Fin n) → (Fin k → Fin q) → ℝ :=
    fun w a => I.P w a * ∏ j, (if ϕ (w j) = a j then (1 : ℝ) else 0) with hc
  have hfZ : ∀ s : Fin N → Fin n, fPoly I (Zemp ϕ s) =
      ∑ w, ∑ a, c w a * (∏ j, (countOf s (w j) : ℝ)) / (N : ℝ) ^ k := by
    intro s
    unfold fPoly Ptilde
    simp only [l44_Z, l44_prod_ite, Finset.mul_sum, Finset.sum_div, hc]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun a _ => ?_
    field_simp
  have hfx : fPoly I (xAlg ϕ) = ∑ w, ∑ a, c w a / (n : ℝ) ^ k := by
    unfold fPoly Ptilde xAlg
    have e : ∀ (w : Fin k ↪ Fin n) (a : Fin k → Fin q),
        ∏ j, (if ϕ (w j) = a j then 1 / (n : ℝ) else 0) =
          (∏ j, if ϕ (w j) = a j then (1 : ℝ) else 0) * (∏ _j : Fin k, (1 : ℝ)) / (n : ℝ) ^ k := by
      intro w a
      rw [← l44_prod_ite]
      simp only [div_eq_mul_inv, ite_mul, one_mul, zero_mul]
    simp only [e, Finset.mul_sum, Finset.sum_div, hc, Finset.prod_const_one]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun a _ => ?_
    field_simp
  have hm : ∀ w : Fin k ↪ Fin n, ∑ s : Fin N → Fin n, ∏ j, (countOf s (w j) : ℝ) =
      (N.descFactorial k : ℝ) / (n : ℝ) ^ k * (n : ℝ) ^ N := by
    intro w
    have := l44_moment (N := N) hn w
    unfold expWR at this
    rw [div_eq_iff (by positivity)] at this
    exact this
  have hE : expWR n N (fun s => fPoly I (Zemp ϕ s)) =
      (N.descFactorial k : ℝ) / (N : ℝ) ^ k * fPoly I (xAlg ϕ) := by
    unfold expWR
    simp only [hfZ]
    rw [Finset.sum_comm, hfx, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_div, ← Finset.mul_sum, hm]
    field_simp
  have hc0 : ∀ w a, 0 ≤ c w a := fun w a =>
    mul_nonneg (I.nonneg w a) (Finset.prod_nonneg fun j _ => by split_ifs <;> norm_num)
  have hcw : ∀ w, ∑ a, c w a ≤ 1 := by
    intro w
    rw [Finset.sum_eq_single_of_mem (fun j => ϕ (w j)) (Finset.mem_univ _)]
    · simp only [hc, ↓reduceIte, Finset.prod_const_one, mul_one]; exact I.le_one _ _
    · intro a _ ha
      have : ∃ j, ϕ (w j) ≠ a j := by
        by_contra h; push Not at h; exact ha (funext fun j => (h j).symm)
      obtain ⟨j, hj⟩ := this
      simp only [hc]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), mul_zero]
  have hf0 : 0 ≤ fPoly I (xAlg ϕ) := by
    rw [hfx]; exact Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun a _ =>
      div_nonneg (hc0 w a) (by positivity)
  have hf1 : fPoly I (xAlg ϕ) ≤ 1 := by
    rw [hfx]
    simp only [← Finset.sum_div]
    rw [div_le_one (by positivity)]
    calc ∑ w, ∑ a, c w a ≤ ∑ _w : Fin k ↪ Fin n, (1 : ℝ) := Finset.sum_le_sum fun w _ => hcw w
      _ = (n.descFactorial k : ℝ) := by simp [Fintype.card_embedding_eq]
      _ ≤ (n : ℝ) ^ k := by exact_mod_cast Nat.descFactorial_le_pow n k
  have hr1 : (N.descFactorial k : ℝ) / (N : ℝ) ^ k ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast Nat.descFactorial_le_pow N k
  have hr2 := l44_ratio N hN1 k
  rw [hE, abs_le]
  constructor <;> nlinarith
