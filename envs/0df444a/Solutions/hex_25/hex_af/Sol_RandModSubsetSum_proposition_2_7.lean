-- Prove2me | solution 1 for RandModSubsetSum.proposition_2_7
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T16:26:32.465952+00:00
-- url     : https://prove2.me/submissions/b2b13d1d-9234-42d4-92a3-49fe7e934dcc

import Mathlib
import Definitions.hex_54.hex_ab.Def_RandModSubsetSum_Types

open RandModSubsetSum Finset

/-- Number of occurrences of `a` in `x`. -/
def rms27cnt {α : Type} [DecidableEq α] {m : ℕ} (x : Fin m → α) (a : α) : ℕ :=
  (univ.filter (fun t : Fin m => x t = a)).card

lemma rms27_sum_cnt {α : Type} [Fintype α] [DecidableEq α] {m : ℕ} (x : Fin m → α) :
    ∑ a, rms27cnt x a = m := by
  unfold rms27cnt
  rw [← card_eq_sum_card_fiberwise (fun t _ => mem_univ (x t))]
  simp

lemma rms27_cnt_le {α : Type} [DecidableEq α] {m : ℕ} (x : Fin m → α) (a : α) :
    rms27cnt x a ≤ m :=
  (card_filter_le _ _).trans (by simp)

lemma rms27_word {α : Type} [Fintype α] [DecidableEq α] {m : ℕ} (c : α → ℕ) (x : Fin m → α) :
    ∏ t, c (x t) = ∏ a, c a ^ rms27cnt x a := by
  unfold rms27cnt
  rw [← prod_fiberwise univ x (fun t => c (x t))]
  refine prod_congr rfl fun a _ => ?_
  rw [prod_congr rfl (g := fun _ => c a) (fun t ht => by rw [(mem_filter.1 ht).2]), prod_const]

lemma rms27_cnt_perm {α : Type} [DecidableEq α] {m : ℕ} (x : Fin m → α) (g : Equiv.Perm (Fin m)) :
    rms27cnt (x ∘ g) = rms27cnt x := by
  funext b; unfold rms27cnt
  exact card_nbij' g g.symm (fun x hx => by simp_all) (fun x hx => by simp_all)
    (fun x _ => by simp) (fun x _ => by simp)

lemma rms27_orbit {α : Type} [DecidableEq α] {m : ℕ} (s t : Fin m → α)
    (h : rms27cnt t = rms27cnt s) : ∃ g : Equiv.Perm (Fin m), s ∘ g = t := by
  have e : ∀ b, {a // t a = b} ≃ {a // s a = b} := fun b =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact congrFun h b)
  refine ⟨Equiv.ofFiberEquiv e, funext fun a => ?_⟩
  exact Equiv.ofFiberEquiv_map e a

lemma rms27_card {α : Type} [Fintype α] [DecidableEq α] {m : ℕ} (s0 : Fin m → α) :
    (univ.filter (fun s : Fin m → α => rms27cnt s = rms27cnt s0)).card *
      ∏ b, (rms27cnt s0 b).factorial = m.factorial := by
  have hstab : (univ.filter (fun g : Equiv.Perm (Fin m) => s0 ∘ g = s0)).card =
      ∏ b, (rms27cnt s0 b).factorial := by
    rw [← Fintype.card_subtype, DomMulAct.stabilizer_card]
    refine prod_congr rfl fun b _ => ?_
    rw [Fintype.card_subtype]; rfl
  have htot : m.factorial = (univ : Finset (Equiv.Perm (Fin m))).card := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [htot, card_eq_sum_card_fiberwise (s := univ) (f := fun g : Equiv.Perm (Fin m) => s0 ∘ g)
    (t := univ.filter (fun s : Fin m → α => rms27cnt s = rms27cnt s0))
    (fun g _ => by simp [rms27_cnt_perm])]
  rw [← hstab, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨h, rfl⟩ := rms27_orbit s0 t (mem_filter.1 ht).2
  refine card_nbij' (fun g => g * h) (fun g => g * h⁻¹) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hg ⊢
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hg]
  · intro g hg
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hg ⊢
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hg, Function.comp_assoc]
    simp
  · intro g _; simp
  · intro g _; simp

lemma rms27_key (c k : ℕ) : c.factorial * c ^ k ≤ k.factorial * c ^ c := by
  rcases le_total k c with hkc | hck
  · have h2 : c.descFactorial (c - k) ≤ c ^ (c - k) := Nat.descFactorial_le_pow c (c - k)
    calc c.factorial * c ^ k = (c - (c - k)).factorial * c.descFactorial (c - k) * c ^ k := by
          rw [Nat.factorial_mul_descFactorial (Nat.sub_le c k)]
      _ ≤ k.factorial * c ^ (c - k) * c ^ k := by
          rw [Nat.sub_sub_self hkc]; gcongr
      _ = k.factorial * c ^ c := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hkc]
  · have h := Nat.factorial_mul_pow_sub_le_factorial hck
    calc c.factorial * c ^ k = c.factorial * c ^ (k - c) * c ^ c := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hck]
      _ ≤ k.factorial * c ^ c := by gcongr

/-- The true type maximises `|T(k)| ∏ c^k`. -/
lemma rms27_cmp {α : Type} [Fintype α] [DecidableEq α] {m : ℕ} (s1 s : Fin m → α) :
    (univ.filter (fun t : Fin m → α => rms27cnt t = rms27cnt s)).card *
        ∏ b, rms27cnt s1 b ^ rms27cnt s b ≤
      (univ.filter (fun t : Fin m → α => rms27cnt t = rms27cnt s1)).card *
        ∏ b, rms27cnt s1 b ^ rms27cnt s1 b := by
  set A := (univ.filter (fun t : Fin m → α => rms27cnt t = rms27cnt s)).card
  set C := (univ.filter (fun t : Fin m → α => rms27cnt t = rms27cnt s1)).card
  set c := rms27cnt s1
  set k := rms27cnt s
  have hA := rms27_card s
  have hC := rms27_card s1
  have hpos : 0 < (∏ b, (k b).factorial) * ∏ b, (c b).factorial :=
    Nat.mul_pos (prod_pos fun b _ => Nat.factorial_pos _) (prod_pos fun b _ => Nat.factorial_pos _)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc A * (∏ b, c b ^ k b) * ((∏ b, (k b).factorial) * ∏ b, (c b).factorial)
      = (A * ∏ b, (k b).factorial) * ∏ b, ((c b).factorial * c b ^ k b) := by
        rw [prod_mul_distrib]; ring
    _ = m.factorial * ∏ b, ((c b).factorial * c b ^ k b) := by rw [hA]
    _ ≤ m.factorial * ∏ b, ((k b).factorial * c b ^ c b) :=
        Nat.mul_le_mul_left _ (prod_le_prod' fun b _ => rms27_key _ _)
    _ = (C * ∏ b, (c b).factorial) * ∏ b, ((k b).factorial * c b ^ c b) := by rw [hC]
    _ = C * (∏ b, c b ^ c b) * ((∏ b, (k b).factorial) * ∏ b, (c b).factorial) := by
        rw [prod_mul_distrib]; ring

lemma rms27_total {α : Type} [Fintype α] [DecidableEq α] {m : ℕ} (c : α → ℕ) :
    ∑ x : Fin m → α, ∏ t, c (x t) = (∑ a, c a) ^ m := by
  rw [← Fintype.prod_sum (fun (_ : Fin m) a => c a)]
  simp

/-- At most `m^|α|` count vectors occur, for `m ≥ 2`. -/
lemma rms27_types_card {α : Type} [Fintype α] [DecidableEq α] {m : ℕ} (hm : 2 ≤ m) :
    (univ.image (fun x : Fin m → α => rms27cnt x)).card ≤ m ^ Fintype.card α := by
  have hm1 : 0 < m - 1 + 1 := by omega
  let f : (α → ℕ) → (α → Fin m) := fun v a => ⟨min (v a) (m - 1), by omega⟩
  calc _ ≤ (univ : Finset (α → Fin m)).card := by
        refine card_le_card_of_injOn f (fun _ _ => mem_univ _) ?_
        intro v hv w hw hvw
        simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at hv hw
        obtain ⟨x, rfl⟩ := hv
        obtain ⟨y, rfl⟩ := hw
        have hfe : ∀ a, min (rms27cnt x a) (m - 1) = min (rms27cnt y a) (m - 1) := fun a => by
          have := congrFun hvw a
          simp only [f, Fin.mk.injEq] at this
          exact this
        -- if one count is `m`, all other counts vanish
        have hsolo : ∀ (z : Fin m → α) (a : α), rms27cnt z a = m → ∀ b, b ≠ a → rms27cnt z b = 0 := by
          intro z a ha b hb
          have h2 : rms27cnt z a + rms27cnt z b ≤ ∑ a, rms27cnt z a := by
            rw [← sum_pair hb.symm]
            exact sum_le_sum_of_subset (subset_univ _)
          rw [rms27_sum_cnt] at h2
          omega
        have hmain : ∀ (z z' : Fin m → α),
            (∀ a, min (rms27cnt z a) (m - 1) = min (rms27cnt z' a) (m - 1)) →
            ∀ a, rms27cnt z a = m → rms27cnt z' a = m := by
          intro z z' hzz a ha
          by_contra hne
          have hle := rms27_cnt_le z' a
          have hza := hzz a
          have h1 : rms27cnt z' a = m - 1 := by omega
          have hrest : ∀ b, b ≠ a → rms27cnt z' b = 0 := by
            intro b hb
            have := hzz b
            rw [hsolo z a ha b hb] at this
            omega
          have hs := rms27_sum_cnt z'
          rw [← add_sum_erase _ _ (mem_univ a),
            sum_eq_zero (fun b hb => hrest b (ne_of_mem_erase hb))] at hs
          omega
        funext a
        by_cases hx : rms27cnt x a = m
        · rw [hx, hmain x y hfe a hx]
        by_cases hy : rms27cnt y a = m
        · rw [hy, hmain y x (fun b => (hfe b).symm) a hy]
        have := hfe a
        have := rms27_cnt_le x a
        have := rms27_cnt_le y a
        omega
    _ = m ^ Fintype.card α := by simp

/-- The three natural-number facts behind Proposition 2.7. -/
lemma rms27_nat {α : Type} [Fintype α] [DecidableEq α] {m : ℕ} (hm : 1 ≤ m) (s1 : Fin m → α) :
    let N := (univ.filter (fun t : Fin m → α => rms27cnt t = rms27cnt s1)).card
    let Q := ∏ b, rms27cnt s1 b ^ rms27cnt s1 b
    N * Q ≤ m ^ m ∧ m ^ m ≤ m ^ Fintype.card α * (N * Q) := by
  intro N Q
  set c := rms27cnt s1
  have htot : ∑ x : Fin m → α, ∏ t, c (x t) = m ^ m := by
    rw [rms27_total, rms27_sum_cnt]
  refine ⟨?_, ?_⟩
  · rw [← htot]
    calc N * Q = ∑ x ∈ univ.filter (fun t : Fin m → α => rms27cnt t = c), ∏ t, c (x t) := by
          rw [sum_congr rfl (g := fun _ => Q), sum_const, smul_eq_mul]
          intro x hx
          rw [rms27_word, (mem_filter.1 hx).2]
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  · rcases Nat.lt_or_ge m 2 with h1 | h2
    · have hm1 : m = 1 := by omega
      have hN : 0 < N := by
        have := rms27_card s1
        rcases Nat.eq_zero_or_pos N with h | h
        · simp only [N] at h; rw [h, zero_mul] at this
          exact absurd this.symm (Nat.factorial_ne_zero _)
        · exact h
      have hQ : 0 < Q := prod_pos fun b _ => by
        change 0 < c b ^ c b
        rcases Nat.eq_zero_or_pos (c b) with h | h
        · rw [h]; simp
        · exact pow_pos h _
      rw [hm1]; simp only [one_pow, one_mul]
      exact Nat.mul_pos hN hQ
    have hfib : ∑ v ∈ univ.image (fun x : Fin m → α => rms27cnt x),
        ∑ x ∈ univ.filter (fun x : Fin m → α => rms27cnt x = v), ∏ t, c (x t) =
          ∑ x : Fin m → α, ∏ t, c (x t) :=
      sum_fiberwise_of_maps_to (fun x _ => mem_image_of_mem _ (mem_univ x)) _
    rw [← htot, ← hfib]
    calc _ ≤ ∑ v ∈ univ.image (fun x : Fin m → α => rms27cnt x), N * Q := by
          refine sum_le_sum fun v hv => ?_
          obtain ⟨s, -, rfl⟩ := mem_image.1 hv
          rw [sum_congr rfl (g := fun _ => ∏ b, c b ^ rms27cnt s b), sum_const, smul_eq_mul]
          · exact rms27_cmp s1 s
          intro x hx
          rw [rms27_word, (mem_filter.1 hx).2]
      _ = _ := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (rms27_types_card h2)

lemma rms27_exists {α : Type} [Fintype α] [DecidableEq α] {m : ℕ} (c : α → ℕ)
    (hc : ∑ a, c a = m) : ∃ x : Fin m → α, rms27cnt x = c := by
  have hcard : Fintype.card (Σ a, Fin (c a)) = m := by simp [hc]
  let e : Fin m ≃ (Σ a, Fin (c a)) := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun t => (e t).1, funext fun a => ?_⟩
  unfold rms27cnt
  rw [← card_map e.toEmbedding]
  have : (univ.filter (fun t : Fin m => (e t).1 = a)).map e.toEmbedding =
      (univ : Finset (Fin (c a))).map ⟨Sigma.mk a, sigma_mk_injective⟩ := by
    ext ⟨b, i⟩
    simp only [mem_map, mem_filter, mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨t, ht, he⟩
      rw [he] at ht
      subst ht
      exact ⟨i, rfl⟩
    · rintro ⟨j, hj⟩
      exact ⟨e.symm ⟨b, i⟩, by rw [Equiv.apply_symm_apply]; exact (congrArg Sigma.fst hj).symm,
        by simp⟩
  rw [this, card_map, card_univ, Fintype.card_fin]

theorem solution {α : Type} [Fintype α] [DecidableEq α] (m : ℕ) (hm : 1 ≤ m)
    (P : α → ℝ) (hP : IsMType m P) :
    ((typeClass m P).card : ℝ) = (m.factorial : ℝ) / ∏ a, ((⌊(m : ℝ) * P a⌋₊).factorial : ℝ) ∧
    (m : ℝ) * entropy P - (Fintype.card α : ℝ) * Real.logb 2 m ≤
      Real.logb 2 ((typeClass m P).card : ℝ) ∧
    Real.logb 2 ((typeClass m P).card : ℝ) ≤ (m : ℝ) * entropy P := by
  obtain ⟨hP0, hP1, hPk⟩ := hP
  set c : α → ℕ := fun a => ⌊(m : ℝ) * P a⌋₊ with hcdef
  have hc : ∀ a, (m : ℝ) * P a = c a := fun a => by
    obtain ⟨k, hk⟩ := hPk a
    simp only [hcdef, hk, Nat.floor_natCast]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hcsum : ∑ a, c a = m := by
    have : ∑ a, (c a : ℝ) = m := by
      simp_rw [← hc]; rw [← mul_sum, hP1, mul_one]
    exact_mod_cast this
  obtain ⟨s1, hs1⟩ := rms27_exists c hcsum
  have hT : typeClass m P = univ.filter (fun t : Fin m → α => rms27cnt t = rms27cnt s1) := by
    ext x
    simp only [typeClass, mem_filter, mem_univ, true_and, hc, hs1, Nat.cast_inj, funext_iff]
    unfold rms27cnt
    constructor <;> intro h a <;> convert h a using 2 <;> ext <;> simp
  obtain ⟨hup, hlow⟩ := rms27_nat hm s1
  have hcard := rms27_card s1
  rw [hT]
  simp only [hs1] at hup hlow hcard ⊢
  set N := (univ.filter (fun t : Fin m → α => rms27cnt t = c)).card
  set Q := ∏ b, c b ^ c b
  have hfpos : (0 : ℝ) < ∏ a, ((c a).factorial : ℝ) := prod_pos fun a _ => by positivity
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, zero_mul] at hcard; exact absurd hcard.symm (Nat.factorial_ne_zero _)
    · exact h
  have hQpos : 0 < Q := prod_pos fun b _ => by
    rcases Nat.eq_zero_or_pos (c b) with h | h
    · rw [h]; simp
    · exact pow_pos h _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- `m H(P) log 2 = log m^m - log Q`
  have hE : (m : ℝ) * entropy P * Real.log 2 = Real.log ((m : ℝ) ^ m) - Real.log (Q : ℝ) := by
    have hQ : Real.log (Q : ℝ) = ∑ a, (c a : ℝ) * Real.log (c a) := by
      simp only [Q, Nat.cast_prod, Nat.cast_pow]
      rw [Real.log_prod (fun a _ => by
        rcases Nat.eq_zero_or_pos (c a) with h | h
        · rw [h]; simp
        · positivity)]
      exact sum_congr rfl fun a _ => Real.log_pow _ _
    have hm' : Real.log ((m : ℝ) ^ m) = ∑ a, (c a : ℝ) * Real.log m := by
      rw [Real.log_pow, ← sum_mul]; exact_mod_cast congrArg (fun k : ℕ => (k : ℝ) * Real.log m) hcsum.symm
    rw [hQ, hm', ← sum_sub_distrib]
    unfold entropy entropyOn
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    have hPa : P a = c a / m := by rw [← hc]; field_simp
    rw [hPa, Real.negMulLog]
    by_cases hca : c a = 0
    · simp [hca]
    have hcpos : (0 : ℝ) < c a := by exact_mod_cast Nat.pos_of_ne_zero hca
    rw [Real.log_div hcpos.ne' hmR.ne']
    field_simp
    ring
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQpos
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_div_iff hfpos.ne']
    exact_mod_cast hcard
  · unfold Real.logb
    have hrw : (m : ℝ) * entropy P - (Fintype.card α : ℝ) * (Real.log m / Real.log 2) =
        ((m : ℝ) * entropy P * Real.log 2 - (Fintype.card α : ℝ) * Real.log m) / Real.log 2 := by
      field_simp
    rw [hrw, div_le_div_iff_of_pos_right hlog2, hE]
    have : Real.log ((m : ℝ) ^ m) ≤ Real.log (((m : ℝ) ^ Fintype.card α) * (N * Q)) :=
      Real.log_le_log (by positivity) (by
        have h := (Nat.cast_le (α := ℝ)).mpr hlow; push_cast at h; exact h)
    rw [Real.log_mul (pow_pos hmR _).ne' (mul_pos hNR hQR).ne', Real.log_mul hNR.ne' hQR.ne',
      Real.log_pow, Real.log_pow] at this
    rw [Real.log_pow]
    linarith
  · unfold Real.logb
    rw [div_le_iff₀ hlog2, hE]
    have : Real.log ((N : ℝ) * Q) ≤ Real.log ((m : ℝ) ^ m) :=
      Real.log_le_log (mul_pos hNR hQR) (by
        have h := (Nat.cast_le (α := ℝ)).mpr hup; push_cast at h; exact h)
    rw [Real.log_mul hNR.ne' hQR.ne'] at this
    linarith
