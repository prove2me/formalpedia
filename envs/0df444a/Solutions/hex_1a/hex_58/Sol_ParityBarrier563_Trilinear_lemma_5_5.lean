-- Prove2me | solution 1 for ParityBarrier563.Trilinear.lemma_5_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:08:37.63527+00:00
-- url     : https://prove2.me/submissions/aa0e2df2-a6d4-44c9-ab53-8657ba5e1877

import Mathlib
import Definitions.hex_2d.hex_73.Def_ParityBarrier563_Trilinear_Correlation
import Definitions.hex_74.hex_12.Def_ParityBarrier563_Trilinear_TrilinearFunction
import Theorems.hex_df.hex_17.Thm_ParityBarrier563_Trilinear_lemma_5_3
import Theorems.hex_d9.hex_b0.Thm_ParityBarrier563_Trilinear_lemma_5_4
import Theorems.hex_8b.hex_5e.Thm_ParityBarrier563_Trilinear_corollary_4_3
import Theorems.hex_a5.hex_e6.Thm_ParityBarrier563_Trilinear_lemma_3_2
import Theorems.hex_41.hex_f0.Thm_ParityBarrier563_Trilinear_restrExpect_compose
import Theorems.hex_7d.hex_37.Thm_ParityBarrier563_Trilinear_corr_restrict_restrict

set_option autoImplicit false
open scoped Pointwise
open MeasureTheory

namespace ParityBarrier563.Trilinear.L55Aux
open ParityBarrier563.Trilinear

noncomputable def cw (p : ℝ) : Option Bool → ℝ
  | none => p
  | some _ => (1 - p) / 2

lemma rw_eq {V : Type} [Fintype V] (p : ℝ) (ρ : Restriction V) :
    restrictionWeight p ρ = ∏ v, cw p (ρ v) := by
  unfold restrictionWeight
  refine Finset.prod_congr rfl (fun v _ => ?_)
  cases ρ v <;> rfl

lemma cw_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (o : Option Bool) : 0 ≤ cw p o := by
  cases o <;> simp [cw] <;> linarith

lemma weight_nonneg {V : Type} [Fintype V] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : Restriction V) : 0 ≤ restrictionWeight p ρ := by
  rw [rw_eq]; exact Finset.prod_nonneg (fun v _ => cw_nonneg p hp0 hp1 _)

lemma restrExpect_prod {V : Type} [Fintype V] [DecidableEq V] (p : ℝ)
    (f : V → Option Bool → ℝ) :
    restrExpect p (fun ρ => ∏ v, f v (ρ v)) =
      ∏ v, (p * f v none + (1 - p) / 2 * f v (some false) + (1 - p) / 2 * f v (some true)) := by
  unfold restrExpect
  simp_rw [rw_eq, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (ι := V) (κ := fun _ => Option Bool) (fun v o => cw p o * f v o)]
  refine Finset.prod_congr rfl (fun v _ => ?_)
  simp [Fintype.sum_option, cw]
  ring

lemma restrExpect_one {V : Type} [Fintype V] [DecidableEq V] (p : ℝ) :
    restrExpect p (fun _ : Restriction V => (1 : ℝ)) = 1 := by
  have := restrExpect_prod (V := V) p (fun _ _ => 1)
  simp only [Finset.prod_const_one] at this
  rw [this]; refine Finset.prod_eq_one (fun v _ => ?_); ring

lemma restrExpect_mono {V : Type} [Fintype V] [DecidableEq V] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (G H : Restriction V → ℝ) (h : ∀ ρ, G ρ ≤ H ρ) : restrExpect p G ≤ restrExpect p H := by
  unfold restrExpect
  exact Finset.sum_le_sum (fun ρ _ => mul_le_mul_of_nonneg_left (h ρ) (weight_nonneg p hp0 hp1 ρ))

lemma restrExpect_add {V : Type} [Fintype V] [DecidableEq V] (p : ℝ)
    (G H : Restriction V → ℝ) :
    restrExpect p (fun ρ => G ρ + H ρ) = restrExpect p G + restrExpect p H := by
  unfold restrExpect; rw [← Finset.sum_add_distrib]; simp [mul_add]

lemma restrExpect_const_mul {V : Type} [Fintype V] [DecidableEq V] (p c : ℝ)
    (G : Restriction V → ℝ) :
    restrExpect p (fun ρ => c * G ρ) = c * restrExpect p G := by
  unfold restrExpect; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)

lemma restrExpect_sum {V : Type} [Fintype V] [DecidableEq V] (p : ℝ) {ι : Type} (s : Finset ι)
    (F : ι → Restriction V → ℝ) :
    restrExpect p (fun ρ => ∑ i ∈ s, F i ρ) = ∑ i ∈ s, restrExpect p (F i) := by
  unfold restrExpect; simp_rw [Finset.mul_sum]; exact Finset.sum_comm

lemma restrProb_eq {V : Type} [Fintype V] [DecidableEq V] (p : ℝ) (E : Restriction V → Prop) :
    restrProb p E = restrExpect p (fun ρ => by classical exact if E ρ then 1 else 0) := rfl

lemma restrProb_le {V : Type} [Fintype V] [DecidableEq V] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : Restriction V → Prop) (Y : Restriction V → ℝ) (hY : ∀ ρ, 0 ≤ Y ρ)
    (hE : ∀ ρ, E ρ → 1 ≤ Y ρ) : restrProb p E ≤ restrExpect p Y := by
  classical
  rw [restrProb_eq]
  apply restrExpect_mono p hp0 hp1
  intro ρ
  split_ifs with h
  · exact hE ρ h
  · exact hY ρ

lemma card_liveX {n : ℕ} (ρ : Restriction (SliceVar n)) :
    (liveX ρ).card = (Finset.univ.filter fun i : Fin n => ρ (Sum.inl i) = none).card := by
  unfold liveX; exact Finset.card_image_of_injective _ Fin.val_injective

lemma card_liveY {n : ℕ} (ρ : Restriction (SliceVar n)) :
    (liveY ρ).card = (Finset.univ.filter fun j : Fin n => ρ (Sum.inr j) = none).card := by
  unfold liveY; exact Finset.card_image_of_injective _ Fin.val_injective

lemma pow_card_liveX {n : ℕ} (ρ : Restriction (SliceVar n)) (l : ℝ) :
    l ^ (liveX ρ).card = ∏ v : SliceVar n,
      (match v with
        | Sum.inl _ => fun o : Option Bool => if o = none then l else 1
        | Sum.inr _ => fun _ => 1) (ρ v) := by
  rw [Fintype.prod_sum_type, card_liveX]
  simp only [Finset.prod_const_one, mul_one]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

lemma pow_card_liveY {n : ℕ} (ρ : Restriction (SliceVar n)) (l : ℝ) :
    l ^ (liveY ρ).card = ∏ v : SliceVar n,
      (match v with
        | Sum.inl _ => fun _ : Option Bool => (1 : ℝ)
        | Sum.inr _ => fun o => if o = none then l else 1) (ρ v) := by
  rw [Fintype.prod_sum_type, card_liveY]
  simp only [Finset.prod_const_one, one_mul]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

lemma mgf_liveX {n : ℕ} (p l : ℝ) :
    restrExpect p (fun ρ : Restriction (SliceVar n) => l ^ (liveX ρ).card) =
      (1 + p * (l - 1)) ^ n := by
  simp_rw [pow_card_liveX]
  rw [restrExpect_prod, Fintype.prod_sum_type]
  simp
  ring

lemma mgf_liveY {n : ℕ} (p l : ℝ) :
    restrExpect p (fun ρ : Restriction (SliceVar n) => l ^ (liveY ρ).card) =
      (1 + p * (l - 1)) ^ n := by
  simp_rw [pow_card_liveY]
  rw [restrExpect_prod, Fintype.prod_sum_type]
  simp
  ring

lemma liveY_subset {n : ℕ} (ρ : Restriction (SliceVar n)) : liveY ρ ⊆ Finset.range n := by
  intro x hx
  unfold liveY at hx
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
  exact Finset.mem_range.2 j.isLt

lemma liveY_eq_iff {n : ℕ} (ρ : Restriction (SliceVar n)) (T : Finset ℕ)
    (hT : T ⊆ Finset.range n) :
    liveY ρ = T ↔ ∀ j : Fin n, (ρ (Sum.inr j) = none ↔ j.val ∈ T) := by
  have hmem : ∀ j : Fin n, j.val ∈ liveY ρ ↔ ρ (Sum.inr j) = none := by
    intro j
    unfold liveY
    constructor
    · intro h
      obtain ⟨j', hj', hjj⟩ := Finset.mem_image.1 h
      have : j' = j := Fin.ext hjj
      subst this
      simpa using hj'
    · intro h
      exact Finset.mem_image.2 ⟨j, by simpa using h, rfl⟩
  constructor
  · rintro rfl j; exact (hmem j).symm
  · intro h
    ext x
    constructor
    · intro hx
      have hxn : x < n := Finset.mem_range.1 (liveY_subset ρ hx)
      have := (hmem ⟨x, hxn⟩).1 hx
      exact (h ⟨x, hxn⟩).1 this
    · intro hx
      have hxn : x < n := Finset.mem_range.1 (hT hx)
      exact (hmem ⟨x, hxn⟩).2 ((h ⟨x, hxn⟩).2 hx)

lemma card_filter_fin_mem {n : ℕ} (T : Finset ℕ) (hT : T ⊆ Finset.range n) :
    (Finset.univ.filter fun j : Fin n => j.val ∈ T).card = T.card := by
  have : (Finset.univ.filter fun j : Fin n => j.val ∈ T).image Fin.val = T := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hx
      exact ⟨⟨x, Finset.mem_range.1 (hT hx)⟩, hx, rfl⟩
  conv_rhs => rw [← this]
  rw [Finset.card_image_of_injective _ Fin.val_injective]

lemma marg_liveY {n : ℕ} (p : ℝ) (H : Finset ℕ → ℝ) :
    restrExpect p (fun ρ : Restriction (SliceVar n) => H (liveY ρ)) =
      ∑ T ∈ (Finset.range n).powerset, p ^ T.card * (1 - p) ^ (n - T.card) * H T := by
  classical
  let f : Finset ℕ → SliceVar n → Option Bool → ℝ := fun T v =>
    match v with
    | Sum.inl _ => fun _ => 1
    | Sum.inr j => fun o => if (o = none ↔ j.val ∈ T) then 1 else 0
  have hprod : ∀ (ρ : Restriction (SliceVar n)) (T : Finset ℕ), T ⊆ Finset.range n →
      (∏ v, f T v (ρ v)) = if liveY ρ = T then 1 else 0 := by
    intro ρ T hT
    rw [Fintype.prod_sum_type]
    simp only [f, Finset.prod_const_one, one_mul]
    rw [Finset.prod_boole]
    simp only [Finset.mem_univ, true_implies]
    exact if_congr (liveY_eq_iff ρ T hT).symm rfl rfl
  have h1 : ∀ ρ : Restriction (SliceVar n), H (liveY ρ) =
      ∑ T ∈ (Finset.range n).powerset, (∏ v, f T v (ρ v)) * H T := by
    intro ρ
    rw [Finset.sum_congr rfl (fun T hT => by rw [hprod ρ T (Finset.mem_powerset.1 hT)])]
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    rw [if_pos (Finset.mem_powerset.2 (liveY_subset ρ))]
  simp_rw [h1]
  rw [restrExpect_sum]
  refine Finset.sum_congr rfl (fun T hT => ?_)
  have hT' := Finset.mem_powerset.1 hT
  have e1 : restrExpect p (fun ρ : Restriction (SliceVar n) => (∏ v, f T v (ρ v)) * H T) =
      H T * restrExpect p (fun ρ : Restriction (SliceVar n) => ∏ v, f T v (ρ v)) := by
    rw [← restrExpect_const_mul]; congr 1; funext ρ; ring
  rw [e1, restrExpect_prod, Fintype.prod_sum_type]
  have e2 : ∀ j : Fin n, (p * f T (Sum.inr j) none + (1 - p) / 2 * f T (Sum.inr j) (some false) +
      (1 - p) / 2 * f T (Sum.inr j) (some true)) = if j.val ∈ T then p else 1 - p := by
    intro j
    by_cases hj : j.val ∈ T <;> simp [f, hj]
  simp_rw [e2]
  have e3 : ∀ i : Fin n, (p * f T (Sum.inl i) none + (1 - p) / 2 * f T (Sum.inl i) (some false) +
      (1 - p) / 2 * f T (Sum.inl i) (some true)) = 1 := by
    intro i; simp [f]; ring
  simp_rw [e3]
  rw [Finset.prod_const_one, one_mul, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
    card_filter_fin_mem T hT']
  have hc := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun j : Fin n => j.val ∈ T)
  rw [card_filter_fin_mem T hT', Finset.card_univ, Fintype.card_fin] at hc
  have : (Finset.univ.filter fun j : Fin n => ¬ j.val ∈ T).card = n - T.card := by omega
  rw [this]; ring

lemma tail_upper {V : Type} [Fintype V] [DecidableEq V] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (X : Restriction V → ℕ) (n : ℕ)
    (hX : ∀ l : ℝ, restrExpect p (fun ρ => l ^ X ρ) = (1 + p * (l - 1)) ^ n)
    (m : ℝ) (hm : p * n = m) (hm0 : 0 ≤ m) :
    restrProb p (fun ρ => 2 * m < X ρ) ≤ (2 : ℝ) ^ (-(m / 2)) := by
  have hY : restrProb p (fun ρ => 2 * m < X ρ) ≤
      restrExpect p (fun ρ => (2 : ℝ) ^ (-(2 * m)) * (2 : ℝ) ^ X ρ) := by
    apply restrProb_le p hp0 hp1
    · intro ρ; positivity
    · intro ρ h
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
      apply Real.one_le_rpow (by norm_num); linarith
  refine hY.trans ?_
  rw [restrExpect_const_mul, hX]
  have h1 : (1 + p * (2 - 1)) ^ n ≤ Real.exp m := by
    rw [← hm]
    calc (1 + p * (2 - 1)) ^ n ≤ (Real.exp p) ^ n := by
          apply pow_le_pow_left₀ (by nlinarith)
          have := Real.add_one_le_exp p; linarith
      _ = Real.exp (p * n) := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : (2 : ℝ) ^ (-(2 * m)) * Real.exp m ≤ (2 : ℝ) ^ (-(m / 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
    apply Real.exp_le_exp.2
    have := Real.log_two_gt_d9
    nlinarith
  calc (2 : ℝ) ^ (-(2 * m)) * (1 + p * (2 - 1)) ^ n ≤ (2 : ℝ) ^ (-(2 * m)) * Real.exp m :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ _ := h2

lemma tail_lower {V : Type} [Fintype V] [DecidableEq V] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (X : Restriction V → ℕ) (n : ℕ)
    (hX : ∀ l : ℝ, restrExpect p (fun ρ => l ^ X ρ) = (1 + p * (l - 1)) ^ n)
    (m : ℝ) (hm : p * n = m) (hm0 : 0 ≤ m) :
    restrProb p (fun ρ => (X ρ : ℝ) < m / 2) ≤ (2 : ℝ) ^ (-(m / 8)) := by
  have hY : restrProb p (fun ρ => (X ρ : ℝ) < m / 2) ≤
      restrExpect p (fun ρ => (2 : ℝ) ^ (m / 2) * (1 / 2 : ℝ) ^ X ρ) := by
    apply restrProb_le p hp0 hp1
    · intro ρ; positivity
    · intro ρ h
      rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num),
        ← Real.rpow_add (by norm_num)]
      apply Real.one_le_rpow (by norm_num); linarith
  refine hY.trans ?_
  rw [restrExpect_const_mul, hX]
  have h1 : (1 + p * (1 / 2 - 1)) ^ n ≤ Real.exp (-(m / 2)) := by
    rw [← hm]
    calc (1 + p * (1 / 2 - 1)) ^ n ≤ (Real.exp (-(p / 2))) ^ n := by
          apply pow_le_pow_left₀ (by nlinarith)
          have := Real.add_one_le_exp (-(p / 2)); linarith
      _ = Real.exp (-(p * n / 2)) := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : (2 : ℝ) ^ (m / 2) * Real.exp (-(m / 2)) ≤ (2 : ℝ) ^ (-(m / 8)) := by
    rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
    apply Real.exp_le_exp.2
    have := Real.log_two_lt_d9
    nlinarith
  calc (2 : ℝ) ^ (m / 2) * (1 + p * (1 / 2 - 1)) ^ n ≤ (2 : ℝ) ^ (m / 2) * Real.exp (-(m / 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ _ := h2

end ParityBarrier563.Trilinear.L55Aux

namespace ParityBarrier563.Trilinear.L55Aux
open ParityBarrier563.Trilinear

lemma avg_mono {W : Type} [Fintype W] [DecidableEq W] (f g : RealFn W) (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g := by
  unfold avg
  apply div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (by positivity)

lemma avg_div {W : Type} [Fintype W] [DecidableEq W] (f : RealFn W) (c : ℝ) :
    avg (fun x => f x / c) = avg f / c := by
  unfold avg; rw [← Finset.sum_div]; ring

lemma prob_eq {N : ℕ} (S : Set (Fin N → Bool)) :
    ((PMF.uniformOfFintype (Fin N → Bool)).toMeasure).real S =
      avg (fun a => by classical exact if a ∈ S then (1 : ℝ) else 0) := by
  classical
  rw [measureReal_def, PMF.toMeasure_uniformOfFintype_apply S (Set.toFinite S).measurableSet]
  unfold avg
  rw [ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast]
  congr 1
  rw [Fintype.card_subtype, Finset.card_filter]
  push_cast
  rfl

lemma sgn_mem {W : Type} (F : BoolFn W) (x : W → Bool) : sgn F x ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold sgn ind; split_ifs <;> norm_num

lemma nice_bound (n b u : ℕ) (m : ℝ) (ρ : Restriction (SliceVar n))
    (hb : 1 ≤ b) (hu : 2 ≤ u) (hev : Even u) (hm1 : 1 ≤ m)
    (hTx1 : m / 2 ≤ (liveX ρ).card) (hTy1 : m / 2 ≤ (liveY ρ).card)
    (hV : (Fintype.card (Live ρ) : ℝ) ≤ 4 * m)
    (h2u : (2 * u : ℝ) ≤ m / 2)
    (hTy : ∀ A ∈ (Finset.range n).powerset, A.card ≤ u →
      (A.card : ℝ) * (liveY ρ).card / 2 ≤ ((A + liveY ρ).card : ℝ))
    (hdec : HasClosureDecomp b (Live ρ) ((2 : ℝ) ^ ((Fintype.card (Live ρ) : ℝ) / 128))
      (m ^ ((1 : ℝ) / 8)))
    (hnum : (4 * m + 1) * m ^ ((1 : ℝ) / 8) + (1 - u * m / 16) ≤ -m)
    (E : (Fin (2 * n - 1) → Bool) → Prop) [DecidablePred E]
    (hE : ∀ a, E a → ¬ corr b (restrict ρ (sgn (slice n a))) ≤ (2 : ℝ) ^ (-(m / 32))) :
    avg (fun a : Fin (2 * n - 1) → Bool => if E a then (1 : ℝ) else 0) ≤ (2 : ℝ) ^ (-m) := by
  classical
  set μ : Measure (Fin (2 * n - 1) → Bool) := (PMF.uniformOfFintype (Fin (2 * n - 1) → Bool)).toMeasure
  set ψ : (Fin (2 * n - 1) → Bool) → RealFn (Live ρ) := fun a => restrict ρ (sgn (slice n a))
  set L : ℝ := m ^ ((1 : ℝ) / 8)
  have hL : 1 ≤ L := Real.one_le_rpow hm1 (by norm_num)
  set ε0 : ℝ := (2 : ℝ) ^ (-(m / 16))
  set δ0 : ℝ := (2 : ℝ) ^ (1 - u * m / 16)
  have hε0 : 0 < ε0 := by positivity
  have hδ0 : 0 < δ0 := by positivity
  have hψm : ∀ x, Measurable fun ω => ψ ω x := fun x => measurable_of_countable _
  have hψ : ∀ ω x, ψ ω x ∈ Set.Icc (-1 : ℝ) 1 := fun ω x => sgn_mem _ _
  have hTxN : 2 * u ≤ (liveX ρ).card := by
    have : ((2 * u : ℕ) : ℝ) ≤ (liveX ρ).card := by push_cast; linarith
    exact_mod_cast this
  have hJ : ∀ J : BoolFn (Live ρ),
      μ.real {ω | ε0 < |avg (fun x => ψ ω x * ind J x)|} ≤ δ0 := by
    intro J
    rw [prob_eq]
    have hJm : ∀ z, ind J z ∈ Set.Icc (-1 : ℝ) 1 := by
      intro z; unfold ind; split_ifs <;> norm_num
    have h54 := lemma_5_4 n u ρ (ind J) hu hev hTxN hTy hJm
    have hεu : (0 : ℝ) < ε0 ^ u := by positivity
    have step1 : avg (fun a => if a ∈ {ω | ε0 < |avg (fun x => ψ ω x * ind J x)|} then (1 : ℝ) else 0)
        ≤ avg (fun a => (avg (fun z => restrict ρ (sgn (slice n a)) z * ind J z)) ^ u / ε0 ^ u) := by
      apply avg_mono
      intro a
      split_ifs with h
      · rw [le_div_iff₀ hεu, one_mul]
        simp only [Set.mem_ofPred_eq] at h
        exact (pow_le_pow_left₀ hε0.le h.le u).trans_eq (hev.pow_abs _)
      · apply div_nonneg _ hεu.le
        exact hev.pow_nonneg _
    refine step1.trans ?_
    rw [avg_div]
    rw [div_le_iff₀ hεu]
    refine h54.trans ?_
    have e1 : (2 : ℝ) ^ (-((u : ℝ) * (liveX ρ).card / 4)) ≤ (2 : ℝ) ^ (-((u : ℝ) * m / 8)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have : (u : ℝ) * (m / 2) ≤ u * (liveX ρ).card := mul_le_mul_of_nonneg_left hTx1 (by positivity)
      linarith
    have e2 : (2 : ℝ) ^ (-((u : ℝ) * (liveY ρ).card / 4)) ≤ (2 : ℝ) ^ (-((u : ℝ) * m / 8)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have : (u : ℝ) * (m / 2) ≤ u * (liveY ρ).card := mul_le_mul_of_nonneg_left hTy1 (by positivity)
      linarith
    have e3 : δ0 * ε0 ^ u = (2 : ℝ) ^ (-((u : ℝ) * m / 8)) + (2 : ℝ) ^ (-((u : ℝ) * m / 8)) := by
      simp only [δ0, ε0]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      rw [← two_mul, show (2 : ℝ) * (2 : ℝ) ^ (-((u : ℝ) * m / 8)) =
        (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-((u : ℝ) * m / 8)) by rw [Real.rpow_one],
        ← Real.rpow_add (by norm_num)]
      congr 1; ring
    rw [e3]; linarith
  have hdec' : HasClosureDecomp b (Live ρ) ((2 : ℝ) ^ ((1 / 128 : ℝ) * Fintype.card (Live ρ))) L := by
    have : (1 / 128 : ℝ) * Fintype.card (Live ρ) = (Fintype.card (Live ρ) : ℝ) / 128 := by ring
    rw [this]; exact hdec
  have hcor := corollary_4_3 (Live ρ) b (1 / 128) L hb (by norm_num) (by norm_num) hL hdec' μ ψ hψm hψ
    ε0 δ0 hε0 hδ0 hJ
  have hthr : (2 : ℝ) ^ ((1 / 128 : ℝ) * Fintype.card (Live ρ)) * ε0 ≤ (2 : ℝ) ^ (-(m / 32)) := by
    simp only [ε0]
    rw [← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  have step : avg (fun a : Fin (2 * n - 1) → Bool => if E a then (1 : ℝ) else 0) ≤
      μ.real {ω | ¬ corr b (ψ ω) ≤ (2 : ℝ) ^ ((1 / 128 : ℝ) * Fintype.card (Live ρ)) * ε0} := by
    rw [prob_eq]
    apply avg_mono
    intro a
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso; apply h2
      simp only [Set.mem_ofPred_eq]
      intro hc; exact hE a h1 (hc.trans hthr)
    · norm_num
    · exact le_rfl
  refine step.trans (hcor.trans ?_)
  simp only [δ0]
  rw [← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have : ((Fintype.card (Live ρ) : ℝ) + 1) * L ≤ (4 * m + 1) * L :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith

end ParityBarrier563.Trilinear.L55Aux
namespace ParityBarrier563.Trilinear.L55Aux
open ParityBarrier563.Trilinear

noncomputable def indP (P : Prop) : ℝ := @ite ℝ P (Classical.propDecidable P) 1 0

lemma indP_pos {P : Prop} (h : P) : indP P = 1 := by unfold indP; rw [if_pos h]
lemma indP_neg {P : Prop} (h : ¬ P) : indP P = 0 := by unfold indP; rw [if_neg h]
lemma indP_nonneg (P : Prop) : 0 ≤ indP P := by unfold indP; split_ifs <;> norm_num

lemma restrProb_eq' {V : Type} [Fintype V] [DecidableEq V] (p : ℝ) (E : Restriction V → Prop) :
    restrProb p E = restrExpect p (fun ρ => indP (E ρ)) := rfl

lemma card_live {n : ℕ} (ρ : Restriction (SliceVar n)) :
    (Fintype.card (Live ρ) : ℝ) = (liveX ρ).card + (liveY ρ).card := by
  classical
  rw [card_liveX, card_liveY, Fintype.card_subtype, Finset.card_filter, Finset.card_filter,
    Finset.card_filter, Fintype.sum_sum_type]
  push_cast; ring

lemma avg_ind_le_one {W : Type} [Fintype W] [DecidableEq W] (E : (W → Bool) → Prop)
    [DecidablePred E] : avg (fun a => if E a then (1 : ℝ) else 0) ≤ 1 := by
  have h : avg (fun _ : W → Bool => (1 : ℝ)) = 1 := by
    unfold avg; simp
  calc avg (fun a => if E a then (1 : ℝ) else 0) ≤ avg (fun _ : W → Bool => (1 : ℝ)) :=
        avg_mono _ _ (fun a => by split_ifs <;> norm_num)
    _ = 1 := h

lemma avg_ind_nonneg {W : Type} [Fintype W] [DecidableEq W] (E : (W → Bool) → Prop)
    [DecidablePred E] : 0 ≤ avg (fun a => if E a then (1 : ℝ) else 0) := by
  unfold avg
  apply div_nonneg (Finset.sum_nonneg (fun a _ => by split_ifs <;> norm_num)) (by positivity)

lemma core (n k b u : ℕ) (q m c3 : ℝ)
    (hb : 1 ≤ b) (hbk : b ≤ k) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hm : m = q * ((b : ℝ) / (64 * k)) * n) (hm1 : 1 ≤ m)
    (hu : 2 ≤ u) (hev : Even u) (h2u : (2 * u : ℝ) ≤ m / 2)
    (hnum : (4 * m + 1) * m ^ ((1 : ℝ) / 8) + (1 - u * m / 16) ≤ -m)
    (hdec : ∀ (V : Type) [Fintype V] [DecidableEq V], (Fintype.card V : ℝ) ≤ 4 * m →
        HasClosureDecomp b V ((2 : ℝ) ^ ((Fintype.card V : ℝ) / 128)) (m ^ ((1 : ℝ) / 8)))
    (h53 : (∑ T ∈ (Finset.range n).powerset,
        (q * ((b : ℝ) / (64 * k))) ^ T.card * (1 - q * ((b : ℝ) / (64 * k))) ^ (n - T.card) *
          (if ∃ A ∈ (Finset.range n).powerset, A.card ≤ u ∧
              ((A + T).card : ℝ) < (A.card : ℝ) * ((T.card : ℝ) - q * ((b : ℝ) / (64 * k)) * n / 4)
            then (1 : ℝ) else 0)) ≤ (2 : ℝ) ^ (-(c3 * m))) :
    ∃ a : Fin (2 * n - 1) → Bool,
      restrExpect q (fun φ : Restriction (SliceVar n) => corr k (restrict φ (sgn (slice n a)))) ≤
        (2 : ℝ) ^ (-(m / 32)) + (((2 : ℝ) ^ (-(m / 8)) + (2 : ℝ) ^ (-(m / 2)) +
          (2 : ℝ) ^ (-(m / 8)) + (2 : ℝ) ^ (-(m / 2)) + (2 : ℝ) ^ (-(c3 * m))) + (2 : ℝ) ^ (-m)) := by
  classical
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hb.trans hbk
  set p : ℝ := (b : ℝ) / (64 * k) with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one (by positivity)]
    have : (b : ℝ) ≤ k := by exact_mod_cast hbk
    linarith
  set r : ℝ := q * p with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by
    calc r = q * p := rfl
      _ ≤ 1 * 1 := mul_le_mul hq1 hp1 hp0 (by norm_num)
      _ = 1 := by norm_num
  have hrn : r * n = m := by rw [hm]
  set ε : ℝ := (2 : ℝ) ^ (-(m / 32)) with hεdef
  have hε : 0 ≤ ε := by positivity
  let g : (Fin (2 * n - 1) → Bool) → RealFn (SliceVar n) := fun a => sgn (slice n a)
  let δ : (Fin (2 * n - 1) → Bool) → ℝ := fun a =>
    restrProb r (fun ρ₀ : Restriction (SliceVar n) => ¬ corr b (restrict ρ₀ (g a)) ≤ ε)
  have hw1 : ∑ φ : Restriction (SliceVar n), restrictionWeight q φ = 1 := by
    have := restrExpect_one (V := SliceVar n) q
    unfold restrExpect at this; simpa using this
  have claim1 : ∀ a, restrExpect q (fun φ : Restriction (SliceVar n) => corr k (restrict φ (g a))) ≤
      ε + δ a := by
    intro a
    have e : ∀ φ : Restriction (SliceVar n),
        restrProb p (fun ρ : Restriction (Live φ) => ¬ corr b (restrict ρ (restrict φ (g a))) ≤ ε) =
        restrExpect p (fun ρ : Restriction (Live φ) =>
          (fun ρ₀ : Restriction (SliceVar n) =>
            if ¬ corr b (restrict ρ₀ (g a)) ≤ ε then (1 : ℝ) else 0) (compose φ ρ)) := by
      intro φ
      rw [restrProb_eq]
      unfold restrExpect
      refine Finset.sum_congr rfl (fun ρ _ => ?_)
      congr 1
      simp only [corr_restrict_restrict]
    have hfail : ∑ φ, restrictionWeight q φ * restrProb p
        (fun ρ : Restriction (Live φ) => ¬ corr b (restrict ρ (restrict φ (g a))) ≤ ε) = δ a := by
      rw [Finset.sum_congr rfl (fun φ _ => by rw [e φ])]
      show restrExpect q (fun φ => restrExpect p (fun ρ : Restriction (Live φ) =>
          (fun ρ₀ : Restriction (SliceVar n) =>
            if ¬ corr b (restrict ρ₀ (g a)) ≤ ε then (1 : ℝ) else 0) (compose φ ρ))) = δ a
      refine (restrExpect_compose (SliceVar n) q p (fun ρ₀ : Restriction (SliceVar n) =>
            if ¬ corr b (restrict ρ₀ (g a)) ≤ ε then (1 : ℝ) else 0)).trans ?_
      simp only [δ, restrProb_eq]
      unfold restrExpect
      refine Finset.sum_congr rfl (fun ρ _ => ?_)
      congr 1
      dsimp only
      by_cases h : ¬ corr b (restrict ρ (g a)) ≤ ε
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]
    exact lemma_3_2 (SliceVar n) k b (g a) (restrictionWeight q) ε (δ a) hb hbk
      (fun x => sgn_mem _ _) (fun φ => weight_nonneg q hq0.le hq1 φ) hw1 hε hfail.le

  have claim2 : avg δ = restrExpect r (fun ρ₀ : Restriction (SliceVar n) =>
      avg (fun a => if ¬ corr b (restrict ρ₀ (g a)) ≤ ε then (1 : ℝ) else 0)) := by
    simp only [δ, restrProb_eq]
    unfold avg restrExpect
    beta_reduce
    simp_rw [Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ρ _ => Finset.sum_congr rfl (fun a _ => ?_))
    ring_nf

  let sbad : Finset ℕ → Prop := fun T => ∃ A ∈ (Finset.range n).powerset, A.card ≤ u ∧
      ((A + T).card : ℝ) < (A.card : ℝ) * ((T.card : ℝ) - r * n / 4)
  obtain ⟨bad, hbad_def⟩ : ∃ bad : Restriction (SliceVar n) → Prop, bad = fun ρ₀ =>
    ((liveX ρ₀).card : ℝ) < m / 2 ∨ 2 * m < (liveX ρ₀).card ∨
      ((liveY ρ₀).card : ℝ) < m / 2 ∨ 2 * m < (liveY ρ₀).card ∨ sbad (liveY ρ₀) := ⟨_, rfl⟩
  have claim3 : ∀ ρ₀ : Restriction (SliceVar n),
      avg (fun a => if ¬ corr b (restrict ρ₀ (g a)) ≤ ε then (1 : ℝ) else 0) ≤
        indP (bad ρ₀) + (2 : ℝ) ^ (-m) := by
    intro ρ₀
    by_cases hbad : bad ρ₀
    · rw [indP_pos hbad]
      have := avg_ind_le_one (W := Fin (2 * n - 1))
        (fun a => ¬ corr b (restrict ρ₀ (g a)) ≤ ε)
      have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-m) := by positivity
      linarith
    · rw [indP_neg hbad, zero_add]
      rw [hbad_def] at hbad
      simp only [not_or, not_lt] at hbad
      obtain ⟨hx1, hx2, hy1, hy2, hs⟩ := hbad
      have hV : (Fintype.card (Live ρ₀) : ℝ) ≤ 4 * m := by rw [card_live]; linarith
      have hTy : ∀ A ∈ (Finset.range n).powerset, A.card ≤ u →
          (A.card : ℝ) * (liveY ρ₀).card / 2 ≤ ((A + liveY ρ₀).card : ℝ) := by
        intro A hA hAu
        have h1 : ¬ ((A + liveY ρ₀).card : ℝ) < (A.card : ℝ) * (((liveY ρ₀).card : ℝ) - r * n / 4) :=
          fun h => hs ⟨A, hA, hAu, h⟩
        push Not at h1
        rw [hrn] at h1
        have h2 : (A.card : ℝ) * (liveY ρ₀).card / 2 ≤ (A.card : ℝ) * (((liveY ρ₀).card : ℝ) - m / 4) := by
          have : (0 : ℝ) ≤ A.card := by positivity
          nlinarith
        linarith
      exact nice_bound n b u m ρ₀ hb hu hev hm1 hx1 hy1 hV h2u hTy (hdec (Live ρ₀) hV) hnum _
        (fun a h => h)
  have claim4 : restrProb r bad ≤ (2 : ℝ) ^ (-(m / 8)) + (2 : ℝ) ^ (-(m / 2)) +
      (2 : ℝ) ^ (-(m / 8)) + (2 : ℝ) ^ (-(m / 2)) + (2 : ℝ) ^ (-(c3 * m)) := by
    have hm0 : 0 ≤ m := by linarith
    have t1 := tail_lower r hr0 hr1 (fun ρ : Restriction (SliceVar n) => (liveX ρ).card) n
      (fun l => mgf_liveX r l) m hrn hm0
    have t2 := tail_upper r hr0 hr1 (fun ρ : Restriction (SliceVar n) => (liveX ρ).card) n
      (fun l => mgf_liveX r l) m hrn hm0
    have t3 := tail_lower r hr0 hr1 (fun ρ : Restriction (SliceVar n) => (liveY ρ).card) n
      (fun l => mgf_liveY r l) m hrn hm0
    have t4 := tail_upper r hr0 hr1 (fun ρ : Restriction (SliceVar n) => (liveY ρ).card) n
      (fun l => mgf_liveY r l) m hrn hm0
    have t5 : restrProb r (fun ρ : Restriction (SliceVar n) => sbad (liveY ρ)) ≤ (2 : ℝ) ^ (-(c3 * m)) := by
      rw [restrProb_eq]
      have := marg_liveY (n := n) r (fun T => if sbad T then (1 : ℝ) else 0)
      refine le_trans (le_of_eq ?_) h53
      convert this using 4
    rw [restrProb_eq'] at t1 t2 t3 t4 t5 ⊢
    have hpt : ∀ ρ : Restriction (SliceVar n), indP (bad ρ) ≤
        indP (((liveX ρ).card : ℝ) < m / 2) + indP (2 * m < ((liveX ρ).card : ℝ)) +
        indP (((liveY ρ).card : ℝ) < m / 2) + indP (2 * m < ((liveY ρ).card : ℝ)) +
        indP (sbad (liveY ρ)) := by
      intro ρ
      have a1 := indP_nonneg (((liveX ρ).card : ℝ) < m / 2)
      have a2 := indP_nonneg (2 * m < ((liveX ρ).card : ℝ))
      have a3 := indP_nonneg (((liveY ρ).card : ℝ) < m / 2)
      have a4 := indP_nonneg (2 * m < ((liveY ρ).card : ℝ))
      have a5 := indP_nonneg (sbad (liveY ρ))
      by_cases hb' : bad ρ
      · rw [indP_pos hb']
        rw [hbad_def] at hb'
        rcases hb' with h | h | h | h | h
        · rw [indP_pos h]; linarith
        · rw [indP_pos h]; linarith
        · rw [indP_pos h]; linarith
        · rw [indP_pos h]; linarith
        · rw [indP_pos h]; linarith
      · rw [indP_neg hb']; linarith
    refine le_trans (restrExpect_mono r hr0 hr1 _ _ hpt) ?_
    rw [restrExpect_add, restrExpect_add, restrExpect_add, restrExpect_add]
    linarith

  have hcard : (0 : ℝ) < Fintype.card (Fin (2 * n - 1) → Bool) := by positivity
  obtain ⟨a, -, ha⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) (f := δ)
    (g := fun _ => avg δ) Finset.univ_nonempty (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      unfold avg
      rw [mul_div_cancel₀ _ hcard.ne'])
  refine ⟨a, (claim1 a).trans ?_⟩
  have h5 : avg δ ≤ restrProb r bad + (2 : ℝ) ^ (-m) := by
    rw [claim2]
    calc restrExpect r (fun ρ₀ : Restriction (SliceVar n) =>
          avg (fun a => if ¬ corr b (restrict ρ₀ (g a)) ≤ ε then (1 : ℝ) else 0))
        ≤ restrExpect r (fun ρ₀ => indP (bad ρ₀) + (2 : ℝ) ^ (-m)) :=
          restrExpect_mono r hr0 hr1 _ _ claim3
      _ = restrProb r bad + (2 : ℝ) ^ (-m) := by
          rw [restrExpect_add, restrProb_eq']
          have hc : restrExpect r (fun _ : Restriction (SliceVar n) => (2 : ℝ) ^ (-m)) = (2 : ℝ) ^ (-m) := by
            have := restrExpect_const_mul r ((2 : ℝ) ^ (-m)) (fun _ : Restriction (SliceVar n) => (1 : ℝ))
            simp only [mul_one] at this
            rw [this, restrExpect_one, mul_one]
          rw [hc]
  have : δ a ≤ restrProb r bad + (2 : ℝ) ^ (-m) := ha.trans h5
  linarith

end ParityBarrier563.Trilinear.L55Aux

namespace ParityBarrier563.Trilinear.L55Aux
open ParityBarrier563.Trilinear

lemma num_hnum (t u : ℝ) (ht : 224 ≤ t) (hu : t ^ 2 - 2 ≤ u) :
    (4 * t ^ 8 + 1) * t + (1 - u * t ^ 8 / 16) ≤ -(t ^ 8) := by
  have ht1 : 1 ≤ t := by linarith
  have h8 : 0 ≤ t ^ 8 := by positivity
  have hu2 : t ^ 2 / 2 ≤ u := by nlinarith
  have hA : t ^ 2 / 2 * t ^ 8 ≤ u * t ^ 8 := mul_le_mul_of_nonneg_right hu2 h8
  have e10 : t ^ 2 / 2 * t ^ 8 = t * t ^ 9 / 2 := by ring
  have h9 : t ^ 8 ≤ t ^ 9 := by
    calc t ^ 8 = t ^ 8 * 1 := by ring
      _ ≤ t ^ 8 * t := mul_le_mul_of_nonneg_left ht1 h8
      _ = t ^ 9 := by ring
  have h9' : t ≤ t ^ 9 := by
    calc t = t ^ 1 := by ring
      _ ≤ t ^ 9 := pow_le_pow_right₀ ht1 (by norm_num)
  have h90 : 1 ≤ t ^ 9 := le_trans ht1 h9'
  have hB : 224 * t ^ 9 ≤ t * t ^ 9 := mul_le_mul_of_nonneg_right ht (by positivity)
  nlinarith

lemma two_rpow_mono (x y : ℝ) (h : x ≤ y) : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ y :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

end ParityBarrier563.Trilinear.L55Aux

open ParityBarrier563.Trilinear ParityBarrier563.Trilinear.L55Aux in
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℝ, 2 ≤ M ∧ ∀ (n k b : ℕ) (q m : ℝ),
      1 ≤ b → b ≤ k → 0 < q → q ≤ 1 → m = q * ((b : ℝ) / (64 * k)) * n →
      M ≤ m → m ≤ (n : ℝ) ^ ((3 : ℝ) / 5) →
      (∀ (V : Type) [Fintype V] [DecidableEq V], (Fintype.card V : ℝ) ≤ 4 * m →
        HasClosureDecomp b V ((2 : ℝ) ^ ((Fintype.card V : ℝ) / 128)) (m ^ ((1 : ℝ) / 8))) →
      ∃ a : Fin (2 * n - 1) → Bool,
        restrExpect q (fun φ : Restriction (SliceVar n) =>
          corr k (restrict φ (sgn (slice n a)))) ≤ (2 : ℝ) ^ (-(c * m)) := by
  obtain ⟨c3, hc3, M3, hM3, h53⟩ := lemma_5_3
  set c' : ℝ := min (1 / 32) c3 with hc'
  have hc'0 : 0 < c' := lt_min (by norm_num) hc3
  have hc'1 : c' ≤ 1 / 32 := min_le_left _ _
  have hc'3 : c' ≤ c3 := min_le_right _ _
  refine ⟨c' / 2, by positivity, max (max M3 ((224 : ℝ) ^ 8)) (6 / c'), ?_, ?_⟩
  · refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    norm_num
  intro n k b q m hb hbk hq0 hq1 hm hMm hmn hdec
  have hM3m : M3 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hMm
  have h224m : (224 : ℝ) ^ 8 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hMm
  have hcm : 6 / c' ≤ m := le_trans (le_max_right _ _) hMm
  have hm0 : 0 ≤ m := le_trans (by positivity) h224m
  have hm1 : 1 ≤ m := le_trans (by norm_num) h224m
  set t : ℝ := m ^ ((1 : ℝ) / 8) with ht
  have ht224 : 224 ≤ t := by
    have h1 : ((224 : ℝ) ^ 8) ^ ((1 : ℝ) / 8) ≤ t := Real.rpow_le_rpow (by positivity) h224m (by norm_num)
    have h2 : ((224 : ℝ) ^ 8) ^ ((1 : ℝ) / 8) = 224 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have htm : t ^ 8 = m := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hm0]; norm_num
  have ht2 : m ^ ((1 : ℝ) / 4) = t ^ 2 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hm0]; norm_num
  set u : ℕ := 2 * ⌊t ^ 2 / 2⌋₊ with hu
  have hfl1 : (⌊t ^ 2 / 2⌋₊ : ℝ) ≤ t ^ 2 / 2 := Nat.floor_le (by positivity)
  have hfl2 : t ^ 2 / 2 - 1 < (⌊t ^ 2 / 2⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (t ^ 2 / 2); linarith
  have huR : (u : ℝ) = 2 * (⌊t ^ 2 / 2⌋₊ : ℝ) := by rw [hu]; push_cast; ring
  have hule : (u : ℝ) ≤ t ^ 2 := by rw [huR]; linarith
  have huge : t ^ 2 - 2 ≤ (u : ℝ) := by rw [huR]; linarith
  have hu2 : 2 ≤ u := by
    have : (2 : ℝ) ≤ u := by nlinarith
    exact_mod_cast this
  have hev : Even u := ⟨⌊t ^ 2 / 2⌋₊, by rw [hu]; ring⟩
  have h2u : (2 * u : ℝ) ≤ m / 2 := by
    rw [← htm]
    have : t ^ 2 ≤ t ^ 8 / 4 := by
      have h6 : 4 ≤ t ^ 6 := by
        calc (4 : ℝ) ≤ 224 := by norm_num
          _ ≤ t := ht224
          _ = t ^ 1 := by ring
          _ ≤ t ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have : t ^ 8 = t ^ 2 * t ^ 6 := by ring
      rw [this]; nlinarith [sq_nonneg t]
    linarith
  have hnum : (4 * m + 1) * m ^ ((1 : ℝ) / 8) + (1 - u * m / 16) ≤ -m := by
    rw [← ht, ← htm]; exact num_hnum t u ht224 huge

  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hb.trans hbk
  have hp0 : 0 ≤ (q * ((b : ℝ) / (64 * k))) := by positivity
  have hp1 : (q * ((b : ℝ) / (64 * k))) ≤ 1 := by
    have : (b : ℝ) / (64 * k) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (b : ℝ) ≤ k := by exact_mod_cast hbk
      linarith
    calc q * ((b : ℝ) / (64 * k)) ≤ 1 * 1 := mul_le_mul hq1 this (by positivity) (by norm_num)
      _ = 1 := by norm_num
  have hpn : (q * ((b : ℝ) / (64 * k))) * n = m := by rw [hm]
  have hn2 : (2 : ℝ) ≤ n := by
    by_contra hcon
    push Not at hcon
    have hn1 : (n : ℝ) ≤ 1 := by
      have : n < 2 := by exact_mod_cast hcon
      exact_mod_cast Nat.lt_succ_iff.1 this
    have : (n : ℝ) ^ ((3 : ℝ) / 5) ≤ 1 := Real.rpow_le_one (by positivity) hn1 (by norm_num)
    linarith
  have h53' := h53 n (q * ((b : ℝ) / (64 * k))) u hp0 hp1 (by rw [hpn]; exact hM3m) (by rw [hpn]; exact hmn) (by omega)
    (by rw [hpn, ht2]; exact hule)
  have h53'' := h53'.trans (show (n : ℝ) ^ (-(c3 * ((q * ((b : ℝ) / (64 * k))) * n))) ≤ (2 : ℝ) ^ (-(c3 * m)) by
    rw [hpn, Real.rpow_neg (by positivity), Real.rpow_neg (by norm_num)]
    apply inv_anti₀ (by positivity)
    exact Real.rpow_le_rpow (by norm_num) hn2 (by positivity))
  obtain ⟨a, ha⟩ := core n k b u q m c3 hb hbk hq0 hq1 hm hm1 hu2 hev h2u hnum hdec h53''
  refine ⟨a, ha.trans ?_⟩
  have hcm1 : c' * m ≤ m / 32 := by have := mul_le_mul_of_nonneg_right hc'1 hm0; linarith
  have hcm3 : c' * m ≤ c3 * m := mul_le_mul_of_nonneg_right hc'3 hm0
  have e1 : (2 : ℝ) ^ (-(m / 32)) ≤ (2 : ℝ) ^ (-(c' * m)) := two_rpow_mono _ _ (by linarith)
  have e2 : (2 : ℝ) ^ (-(m / 8)) ≤ (2 : ℝ) ^ (-(c' * m)) := two_rpow_mono _ _ (by linarith)
  have e3 : (2 : ℝ) ^ (-(m / 2)) ≤ (2 : ℝ) ^ (-(c' * m)) := two_rpow_mono _ _ (by linarith)
  have e4 : (2 : ℝ) ^ (-(c3 * m)) ≤ (2 : ℝ) ^ (-(c' * m)) := two_rpow_mono _ _ (by linarith)
  have e5 : (2 : ℝ) ^ (-m) ≤ (2 : ℝ) ^ (-(c' * m)) := two_rpow_mono _ _ (by linarith)
  have e6 : 7 * (2 : ℝ) ^ (-(c' * m)) ≤ (2 : ℝ) ^ (-(c' / 2 * m)) := by
    have hsplit : (2 : ℝ) ^ (-(c' / 2 * m)) = (2 : ℝ) ^ (c' / 2 * m) * (2 : ℝ) ^ (-(c' * m)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    rw [hsplit]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h3 : (3 : ℝ) ≤ c' / 2 * m := by
      have := (div_le_iff₀ hc'0).1 hcm
      linarith
    calc (7 : ℝ) ≤ 2 ^ (3 : ℝ) := by norm_num
      _ ≤ 2 ^ (c' / 2 * m) := two_rpow_mono _ _ h3
  linarith
