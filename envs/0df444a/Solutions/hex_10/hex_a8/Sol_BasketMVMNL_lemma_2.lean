-- Prove2me | solution 1 for BasketMVMNL.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T00:02:59.675188+00:00
-- url     : https://prove2.me/submissions/2cad2897-b6ee-4d6d-bccf-02a361d6cdb5

import Mathlib
import Definitions.hex_70.hex_e1.Def_BasketMVMNL_Model
import Definitions.hex_18.hex_1c.Def_BasketMVMNL_Rounding

open BasketMVMNL Finset

/-- Weight of a group's choice: `1` for no purchase, `vᵢ,ⱼ xᵢ,ⱼ` for product `i`. -/
noncomputable def bm1W {J I : ℕ} (P : Instance J I) (x : Assortment J I) (j : Fin J) :
    Option (Fin I) → ℝ
  | none => 1
  | some i => P.v j i * bit (x j i)

/-- Weight of a group's choice without the offer indicator. -/
noncomputable def bm1U {J I : ℕ} (P : Instance J I) (j : Fin J) : Option (Fin I) → ℝ
  | none => 1
  | some i => P.v j i

lemma bm1_exp_mu {J I : ℕ} (P : Instance J I) (hP : P.Standing) (hψ : NoInteraction P)
    (y : Bundle J I) (hy : y ≠ emptyBundle J I) :
    Real.exp (mu P y) = ∏ j, bm1U P j (y j) := by
  have hint : (∑ j, ∑ i, ∑ j', ∑ i',
      if j < j' ∧ y j = some i ∧ y j' = some i' then P.ψ j i j' i' else (0 : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ =>
      Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun i' _ => ?_
    split_ifs with h
    · exact hψ j i j' i' (ne_of_lt h.1)
    · rfl
  rw [mu, if_neg hy, hint, add_zero, Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases h : y j with
  | none => simp [bm1U]
  | some k =>
    simp only [Option.some.injEq, bm1U]
    rw [Finset.sum_ite_eq]
    simp [Real.exp_log (hP.v_pos j k)]

lemma bm1_key {J I : ℕ} (P : Instance J I) (hP : P.Standing) (hψ : NoInteraction P)
    (x : Assortment J I) (y : Bundle J I) :
    (if Permissible x y then Real.exp (mu P y) else 0) =
      ∏ j, bm1W P x j (y j) + if y = emptyBundle J I then P.v0 - 1 else 0 := by
  by_cases he : y = emptyBundle J I
  · subst he
    have hperm : Permissible x (emptyBundle J I) := by
      intro j i h; simp [emptyBundle] at h
    rw [if_pos hperm, if_pos rfl, mu, if_pos rfl, Real.exp_log (by linarith [hP.one_lt_v0])]
    simp [emptyBundle, bm1W]
  · rw [if_neg he, add_zero]
    by_cases hp : Permissible x y
    · rw [if_pos hp, bm1_exp_mu P hP hψ y he]
      refine Finset.prod_congr rfl fun j _ => ?_
      cases h : y j with
      | none => simp [bm1U, bm1W]
      | some k => simp [bm1U, bm1W, bit, hp j k h]
    · rw [if_neg hp]
      simp only [Permissible, not_forall] at hp
      obtain ⟨j, i, hji, hx⟩ := hp
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [hji, bm1W, bit, hx]

lemma bm1_sumW {J I : ℕ} (P : Instance J I) (x : Assortment J I) (j : Fin J) :
    ∑ o, bm1W P x j o = γ P x j := by
  rw [Fintype.sum_option]; simp [bm1W, γ]

lemma bm1_denom {J I : ℕ} (P : Instance J I) (hP : P.Standing) (hψ : NoInteraction P)
    (x : Assortment J I) :
    ∑ y ∈ bundles x, Real.exp (mu P y) = P.v0 - 1 + Γ P x := by
  rw [bundles, Finset.sum_filter]
  simp_rw [bm1_key P hP hψ x]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (emptyBundle J I),
    if_pos (Finset.mem_univ _), Γ]
  simp_rw [← bm1_sumW P x]
  rw [Fintype.prod_sum]
  ring

lemma bm1_numer {J I : ℕ} (P : Instance J I) (hP : P.Standing) (hψ : NoInteraction P)
    (x : Assortment J I) (j : Fin J) (i : Fin I) :
    ∑ y ∈ (bundles x).filter (fun y => y j = some i), Real.exp (mu P y) =
      P.v j i * bit (x j i) * ∏ j' ∈ Finset.univ.erase j, γ P x j' := by
  classical
  let W : Fin J → Option (Fin I) → ℝ := fun j' o =>
    if j' = j then (if o = some i then bm1W P x j' o else 0) else bm1W P x j' o
  have hpt : ∀ y : Bundle J I,
      (if y j = some i then (if Permissible x y then Real.exp (mu P y) else 0) else 0) =
        ∏ j', W j' (y j') := by
    intro y
    rw [bm1_key P hP hψ x]
    by_cases hy : y j = some i
    · have hne : y ≠ emptyBundle J I := by
        intro h; rw [h] at hy; simp [emptyBundle] at hy
      rw [if_pos hy, if_neg hne, add_zero]
      refine Finset.prod_congr rfl fun j' _ => ?_
      by_cases hj : j' = j
      · subst hj; simp [W, hy]
      · simp [W, hj]
    · rw [if_neg hy]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [W, hy]
  rw [bundles, Finset.filter_filter, Finset.sum_filter]
  have : ∀ y : Bundle J I,
      (if Permissible x y ∧ y j = some i then Real.exp (mu P y) else 0) =
        (if y j = some i then (if Permissible x y then Real.exp (mu P y) else 0) else 0) := by
    intro y; by_cases h1 : Permissible x y <;> by_cases h2 : y j = some i <;> simp [h1, h2]
  simp_rw [this, hpt]
  rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  congr 1
  · rw [Fintype.sum_option]; simp [W, bm1W]
  · refine Finset.prod_congr rfl fun j' hj' => ?_
    rw [Finset.mem_erase] at hj'
    simp only [W, if_neg hj'.1]
    exact bm1_sumW P x j'

lemma bm5_Pij {J I : ℕ} (P : Instance J I) (x : Assortment J I) (j : Fin J) (i : Fin I) :
    Pij P x j i = (∑ y ∈ (bundles x).filter (fun y => y j = some i), Real.exp (mu P y)) /
      ∑ y ∈ bundles x, Real.exp (mu P y) := by
  rw [Pij, Finset.sum_div]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.mem_filter, bundles, Finset.mem_filter] at hy
  rw [prob, if_pos hy.1.2]

lemma bm1_lemma_1 {J I : ℕ} (P : Instance J I) (hP : P.Standing) (hψ : NoInteraction P)
    (x : Assortment J I) (j : Fin J) (i : Fin I) :
    Pij P x j i =
      P.v j i * bit (x j i) * (∏ j' ∈ Finset.univ.erase j, γ P x j') / (P.v0 - 1 + Γ P x) := by
  rw [bm5_Pij, bm1_numer P hP hψ x j i, bm1_denom P hP hψ x]

lemma bm5_rev {J I : ℕ} (P : Instance J I) (x : Assortment J I) :
    ∑ y ∈ bundles x, bundleRev P y * Real.exp (mu P y) =
      ∑ j, ∑ i, P.r j i *
        ∑ y ∈ (bundles x).filter (fun y => y j = some i), Real.exp (mu P y) := by
  simp_rw [bundleRev, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

theorem bmE_eq_5 {J I : ℕ} (P : Instance J I) (hP : P.Standing) (hψ : NoInteraction P)
    (x : Assortment J I) :
    R P x = ∑ j, ∑ i, P.r j i * Pij P x j i ∧
    R P x = (∑ j, ∑ i, P.r j i * P.v j i * bit (x j i) * ∏ j' ∈ Finset.univ.erase j, γ P x j') /
      (P.v0 - 1 + Γ P x) := by
  have h1 : R P x = ∑ j, ∑ i, P.r j i * Pij P x j i := by
    rw [R, bm5_rev, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bm5_Pij, mul_div_assoc]
  refine ⟨h1, ?_⟩
  rw [h1, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bm1_lemma_1 P hP hψ x j i]
  ring

theorem bmEC1 {J I : ℕ} (P : Instance J I) (hP : P.Standing) (hψ : NoInteraction P)
    (x : Assortment J I) (j : Fin J) :
    let A₁ := ∏ j' ∈ Finset.univ.erase j, γ P x j'
    let A₂ := ∑ j' ∈ Finset.univ.erase j, Λ P x j' * ∏ j'' ∈ (Finset.univ.erase j).erase j', γ P x j''
    0 < A₁ ∧ 0 ≤ A₂ ∧ 0 ≤ A₁ + P.v0 - 1 ∧
    ∀ z : Fin I → Bool,
      R P (Function.update x j z) =
        (∑ i, (A₁ * P.r j i + A₂) * P.v j i * bit (z i) + A₂) /
          (∑ i, A₁ * P.v j i * bit (z i) + (A₁ + P.v0 - 1)) := by
  intro A₁ A₂
  have hbit : ∀ b, 0 ≤ bit b := by intro b; cases b <;> simp [bit]
  have hγ : ∀ y : Assortment J I, ∀ k, 1 ≤ γ P y k := by
    intro y k
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      mul_nonneg (hP.v_pos k i).le (hbit (y k i))
    unfold γ; linarith
  have hA1 : 0 < A₁ := Finset.prod_pos fun k _ => lt_of_lt_of_le one_pos (hγ x k)
  have hA2 : 0 ≤ A₂ := by
    refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ ?_
    · exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (hP.r_nonneg k i) (hP.v_pos k i).le) (hbit _)
    · exact Finset.prod_nonneg fun k' _ => le_trans zero_le_one (hγ x k')
  refine ⟨hA1, hA2, by linarith [hP.one_lt_v0], fun z => ?_⟩
  set x' := Function.update x j z with hx'
  have hγo : ∀ k, k ≠ j → γ P x' k = γ P x k := by
    intro k hk; simp [γ, x', Function.update_of_ne hk]
  have hγj : γ P x' j = 1 + ∑ i, P.v j i * bit (z i) := by simp [γ, x']
  have hprod : ∏ k ∈ Finset.univ.erase j, γ P x' k = A₁ :=
    Finset.prod_congr rfl fun k hk => hγo k (Finset.ne_of_mem_erase hk)
  have hden : P.v0 - 1 + Γ P x' = ∑ i, A₁ * P.v j i * bit (z i) + (A₁ + P.v0 - 1) := by
    rw [Γ, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hprod, hγj]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    ring
  have hoth : ∀ k ∈ Finset.univ.erase j,
      ∑ i, P.r k i * P.v k i * bit (x' k i) * ∏ k' ∈ Finset.univ.erase k, γ P x' k' =
        γ P x' j * (Λ P x k * ∏ k' ∈ (Finset.univ.erase j).erase k, γ P x k') := by
    intro k hk
    have hkj := Finset.ne_of_mem_erase hk
    rw [← Finset.sum_mul, ← Finset.mul_prod_erase (Finset.univ.erase k) _
      (Finset.mem_erase.2 ⟨Ne.symm hkj, Finset.mem_univ j⟩), Finset.erase_right_comm]
    have h1 : ∏ k' ∈ (Finset.univ.erase j).erase k, γ P x' k' =
        ∏ k' ∈ (Finset.univ.erase j).erase k, γ P x k' :=
      Finset.prod_congr rfl fun k' hk' =>
        hγo k' (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk'))
    have h2 : ∑ i, P.r k i * P.v k i * bit (x' k i) = Λ P x k := by
      simp [Λ, x', Function.update_of_ne hkj]
    rw [h1, h2]; ring
  have hnum : ∑ k, ∑ i, P.r k i * P.v k i * bit (x' k i) * ∏ k' ∈ Finset.univ.erase k, γ P x' k' =
      ∑ i, (A₁ * P.r j i + A₂) * P.v j i * bit (z i) + A₂ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Finset.sum_congr rfl hoth,
      ← Finset.mul_sum, hprod, hγj]
    simp only [x', Function.update_self]
    have e : ∀ i, (A₁ * P.r j i + A₂) * P.v j i * bit (z i) =
        P.r j i * P.v j i * bit (z i) * A₁ + A₂ * (P.v j i * bit (z i)) := fun i => by ring
    simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [(bmE_eq_5 P hP hψ x').2, hden, hnum]

lemma bm2_prefix {I : ℕ} (z : Fin I → Bool)
    (hz : ∀ i i' : Fin I, i ≤ i' → z i' = true → z i = true) :
    ∃ t ≤ I, ∀ i : Fin I, z i = true ↔ i.val < t := by
  classical
  have hex : ∃ n, ∀ i : Fin I, z i = true → i.val < n := ⟨I, fun i _ => i.isLt⟩
  refine ⟨Nat.find hex, Nat.find_min' hex fun i _ => i.isLt, fun i => ⟨Nat.find_spec hex i, ?_⟩⟩
  intro hi
  by_contra hzi
  have hp : ∀ i' : Fin I, z i' = true → i'.val < i.val := by
    intro i' hi'
    by_contra hle
    exact hzi (hz i i' (Fin.le_iff_val_le_val.2 (not_lt.1 hle)) hi')
  exact absurd (Nat.find_min' hex hp) (not_le.2 hi)

def bm2RO {I : ℕ} (z : Fin I → Bool) : Prop := ∃ t ≤ I, ∀ i : Fin I, z i = true ↔ i.val < t

lemma bm2_step {J I : ℕ} (P : Instance J I) (hP : P.Standing) (hψ : NoInteraction P)
    (x : Assortment J I) (hx : ∀ x' : Assortment J I, R P x' ≤ R P x) (j : Fin J) :
    ∃ z : Fin I → Bool, bm2RO z ∧ ∀ x' : Assortment J I, R P x' ≤ R P (Function.update x j z) := by
  obtain ⟨hA1, hA2, hB2, hR⟩ := bmEC1 P hP hψ x j
  set A₁ := ∏ j' ∈ Finset.univ.erase j, γ P x j'
  set A₂ := ∑ j' ∈ Finset.univ.erase j, Λ P x j' * ∏ j'' ∈ (Finset.univ.erase j).erase j', γ P x j''
  set Rs := R P x
  let z : Fin I → Bool := fun i => decide (0 < A₁ * P.r j i + A₂ - Rs * A₁)
  refine ⟨z, bm2_prefix z ?_, fun x' => ?_⟩
  · intro i i' hii' h
    simp only [z, decide_eq_true_eq] at h ⊢
    have := mul_le_mul_of_nonneg_left (hP.r_antitone j hii') hA1.le
    linarith
  have hbit : ∀ b, 0 ≤ bit b := by intro b; cases b <;> simp [bit]
  have hD : ∀ w : Fin I → Bool, 0 < ∑ i, A₁ * P.v j i * bit (w i) + (A₁ + P.v0 - 1) := by
    intro w
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      mul_nonneg (mul_nonneg hA1.le (hP.v_pos j i).le) (hbit (w i))
    linarith [hP.one_lt_v0]
  have key : ∀ w : Fin I → Bool,
      (∑ i, (A₁ * P.r j i + A₂) * P.v j i * bit (w i) + A₂) -
        Rs * (∑ i, A₁ * P.v j i * bit (w i) + (A₁ + P.v0 - 1)) =
      ∑ i, (A₁ * P.r j i + A₂ - Rs * A₁) * P.v j i * bit (w i) + (A₂ - Rs * (A₁ + P.v0 - 1)) := by
    intro w
    rw [mul_add, Finset.mul_sum]
    have e : ∀ i, (A₁ * P.r j i + A₂ - Rs * A₁) * P.v j i * bit (w i) =
        (A₁ * P.r j i + A₂) * P.v j i * bit (w i) - Rs * (A₁ * P.v j i * bit (w i)) :=
      fun i => by ring
    simp_rw [e, Finset.sum_sub_distrib]
    ring
  have h0 : ∑ i, (A₁ * P.r j i + A₂ - Rs * A₁) * P.v j i * bit (x j i) +
      (A₂ - Rs * (A₁ + P.v0 - 1)) = 0 := by
    have h := hR (x j)
    rw [Function.update_eq_self, eq_div_iff (hD (x j)).ne'] at h
    have := key (x j)
    linarith
  have hle : ∑ i, (A₁ * P.r j i + A₂ - Rs * A₁) * P.v j i * bit (x j i) ≤
      ∑ i, (A₁ * P.r j i + A₂ - Rs * A₁) * P.v j i * bit (z i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hv := (hP.v_pos j i).le
    by_cases hc : 0 < A₁ * P.r j i + A₂ - Rs * A₁
    · have hzi : z i = true := decide_eq_true hc
      rw [hzi]
      cases x j i <;> simp [bit] <;> nlinarith
    · have hzi : z i = false := decide_eq_false hc
      rw [hzi]
      cases x j i <;> simp [bit] <;> nlinarith
  have hge : Rs ≤ R P (Function.update x j z) := by
    rw [hR z, le_div_iff₀ (hD z)]
    have := key z
    linarith
  exact (hx x').trans hge

theorem solution {J I : ℕ} (P : Instance J I) (hP : P.Standing) (hψ : NoInteraction P) :
    ∃ x : BasketMVMNL.Assortment J I, BasketMVMNL.IsRO x ∧
      ∀ x' : BasketMVMNL.Assortment J I, BasketMVMNL.R P x' ≤ BasketMVMNL.R P x := by
  classical
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Assortment J I))
    (R P) Finset.univ_nonempty
  let opt : Finset (Assortment J I) := Finset.univ.filter fun x => ∀ x', R P x' ≤ R P x
  have hne : opt.Nonempty := ⟨x₀, by simp [opt]; exact fun x' => hx₀ x' (Finset.mem_univ _)⟩
  let bad : Assortment J I → ℕ := fun x => (Finset.univ.filter fun j => ¬ bm2RO (x j)).card
  obtain ⟨x, hxo, hmin⟩ := Finset.exists_min_image opt bad hne
  have hxopt : ∀ x', R P x' ≤ R P x := (Finset.mem_filter.1 hxo).2
  refine ⟨x, ?_, hxopt⟩
  by_contra hno
  simp only [IsRO, not_forall] at hno
  obtain ⟨j, hj⟩ := hno
  obtain ⟨z, hz, hzopt⟩ := bm2_step P hP hψ x hxopt j
  have hmem : Function.update x j z ∈ opt := by simp [opt]; exact hzopt
  have hlt : bad (Function.update x j z) < bad x := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset ?_ |>.2 ⟨j, ?_, ?_⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_cases hkj : k = j
      · subst hkj; simp [hz] at hk
      · rwa [Function.update_of_ne hkj] at hk
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hj
    · simp [hz]
  exact absurd (hmin _ hmem) (not_le.2 hlt)
