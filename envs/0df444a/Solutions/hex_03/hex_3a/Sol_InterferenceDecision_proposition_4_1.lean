-- Prove2me | solution 1 for InterferenceDecision.proposition_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:35:48.023488+00:00
-- url     : https://prove2.me/submissions/8c12b8f4-d5fc-40ce-9dec-175b47fd656a

import Mathlib
import Definitions.hex_0f.hex_2e.Def_InterferenceDecision_AAGeneral

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace AA
open InterferenceDecision

variable {N : ℕ}

lemma zr_mul_self (b : Bool) : zr b * zr b = zr b := by cases b <;> simp [zr]

lemma sum_zr (ζ : Fin N → Bool) : ∑ i, zr (ζ i) = (nTreat ζ : ℝ) := by
  unfold nTreat zr
  rw [Finset.card_filter]; push_cast; rfl

lemma sum_one_sub_zr (ζ : Fin N → Bool) : ∑ i, (1 - zr (ζ i)) = (nCtrl ζ : ℝ) := by
  unfold nCtrl
  rw [Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  cases ζ i <;> simp [zr]

lemma nTreat_comp (σ : Equiv.Perm (Fin N)) (ζ : Fin N → Bool) :
    nTreat (fun i => ζ (σ i)) = nTreat ζ := by
  have h1 := sum_zr (fun i => ζ (σ i))
  have h2 := sum_zr ζ
  have : ∑ i, zr (ζ (σ i)) = ∑ i, zr (ζ i) := Equiv.sum_comp σ (fun i => zr (ζ i))
  exact_mod_cast h1.symm.trans (this.trans h2)

lemma nCtrl_comp (σ : Equiv.Perm (Fin N)) (ζ : Fin N → Bool) :
    nCtrl (fun i => ζ (σ i)) = nCtrl ζ := by
  have h1 := sum_one_sub_zr (fun i => ζ (σ i))
  have h2 := sum_one_sub_zr ζ
  have : ∑ i, (1 - zr (ζ (σ i))) = ∑ i, (1 - zr (ζ i)) :=
    Equiv.sum_comp σ (fun i => 1 - zr (ζ i))
  exact_mod_cast h1.symm.trans (this.trans h2)

lemma bernWeight_comp (a : ℝ) (σ : Equiv.Perm (Fin N)) (ζ : Fin N → Bool) :
    bernWeight a (fun i => ζ (σ i)) = bernWeight a ζ := by
  unfold bernWeight
  exact Equiv.prod_comp σ (fun i => bernPmf a (ζ i))

/-- the precomposition equivalence -/
def compEquiv (σ : Equiv.Perm (Fin N)) : (Fin N → Bool) ≃ (Fin N → Bool) where
  toFun ζ := fun i => ζ (σ i)
  invFun ζ := fun i => ζ (σ.symm i)
  left_inv ζ := by funext i; simp
  right_inv ζ := by funext i; simp

/-- an event invariant under permutations -/
def PermInv (A : (Fin N → Bool) → Prop) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) ζ, A (fun i => ζ (σ i)) ↔ A ζ

lemma permInv_bothArms : PermInv (N := N) BothArms := by
  intro σ ζ; simp [BothArms, nTreat_comp, nCtrl_comp]

lemma permInv_bothArms2 : PermInv (N := N) BothArms2 := by
  intro σ ζ; simp [BothArms2, nTreat_comp, nCtrl_comp]

open Classical in
lemma sum_perm_inv {M : Type*} [AddCommMonoid M] (A : (Fin N → Bool) → Prop) (hA : PermInv A)
    (σ : Equiv.Perm (Fin N)) (a : ℝ) (G : (Fin N → Bool) → ℝ) :
    ∑ ζ, (if A ζ then bernWeight a ζ * G (fun i => ζ (σ i)) else 0) =
      ∑ ζ, (if A ζ then bernWeight a ζ * G ζ else 0) := by
  have := Equiv.sum_comp (compEquiv σ) (fun ζ => if A ζ then bernWeight a ζ * G ζ else 0)
  rw [← this]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  simp only [compEquiv, Equiv.coe_fn_mk, hA σ ζ, bernWeight_comp]

/-- the coefficient of `y i` in `ĜTE` -/
noncomputable def c (ζ : Fin N → Bool) (i : Fin N) : ℝ :=
  zr (ζ i) / (nTreat ζ : ℝ) - (1 - zr (ζ i)) / (nCtrl ζ : ℝ)

lemma gte_eq (ζ : Fin N → Bool) (y : Fin N → ℝ) : gteHat ζ y = ∑ i, c ζ i * y i := by
  unfold gteHat ybar1 ybar0 c
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma c_comp (σ : Equiv.Perm (Fin N)) (ζ : Fin N → Bool) (i : Fin N) :
    c (fun k => ζ (σ k)) i = c ζ (σ i) := by
  unfold c; rw [nTreat_comp, nCtrl_comp]

lemma sum_c (ζ : Fin N → Bool) (h : BothArms ζ) : ∑ i, c ζ i = 0 := by
  unfold c
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, sum_zr, sum_one_sub_zr]
  have h1 : (nTreat ζ : ℝ) ≠ 0 := by have := h.1; positivity
  have h0 : (nCtrl ζ : ℝ) ≠ 0 := by have := h.2; positivity
  rw [div_self h1, div_self h0]; ring

/-- swapping indices: transitivity of the permutation action on pairs -/
lemma exists_perm_pair (i j i' j' : Fin N) (h : i = j ↔ i' = j') :
    ∃ σ : Equiv.Perm (Fin N), σ i' = i ∧ σ j' = j := by
  by_cases hij : i = j
  · subst hij
    have : i' = j' := h.1 rfl
    subst this
    exact ⟨Equiv.swap i' i, by simp, by simp⟩
  · have hne : i' ≠ j' := fun e => hij (h.2 e)
    set k := Equiv.swap i' i j' with hk
    have hki : k ≠ i := by
      intro e
      have : Equiv.swap i' i j' = Equiv.swap i' i i' := by rw [← hk, e]; simp
      exact hne (Equiv.injective _ this).symm
    refine ⟨Equiv.swap k j * Equiv.swap i' i, ?_, ?_⟩
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hki) hij
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, ← hk, Equiv.swap_apply_left]

open Classical in
/-- Pointwise unbiasedness: for every `y`, the `Z`-average of `ĜTE` over a permutation-invariant
event contained in `{N₁ > 0, N₀ > 0}` vanishes. -/
lemma sum_gte_eq_zero (A : (Fin N → Bool) → Prop) (hA : PermInv A) (hAB : ∀ ζ, A ζ → BothArms ζ)
    (a : ℝ) (y : Fin N → ℝ) :
    ∑ ζ, (if A ζ then bernWeight a ζ * gteHat ζ y else 0) = 0 := by
  set V : Fin N → ℝ := fun i => ∑ ζ, (if A ζ then bernWeight a ζ * c ζ i else 0) with hV
  have hVeq : ∀ i j, V i = V j := by
    intro i j
    have := sum_perm_inv (M := ℝ) A hA (Equiv.swap i j) a (fun ζ => c ζ i)
    simp only [c_comp, Equiv.swap_apply_left] at this
    simp only [hV]; rw [← this]
  have hsum : ∑ i, V i = 0 := by
    simp only [hV]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun ζ _ => ?_
    split_ifs with h
    · rw [← Finset.mul_sum, sum_c ζ (hAB ζ h), mul_zero]
    · simp
  have hV0 : ∀ i, V i = 0 := by
    intro i
    have : ∑ j, V j = (N : ℝ) * V i := by
      rw [Finset.sum_congr rfl (fun j _ => hVeq j i)]; simp
    rw [hsum] at this
    have hN : (N : ℝ) ≠ 0 := by have := i.pos; positivity
    exact (mul_eq_zero.1 this.symm).resolve_left hN
  have : ∑ ζ, (if A ζ then bernWeight a ζ * gteHat ζ y else 0) = ∑ i, V i * y i := by
    simp only [hV, gte_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ζ _ => ?_
    split_ifs
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    · simp
  rw [this]; simp [hV0]

/-- diagonal coefficient of `V̂ar` -/
noncomputable def α (ζ : Fin N → Bool) (i : Fin N) : ℝ :=
  zr (ζ i) / ((nTreat ζ : ℝ) * ((nTreat ζ : ℝ) - 1)) +
    (1 - zr (ζ i)) / ((nCtrl ζ : ℝ) * ((nCtrl ζ : ℝ) - 1))

/-- rank-one coefficient of `V̂ar` -/
noncomputable def β (ζ : Fin N → Bool) (i j : Fin N) : ℝ :=
  zr (ζ i) * zr (ζ j) / ((nTreat ζ : ℝ) * ((nTreat ζ : ℝ) * ((nTreat ζ : ℝ) - 1))) +
    (1 - zr (ζ i)) * (1 - zr (ζ j)) / ((nCtrl ζ : ℝ) * ((nCtrl ζ : ℝ) * ((nCtrl ζ : ℝ) - 1)))

/-- the coefficient matrix of `ĜTE² − V̂ar` -/
noncomputable def K (ζ : Fin N → Bool) (i j : Fin N) : ℝ :=
  c ζ i * c ζ j + β ζ i j - (if i = j then α ζ j else 0)

lemma sumsq (t y : Fin N → ℝ) (n : ℝ) (hn : n ≠ 0) (ht : ∑ i, t i = n) :
    ∑ i, t i * (y i - (∑ j, t j * y j) / n) ^ 2 =
      ∑ i, t i * y i ^ 2 - (∑ j, t j * y j) ^ 2 / n := by
  set S := ∑ j, t j * y j
  have : ∀ i, t i * (y i - S / n) ^ 2 = t i * y i ^ 2 - 2 * (S / n) * (t i * y i) + (S / n) ^ 2 * t i :=
    fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ht]
  field_simp; ring

lemma sum_sum_mul (u v y : Fin N → ℝ) (D : ℝ) :
    ∑ i, ∑ j, u i * v j / D * (y i * y j) = (∑ i, u i * y i) * (∑ j, v j * y j) / D := by
  rw [Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma varHat_eq (ζ : Fin N → Bool) (h : BothArms ζ) (y : Fin N → ℝ) :
    varHat ζ y = ∑ i, ∑ j, ((if i = j then α ζ j else 0) - β ζ i j) * (y i * y j) := by
  have h1 : (nTreat ζ : ℝ) ≠ 0 := by have := h.1; positivity
  have h0 : (nCtrl ζ : ℝ) ≠ 0 := by have := h.2; positivity
  unfold varHat ybar1 ybar0
  rw [sumsq _ _ _ h1 (sum_zr ζ), sumsq _ _ _ h0 (sum_one_sub_zr ζ)]
  have hR : ∑ i, ∑ j, ((if i = j then α ζ j else 0) - β ζ i j) * (y i * y j) =
      ∑ i, α ζ i * (y i * y i) - ∑ i, ∑ j, β ζ i j * (y i * y j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : ∑ j, (if i = j then α ζ j else 0) * (y i * y j) = α ζ i * (y i * y i) := by
      simp [ite_mul]
    rw [← e, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hR]
  have hb : ∑ i, ∑ j, β ζ i j * (y i * y j) =
      ∑ i, ∑ j, zr (ζ i) * zr (ζ j) / ((nTreat ζ : ℝ) * ((nTreat ζ : ℝ) * ((nTreat ζ : ℝ) - 1))) * (y i * y j) +
      ∑ i, ∑ j, (1 - zr (ζ i)) * (1 - zr (ζ j)) /
        ((nCtrl ζ : ℝ) * ((nCtrl ζ : ℝ) * ((nCtrl ζ : ℝ) - 1))) * (y i * y j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by unfold β; ring
  have ha : ∑ i, α ζ i * (y i * y i) =
      (∑ i, zr (ζ i) * y i ^ 2) / ((nTreat ζ : ℝ) * ((nTreat ζ : ℝ) - 1)) +
      (∑ i, (1 - zr (ζ i)) * y i ^ 2) / ((nCtrl ζ : ℝ) * ((nCtrl ζ : ℝ) - 1)) := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold α; ring
  rw [hb, ha, sum_sum_mul, sum_sum_mul]
  simp only [sub_div, div_div]
  ring

lemma gte_sq_eq (ζ : Fin N → Bool) (y : Fin N → ℝ) :
    gteHat ζ y ^ 2 = ∑ i, ∑ j, c ζ i * c ζ j * (y i * y j) := by
  rw [gte_eq, sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma quad_eq (ζ : Fin N → Bool) (h : BothArms ζ) (y : Fin N → ℝ) :
    gteHat ζ y ^ 2 - varHat ζ y = ∑ i, ∑ j, K ζ i j * (y i * y j) := by
  rw [gte_sq_eq, varHat_eq ζ h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by unfold K; ring

lemma K_comp (σ : Equiv.Perm (Fin N)) (ζ : Fin N → Bool) (i j : Fin N) :
    K (fun k => ζ (σ k)) i j = K ζ (σ i) (σ j) := by
  unfold K α β
  rw [c_comp, c_comp, nTreat_comp, nCtrl_comp]
  simp [σ.injective.eq_iff]

lemma K_diag_sum (ζ : Fin N → Bool) (h : BothArms2 ζ) : ∑ i, K ζ i i = 0 := by
  have h1 : (nTreat ζ : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < nTreat ζ := by exact_mod_cast h.1
    linarith
  have h0 : (nCtrl ζ : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < nCtrl ζ := by exact_mod_cast h.2
    linarith
  have h1' : (nTreat ζ : ℝ) ≠ 0 := by have := h.1; positivity
  have h0' : (nCtrl ζ : ℝ) ≠ 0 := by have := h.2; positivity
  set n1 : ℝ := (nTreat ζ : ℝ)
  set n0 : ℝ := (nCtrl ζ : ℝ)
  have hK : ∀ i, K ζ i i = zr (ζ i) * (1 / n1 ^ 2 + 1 / (n1 * (n1 * (n1 - 1))) - 1 / (n1 * (n1 - 1))) +
      (1 - zr (ζ i)) * (1 / n0 ^ 2 + 1 / (n0 * (n0 * (n0 - 1))) - 1 / (n0 * (n0 - 1))) := by
    intro i
    unfold K c α β
    cases ζ i <;> simp [zr] <;> ring
  rw [Finset.sum_congr rfl (fun i _ => hK i), Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, sum_zr, sum_one_sub_zr]
  field_simp
  ring

lemma K_total_sum (ζ : Fin N → Bool) (h : BothArms2 ζ) : ∑ i, ∑ j, K ζ i j = 0 := by
  have hB : BothArms ζ := ⟨by have := h.1; omega, by have := h.2; omega⟩
  have h1 : (nTreat ζ : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < nTreat ζ := by exact_mod_cast h.1
    linarith
  have h0 : (nCtrl ζ : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < nCtrl ζ := by exact_mod_cast h.2
    linarith
  have h1' : (nTreat ζ : ℝ) ≠ 0 := by have := h.1; positivity
  have h0' : (nCtrl ζ : ℝ) ≠ 0 := by have := h.2; positivity
  have hc : ∑ i, ∑ j, c ζ i * c ζ j = 0 := by
    rw [← Finset.sum_mul_sum, sum_c ζ hB, zero_mul]
  have hb : ∑ i, ∑ j, β ζ i j =
      (∑ i, zr (ζ i)) * (∑ j, zr (ζ j)) /
          ((nTreat ζ : ℝ) * ((nTreat ζ : ℝ) * ((nTreat ζ : ℝ) - 1))) +
      (∑ i, (1 - zr (ζ i))) * (∑ j, (1 - zr (ζ j))) /
          ((nCtrl ζ : ℝ) * ((nCtrl ζ : ℝ) * ((nCtrl ζ : ℝ) - 1))) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_div, Finset.sum_div,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by unfold β; ring
  have ha : ∑ i, ∑ j, (if i = j then α ζ j else 0) =
      (∑ i, zr (ζ i)) / ((nTreat ζ : ℝ) * ((nTreat ζ : ℝ) - 1)) +
      (∑ i, (1 - zr (ζ i))) / ((nCtrl ζ : ℝ) * ((nCtrl ζ : ℝ) - 1)) := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold α; ring
  unfold K
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hc, hb, ha, sum_zr, sum_one_sub_zr]
  field_simp
  ring

open Classical in
/-- Pointwise Neyman identity: for every `y`, the `Z`-average of `ĜTE² − V̂ar` over a
permutation-invariant event contained in `{N₁ > 1, N₀ > 1}` vanishes. -/
lemma sum_quad_eq_zero (A : (Fin N → Bool) → Prop) (hA : PermInv A)
    (hAB : ∀ ζ, A ζ → BothArms2 ζ) (a : ℝ) (y : Fin N → ℝ) :
    ∑ ζ, (if A ζ then bernWeight a ζ * (gteHat ζ y ^ 2 - varHat ζ y) else 0) = 0 := by
  set W : Fin N → Fin N → ℝ := fun i j => ∑ ζ, (if A ζ then bernWeight a ζ * K ζ i j else 0)
    with hWdef
  have hW : ∀ i j i' j', (i = j ↔ i' = j') → W i j = W i' j' := by
    intro i j i' j' hij
    obtain ⟨σ, hσi, hσj⟩ := exists_perm_pair i j i' j' hij
    have := sum_perm_inv (M := ℝ) A hA σ a (fun ζ => K ζ i' j')
    simp only [K_comp, hσi, hσj] at this
    simp only [hWdef]; rw [← this]
  have hdiag : ∀ i, W i i = 0 := by
    intro i
    have hs : ∑ k, W k k = 0 := by
      simp only [hWdef]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun ζ _ => ?_
      split_ifs with h
      · rw [← Finset.mul_sum, K_diag_sum ζ (hAB ζ h), mul_zero]
      · simp
    have : ∑ k, W k k = (N : ℝ) * W i i := by
      rw [Finset.sum_congr rfl (fun k _ => hW k k i i (by simp))]; simp
    rw [hs] at this
    have hN : (N : ℝ) ≠ 0 := by have := i.pos; positivity
    exact (mul_eq_zero.1 this.symm).resolve_left hN
  have hoff : ∀ i j, i ≠ j → W i j = 0 := by
    intro i j hij
    have hs : ∑ k, ∑ l, W k l = 0 := by
      simp only [hWdef]
      have e : ∀ k : Fin N, ∑ l, ∑ ζ, (if A ζ then bernWeight a ζ * K ζ k l else 0) =
          ∑ ζ, ∑ l, (if A ζ then bernWeight a ζ * K ζ k l else 0) := fun k => Finset.sum_comm
      rw [Finset.sum_congr rfl (fun k _ => e k), Finset.sum_comm]
      refine Finset.sum_eq_zero fun ζ _ => ?_
      by_cases h : A ζ
      · simp only [h, if_true, ← Finset.mul_sum, K_total_sum ζ (hAB ζ h), mul_zero]
      · simp [h]
    have hWkl : ∀ k l, W k l = (if k = l then 0 else W i j) := by
      intro k l
      split_ifs with hkl
      · subst hkl; exact hdiag k
      · exact hW k l i j (by simp [hkl, hij])
    have : ∑ k, ∑ l, W k l = (N : ℝ) * ((N : ℝ) - 1) * W i j := by
      rw [Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => hWkl k l))]
      have : ∀ k : Fin N, ∑ l, (if k = l then (0 : ℝ) else W i j) = ((N : ℝ) - 1) * W i j := by
        intro k
        have e : ∀ l, (if k = l then (0 : ℝ) else W i j) = W i j - (if k = l then W i j else 0) := by
          intro l; split_ifs <;> ring
        simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        simp; ring
      simp only [this]; simp; ring
    rw [hs] at this
    have hN : (N : ℝ) ≠ 0 := by have := i.pos; positivity
    have hN1 : (N : ℝ) - 1 ≠ 0 := by
      intro e
      have : N = 1 := by exact_mod_cast (sub_eq_zero.1 e)
      subst this
      exact hij (Subsingleton.elim i j)
    rcases mul_eq_zero.1 this.symm with h | h
    · exact absurd h (mul_ne_zero hN hN1)
    · exact h
  have : ∑ ζ, (if A ζ then bernWeight a ζ * (gteHat ζ y ^ 2 - varHat ζ y) else 0) =
      ∑ i, ∑ j, W i j * (y i * y j) := by
    have e : ∀ ζ, (if A ζ then bernWeight a ζ * (gteHat ζ y ^ 2 - varHat ζ y) else 0) =
        ∑ i, ∑ j, (if A ζ then bernWeight a ζ * K ζ i j else 0) * (y i * y j) := by
      intro ζ
      split_ifs with h
      · rw [quad_eq ζ ⟨by have := (hAB ζ h).1; omega, by have := (hAB ζ h).2; omega⟩ y,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      · simp
    rw [Finset.sum_congr rfl (fun ζ _ => e ζ), Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hWdef, Finset.sum_mul]
  rw [this]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hij : i = j
  · subst hij; rw [hdiag, zero_mul]
  · rw [hoff i j hij, zero_mul]

lemma integrable_of_cont (Q : Measure (Fin N → ℝ)) [IsProbabilityMeasure Q] (hQ : BoundedObs Q)
    (F : (Fin N → ℝ) → ℝ) (hF : Continuous F) : Integrable F Q := by
  obtain ⟨M, hM⟩ := hQ
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin N => Set.Icc (-M) M) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  refine Integrable.of_bound hF.aestronglyMeasurable C ?_
  filter_upwards [hM] with y hy
  apply hC
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  intro i; exact abs_le.1 (hy i)

lemma continuous_gte (ζ : Fin N → Bool) : Continuous (fun y : Fin N → ℝ => gteHat ζ y) := by
  unfold gteHat ybar1 ybar0; fun_prop

lemma continuous_var (ζ : Fin N → Bool) : Continuous (fun y : Fin N → ℝ => varHat ζ y) := by
  unfold varHat ybar1 ybar0; fun_prop

open Classical in
lemma sum_int (Q : Measure (Fin N → ℝ)) (A : (Fin N → Bool) → Prop) (a : ℝ)
    (F : (Fin N → Bool) → (Fin N → ℝ) → ℝ) (hF : ∀ ζ, Integrable (F ζ) Q) :
    ∑ ζ, (if A ζ then bernWeight a ζ * ∫ y, F ζ y ∂Q else 0) =
      ∫ y, ∑ ζ, (if A ζ then bernWeight a ζ * F ζ y else 0) ∂Q := by
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun ζ _ => ?_
    split_ifs
    · rw [integral_const_mul]
    · simp
  · intro ζ _
    split_ifs
    · exact (hF ζ).const_mul _
    · exact integrable_zero _ _ _

open Classical in
lemma condExp_gte_zero (Q : Measure (Fin N → ℝ)) [IsProbabilityMeasure Q] (hQ : BoundedObs Q)
    (A : (Fin N → Bool) → Prop) (hA : PermInv A) (hAB : ∀ ζ, A ζ → BothArms ζ) (a : ℝ) :
    aaCondExp Q a A (fun ζ y => gteHat ζ y) = 0 := by
  unfold aaCondExp
  rw [sum_int Q A a _ (fun ζ => integrable_of_cont Q hQ _ (continuous_gte ζ))]
  have : (fun y => ∑ ζ, (if A ζ then bernWeight a ζ * gteHat ζ y else 0)) = fun _ => 0 :=
    funext (sum_gte_eq_zero A hA hAB a)
  rw [this]; simp

open Classical in
lemma condExp_var_eq (Q : Measure (Fin N → ℝ)) [IsProbabilityMeasure Q] (hQ : BoundedObs Q)
    (A : (Fin N → Bool) → Prop) (hA : PermInv A) (hAB : ∀ ζ, A ζ → BothArms2 ζ) (a : ℝ) :
    aaCondExp Q a A (fun ζ y => varHat ζ y) = aaCondVar Q a A (fun ζ y => gteHat ζ y) := by
  have hAB1 : ∀ ζ, A ζ → BothArms ζ := fun ζ h =>
    ⟨by have := (hAB ζ h).1; omega, by have := (hAB ζ h).2; omega⟩
  unfold aaCondVar
  rw [condExp_gte_zero Q hQ A hA hAB1 a]
  simp only [sub_zero]
  unfold aaCondExp
  congr 1
  rw [sum_int Q A a _ (fun ζ => integrable_of_cont Q hQ _ (continuous_var ζ)),
    sum_int Q A a (fun ζ y => gteHat ζ y ^ 2)
      (fun ζ => integrable_of_cont Q hQ _ ((continuous_gte ζ).pow 2))]
  congr 1
  funext y
  have h := sum_quad_eq_zero A hA hAB a y
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  rw [← neg_eq_zero, ← h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  split_ifs <;> ring

end AA


namespace AA
open InterferenceDecision

variable {N : ℕ}

lemma reindex (σ : Equiv.Perm (Fin N)) (ζ : Fin N → Bool) (y : Fin N → ℝ) (f : Bool → ℝ → ℝ) :
    ∑ i, f (ζ i) (y (σ i)) = ∑ k, f (ζ (σ.symm k)) (y k) := by
  rw [← Equiv.sum_comp σ (fun k => f (ζ (σ.symm k)) (y k))]
  simp

lemma ybar1_perm (σ : Equiv.Perm (Fin N)) (ζ : Fin N → Bool) (y : Fin N → ℝ) :
    ybar1 ζ (fun i => y (σ i)) = ybar1 (fun k => ζ (σ.symm k)) y := by
  unfold ybar1
  rw [nTreat_comp σ.symm ζ]
  congr 1
  exact reindex σ ζ y (fun b x => zr b * x)

lemma ybar0_perm (σ : Equiv.Perm (Fin N)) (ζ : Fin N → Bool) (y : Fin N → ℝ) :
    ybar0 ζ (fun i => y (σ i)) = ybar0 (fun k => ζ (σ.symm k)) y := by
  unfold ybar0
  rw [nCtrl_comp σ.symm ζ]
  congr 1
  exact reindex σ ζ y (fun b x => (1 - zr b) * x)

lemma gteHat_perm (σ : Equiv.Perm (Fin N)) (ζ : Fin N → Bool) (y : Fin N → ℝ) :
    gteHat ζ (fun i => y (σ i)) = gteHat (fun k => ζ (σ.symm k)) y := by
  unfold gteHat; rw [ybar1_perm, ybar0_perm]

lemma varHat_perm (σ : Equiv.Perm (Fin N)) (ζ : Fin N → Bool) (y : Fin N → ℝ) :
    varHat ζ (fun i => y (σ i)) = varHat (fun k => ζ (σ.symm k)) y := by
  unfold varHat
  rw [ybar1_perm, ybar0_perm, nTreat_comp σ.symm ζ, nCtrl_comp σ.symm ζ]
  congr 2
  · exact reindex σ ζ y (fun b x => zr b * (x - ybar1 (fun k => ζ (σ.symm k)) y) ^ 2)
  · exact reindex σ ζ y (fun b x => (1 - zr b) * (x - ybar0 (fun k => ζ (σ.symm k)) y) ^ 2)

end AA

open InterferenceDecision in
open Classical in
theorem solution {N : ℕ} (Q : Measure (Fin N → ℝ)) [IsProbabilityMeasure Q]
    (hQ : BoundedObs Q) (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    aaCondLaw Q a BothArms2 (fun ζ y => (gteHat ζ y, varHat ζ y)) =
      aaCondLawPerm Q a BothArms2 (fun ζ y => (gteHat ζ y, varHat ζ y)) := by
  unfold aaCondLaw aaCondLawPerm
  congr 1
  set G : (Fin N → Bool) → (Fin N → ℝ) → ℝ × ℝ := fun ζ y => (gteHat ζ y, varHat ζ y) with hG
  set H : (Fin N → Bool) → Measure (ℝ × ℝ) := fun ζ =>
    if BothArms2 ζ then ENNReal.ofReal (bernWeight a ζ) • Q.map (G ζ) else 0 with hH
  have hσ : ∀ σ : Equiv.Perm (Fin N),
      ∑ ζ, (if BothArms2 ζ then ENNReal.ofReal (bernWeight a ζ) •
        Q.map (fun y => G ζ (fun i => y (σ i))) else 0) = ∑ ζ, H ζ := by
    intro σ
    rw [← Equiv.sum_comp (AA.compEquiv σ.symm) H]
    refine Finset.sum_congr rfl fun ζ _ => ?_
    simp only [hH, AA.compEquiv, Equiv.coe_fn_mk, AA.permInv_bothArms2 σ.symm ζ,
      AA.bernWeight_comp]
    congr 3
    funext y
    simp only [hG, AA.gteHat_perm, AA.varHat_perm]
  set c : ENNReal := (Fintype.card (Equiv.Perm (Fin N)) : ENNReal) with hc
  have e : ∀ ζ, (if BothArms2 ζ then ENNReal.ofReal (bernWeight a ζ) •
      (c⁻¹ • ∑ σ : Equiv.Perm (Fin N), Q.map (fun y => G ζ (fun i => y (σ i)))) else 0) =
      c⁻¹ • ∑ σ : Equiv.Perm (Fin N), (if BothArms2 ζ then ENNReal.ofReal (bernWeight a ζ) •
        Q.map (fun y => G ζ (fun i => y (σ i))) else 0) := by
    intro ζ
    split_ifs
    · rw [smul_comm, Finset.smul_sum]
    · simp
  rw [Finset.sum_congr rfl (fun ζ _ => e ζ), ← Finset.smul_sum, Finset.sum_comm]
  simp only [hσ, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ENNReal, smul_smul, ← hc]
  have hc0 : c ≠ 0 := by
    rw [hc]; exact_mod_cast Fintype.card_ne_zero
  have hct : c ≠ ⊤ := by rw [hc]; exact ENNReal.natCast_ne_top _
  rw [ENNReal.inv_mul_cancel hc0 hct, one_smul]
