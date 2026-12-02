-- Prove2me | solution 1 for HardCoreBochner.gap_equiv
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:52:00.788158+00:00
-- url     : https://prove2.me/submissions/bc2dcd99-62bb-49e7-bd38-e8ed8e6787e7

import Definitions.hex_9f.hex_25.Def_HardCoreBochner_IsDownClosedLaw
import Definitions.hex_99.hex_87.Def_HardCoreBochner_gen
import Definitions.hex_2e.hex_cc.Def_HardCoreBochner_ip
import Theorems.hex_4a.hex_18.Thm_HardCoreBochner_lemma_2_1

section
namespace HardCoreBochner

open scoped BigOperators

namespace Dev.Gap

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem gen_const (μ : (V → Bool) → ℝ) (c : ℝ) (σ : V → Bool) : gen μ (fun _ => c) σ = 0 := by
  simp [gen, Dplus, Dminus]

theorem gen_sub_const (μ : (V → Bool) → ℝ) (f : (V → Bool) → ℝ) (m : ℝ) :
    gen μ (fun σ => f σ - m) = gen μ f := by
  funext σ; simp [gen, Dplus, Dminus]

theorem expect_gen (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (f : (V → Bool) → ℝ) :
    expect μ (gen μ f) = 0 := by
  have h := (lemma_2_1 μ hμ (fun _ => 1) f).2
  have e1 : ip μ (fun _ => 1) (gen μ f) = expect μ (gen μ f) := by
    unfold ip expect; simp
  have e2 : ip μ (gen μ (fun _ => 1)) f = 0 := by
    unfold ip expect; simp [gen_const]
  linarith

theorem expect_sub_const (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (f : (V → Bool) → ℝ) (m : ℝ) :
    expect μ (fun σ => f σ - m) = expect μ f - m := by
  unfold expect
  have := hμ.sum_eq_one
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [this]; ring

/-- the Dirichlet form is non-negative -/
theorem dir_nonneg (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (f : (V → Bool) → ℝ) :
    0 ≤ ip μ f (fun σ => -gen μ f σ) := by
  have h := (lemma_2_1 μ hμ f f).1
  have e : ip μ f (fun σ => -gen μ f σ) = -ip μ f (gen μ f) := by
    unfold ip expect; rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro σ _; ring
  rw [e, h]
  apply Finset.sum_nonneg; intro v _
  unfold expect
  apply Finset.sum_nonneg; intro σ _
  refine mul_nonneg (hμ.nonneg σ) ?_
  have hr : 0 ≤ rate μ v σ := by
    unfold rate; split_ifs
    · exact div_nonneg (hμ.nonneg _) (hμ.nonneg _)
    · exact le_rfl
  have : rate μ v σ * Dplus v f σ * Dplus v f σ = rate μ v σ * (Dplus v f σ)^2 := by ring
  show 0 ≤ rate μ v σ * Dplus v f σ * Dplus v f σ
  rw [this]; positivity

theorem ip_nonneg (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (f : (V → Bool) → ℝ) :
    0 ≤ ip μ f f := by
  unfold ip expect
  exact Finset.sum_nonneg (fun σ _ => mul_nonneg (hμ.nonneg σ) (mul_self_nonneg _))

theorem cs (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (f g : (V → Bool) → ℝ) :
    (ip μ f g) ^ 2 ≤ ip μ f f * ip μ g g := by
  unfold ip expect
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun σ => Real.sqrt (μ σ) * f σ) (fun σ => Real.sqrt (μ σ) * g σ)
  have e : ∀ h k : (V → Bool) → ℝ, ∑ σ, μ σ * (h σ * k σ) = ∑ σ, (Real.sqrt (μ σ) * h σ) * (Real.sqrt (μ σ) * k σ) := by
    intro h k; apply Finset.sum_congr rfl; intro σ _
    have := Real.mul_self_sqrt (hμ.nonneg σ)
    calc μ σ * (h σ * k σ) = (Real.sqrt (μ σ) * Real.sqrt (μ σ)) * (h σ * k σ) := by rw [this]
      _ = _ := by ring
  have e2 : ∀ h : (V → Bool) → ℝ, ∑ σ, μ σ * (h σ * h σ) = ∑ σ, (Real.sqrt (μ σ) * h σ) ^ 2 := by
    intro h; rw [e h h]; apply Finset.sum_congr rfl; intro σ _; ring
  rw [e f g, e2 f, e2 g]
  exact h1

theorem key_cs (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (f : (V → Bool) → ℝ) :
    (ip μ f (fun σ => -gen μ f σ)) ^ 2 ≤ var μ f * ip μ (gen μ f) (gen μ f) := by
  set m := expect μ f with hm
  set u : (V → Bool) → ℝ := fun σ => f σ - m with hu
  have hs : var μ f = ip μ u u := by
    unfold var ip; apply congrArg; funext σ; simp only [hu, hm]; ring
  have ha : ip μ u (fun σ => -gen μ f σ) = ip μ f (fun σ => -gen μ f σ) := by
    have := expect_gen μ hμ f
    unfold ip expect at *
    have e : ∀ σ, μ σ * (u σ * -gen μ f σ) = μ σ * (f σ * -gen μ f σ) + m * (μ σ * gen μ f σ) := by
      intro σ; simp only [hu]; ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, one_mul] at *
    rw [this]; ring
  have hb : ip μ (fun σ => -gen μ f σ) (fun σ => -gen μ f σ) = ip μ (gen μ f) (gen μ f) := by
    unfold ip expect; apply Finset.sum_congr rfl; intro σ _; ring
  have := cs μ hμ u (fun σ => -gen μ f σ)
  rw [ha, hb, ← hs] at this
  exact this

theorem gap_of_poincare (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (δ : ℝ)
    (h : ∀ f : (V → Bool) → ℝ, δ * var μ f ≤ ip μ f (fun σ => -gen μ f σ)) (f : (V → Bool) → ℝ) :
    δ * ip μ f (fun σ => -gen μ f σ) ≤ ip μ (gen μ f) (gen μ f) := by
  have ha := dir_nonneg μ hμ f
  have hb := ip_nonneg μ hμ (gen μ f)
  have hs : 0 ≤ var μ f := by
    unfold var expect; exact Finset.sum_nonneg (fun σ _ => mul_nonneg (hμ.nonneg σ) (sq_nonneg _))
  have hc := key_cs μ hμ f
  have hp := h f
  set a := ip μ f (fun σ => -gen μ f σ)
  set s := var μ f
  set b := ip μ (gen μ f) (gen μ f)
  by_cases hδ : δ ≤ 0
  · nlinarith
  · push Not at hδ
    rcases hs.eq_or_lt with hs0 | hs0
    · rw [← hs0] at hc
      have : a = 0 := by nlinarith
      rw [this]; simpa using hb
    · have : δ * a * s ≤ s * b := by nlinarith
      have := le_of_mul_le_mul_right (by linarith : δ * a * s ≤ b * s) hs0
      exact this

end Dev.Gap

end HardCoreBochner
end

section
namespace HardCoreBochner

open scoped BigOperators

namespace Dev.Gap

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem rate_nonneg' (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (v : V) (σ : V → Bool) :
    0 ≤ rate μ v σ := by
  unfold rate; split_ifs
  · exact div_nonneg (hμ.nonneg _) (hμ.nonneg _)
  · exact le_rfl

/-- B(x,y) = -<x, L y> as a weighted sum over pairs (v, σ). -/
theorem B_formula (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (x y : (V → Bool) → ℝ) :
    ip μ x (fun σ => -gen μ y σ) =
      ∑ p : V × (V → Bool), (μ p.2 * rate μ p.1 p.2) * (Dplus p.1 x p.2 * Dplus p.1 y p.2) := by
  have h := (lemma_2_1 μ hμ x y).1
  have e : ip μ x (fun σ => -gen μ y σ) = -ip μ x (gen μ y) := by
    unfold ip expect; rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro σ _; ring
  rw [e, h, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro v _
  unfold expect
  apply Finset.sum_congr rfl; intro σ _; ring

theorem B_nonneg_w (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (p : V × (V → Bool)) :
    0 ≤ μ p.2 * rate μ p.1 p.2 := mul_nonneg (hμ.nonneg _) (rate_nonneg' μ hμ _ _)

theorem cs_gen {ι : Type*} [Fintype ι] (w x y : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * (x i * y i)) ^ 2 ≤ (∑ i, w i * (x i * x i)) * (∑ i, w i * (y i * y i)) := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (w i) * x i) (fun i => Real.sqrt (w i) * y i)
  have e : ∀ h k : ι → ℝ, ∑ i, w i * (h i * k i) = ∑ i, (Real.sqrt (w i) * h i) * (Real.sqrt (w i) * k i) := by
    intro h k; apply Finset.sum_congr rfl; intro i _
    have := Real.mul_self_sqrt (hw i)
    calc w i * (h i * k i) = (Real.sqrt (w i) * Real.sqrt (w i)) * (h i * k i) := by rw [this]
      _ = _ := by ring
  have e2 : ∀ h : ι → ℝ, ∑ i, w i * (h i * h i) = ∑ i, (Real.sqrt (w i) * h i) ^ 2 := by
    intro h; rw [e h h]; apply Finset.sum_congr rfl; intro i _; ring
  rw [e x y, e2 x, e2 y]
  exact h1

theorem B_cs (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (x y : (V → Bool) → ℝ) :
    (ip μ x (fun σ => -gen μ y σ)) ^ 2 ≤
      ip μ x (fun σ => -gen μ x σ) * ip μ y (fun σ => -gen μ y σ) := by
  rw [B_formula μ hμ x y, B_formula μ hμ x x, B_formula μ hμ y y]
  exact cs_gen _ _ _ (B_nonneg_w μ hμ)

/-- locality of gen on the support -/
theorem gen_congr (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (f f' : (V → Bool) → ℝ)
    (h : ∀ τ, 0 < μ τ → f τ = f' τ) (σ : V → Bool) (hσ : 0 < μ σ) : gen μ f σ = gen μ f' σ := by
  unfold gen
  apply Finset.sum_congr rfl; intro v _
  unfold Dplus Dminus
  have hle : Function.update σ v false ≤ σ := by
    intro w; by_cases hw : w = v
    · subst hw; simp
    · simp [Function.update_of_ne hw]
  have h1 : f (Function.update σ v false) = f' (Function.update σ v false) := h _ (hμ.downClosed _ _ hle hσ)
  have h2 : f σ = f' σ := h _ hσ
  rw [h1, h2]
  by_cases hr : rate μ v σ = 0
  · rw [hr]; ring
  · have : 0 < μ (Function.update σ v true) := by
      by_contra hc; apply hr; unfold rate; rw [if_neg]; intro hh; exact hc hh.2
    rw [h _ this]

theorem ip_congr (μ : (V → Bool) → ℝ) (f g f' g' : (V → Bool) → ℝ)
    (h : ∀ σ, 0 < μ σ → f σ = f' σ ∧ g σ = g' σ) (hμ : IsDownClosedLaw μ) : ip μ f g = ip μ f' g' := by
  unfold ip expect
  apply Finset.sum_congr rfl; intro σ _
  by_cases hp : 0 < μ σ
  · obtain ⟨h1, h2⟩ := h σ hp; show μ σ * (f σ * g σ) = μ σ * (f' σ * g' σ); rw [h1, h2]
  · have : μ σ = 0 := le_antisymm (not_lt.mp hp) (hμ.nonneg _)
    rw [this]; simp

end Dev.Gap

end HardCoreBochner
end

section
namespace HardCoreBochner

open scoped BigOperators

namespace Dev.Gap

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem const_of_dir_zero (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (G : (V → Bool) → ℝ)
    (h : ip μ G (fun σ => -gen μ G σ) = 0) :
    ∀ τ, 0 < μ τ → G τ = G (fun _ => false) := by
  rw [B_formula μ hμ G G] at h
  have hnn : ∀ p ∈ (Finset.univ : Finset (V × (V → Bool))),
      0 ≤ (μ p.2 * rate μ p.1 p.2) * (Dplus p.1 G p.2 * Dplus p.1 G p.2) :=
    fun p _ => mul_nonneg (B_nonneg_w μ hμ p) (mul_self_nonneg _)
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h
  have step : ∀ (v : V) (σ : V → Bool), σ v = false → 0 < μ (Function.update σ v true) →
      G (Function.update σ v true) = G σ := by
    intro v σ hv hpos
    have hle : σ ≤ Function.update σ v true := by
      intro w; by_cases hw : w = v
      · subst hw; simp [hv]
      · simp [Function.update_of_ne hw]
    have hσ : 0 < μ σ := hμ.downClosed _ _ hle hpos
    have hr : 0 < rate μ v σ := by
      unfold rate; rw [if_pos ⟨hv, hpos⟩]; exact div_pos hpos hσ
    have := h0 (v, σ) (Finset.mem_univ _)
    simp only at this
    have hw : 0 < μ σ * rate μ v σ := mul_pos hσ hr
    have h2 : Dplus v G σ * Dplus v G σ = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hw.ne'
      · exact h
    have : Dplus v G σ = 0 := mul_self_eq_zero.mp h2
    unfold Dplus at this; linarith
  intro τ
  induction' hk : (Finset.univ.filter fun w : V => τ w = true).card using Nat.strong_induction_on with k ih generalizing τ
  intro hτ
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst hk0
    have : τ = fun _ => false := by
      funext w
      by_contra hw
      have hw' : τ w = true := by simpa using hw
      have : w ∈ Finset.univ.filter fun w : V => τ w = true := by simp [hw']
      rw [Finset.card_eq_zero] at hk
      rw [hk] at this; simp at this
    rw [this]
  · obtain ⟨v, hv⟩ : ∃ v, τ v = true := by
      by_contra hc; push Not at hc
      have : (Finset.univ.filter fun w : V => τ w = true) = ∅ := by
        ext w; simp [hc w]
      rw [this] at hk; simp at hk; omega
    set τ' := Function.update τ v false with hτ'
    have hle : τ' ≤ τ := by
      intro w; by_cases hw : w = v
      · subst hw; simp [hτ']
      · simp [hτ', Function.update_of_ne hw]
    have hτ'pos : 0 < μ τ' := hμ.downClosed _ _ hle hτ
    have hup : Function.update τ' v true = τ := by
      rw [hτ']; funext w; by_cases hw : w = v
      · subst hw; simp [hv]
      · simp [Function.update_of_ne hw]
    have hcard : (Finset.univ.filter fun w : V => τ' w = true).card < k := by
      rw [← hk]
      apply Finset.card_lt_card
      refine ⟨?_, ?_⟩
      · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        have := hle w; rw [hw] at this
        revert this; cases τ w <;> simp
      · intro hsub
        have : v ∈ Finset.univ.filter fun w : V => τ w = true := by simp [hv]
        have := hsub this
        simp [hτ'] at this
    have := step v τ' (by simp [hτ']) (by rw [hup]; exact hτ)
    rw [hup] at this
    rw [this]
    exact ih _ hcard τ' rfl hτ'pos

end Dev.Gap

end HardCoreBochner
end

section
namespace HardCoreBochner

open scoped BigOperators

namespace Dev.Gap

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev XS (μ : (V → Bool) → ℝ) := {σ : V → Bool // 0 < μ σ}

noncomputable instance (μ : (V → Bool) → ℝ) : Fintype (XS μ) := Fintype.ofFinite _

noncomputable def extF (μ : (V → Bool) → ℝ) (g : XS μ → ℝ) : (V → Bool) → ℝ :=
  fun τ => if h : 0 < μ τ then g ⟨τ, h⟩ else 0

theorem gen_add (μ : (V → Bool) → ℝ) (f g : (V → Bool) → ℝ) : gen μ (f + g) = gen μ f + gen μ g := by
  funext σ; simp only [gen, Dplus, Dminus, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro v _; ring

theorem gen_smul (μ : (V → Bool) → ℝ) (c : ℝ) (f : (V → Bool) → ℝ) : gen μ (c • f) = c • gen μ f := by
  funext σ; simp only [gen, Dplus, Dminus, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro v _; ring

theorem extF_add (μ : (V → Bool) → ℝ) (g h : XS μ → ℝ) : extF μ (g + h) = extF μ g + extF μ h := by
  funext τ; by_cases h : 0 < μ τ <;> simp [extF, h]

theorem extF_smul (μ : (V → Bool) → ℝ) (c : ℝ) (g : XS μ → ℝ) : extF μ (c • g) = c • extF μ g := by
  funext τ; by_cases h : 0 < μ τ <;> simp [extF, h]

noncomputable def Tlin (μ : (V → Bool) → ℝ) : (XS μ → ℝ) →ₗ[ℝ] (XS μ → ℝ) where
  toFun g := fun σ => -gen μ (extF μ g) σ.1
  map_add' g h := by
    funext σ; simp [extF_add, gen_add]; ring
  map_smul' c g := by
    funext σ; simp [extF_smul, gen_smul]

theorem sumX (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (F : (V → Bool) → ℝ) :
    ∑ σ : XS μ, μ σ.1 * F σ.1 = ∑ σ, μ σ * F σ := by
  have : ∑ σ, μ σ * F σ = ∑ σ ∈ Finset.univ.filter (fun σ => 0 < μ σ), μ σ * F σ := by
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro σ _
    by_cases hp : 0 < μ σ
    · simp [hp]
    · have : μ σ = 0 := le_antisymm (not_lt.mp hp) (hμ.nonneg _)
      simp [hp, this]
  rw [this]
  exact (Finset.sum_subtype (Finset.univ.filter (fun σ => 0 < μ σ)) (p := fun σ => 0 < μ σ) (by simp) (fun σ => μ σ * F σ)).symm

noncomputable def phi (μ : (V → Bool) → ℝ) : (XS μ → ℝ) →ₗ[ℝ] ℝ :=
  ∑ σ : XS μ, μ σ.1 • (LinearMap.proj σ : (XS μ → ℝ) →ₗ[ℝ] ℝ)

theorem phi_apply (μ : (V → Bool) → ℝ) (g : XS μ → ℝ) : phi μ g = ∑ σ : XS μ, μ σ.1 * g σ := by
  simp [phi, LinearMap.sum_apply]

theorem extF_apply (μ : (V → Bool) → ℝ) (g : XS μ → ℝ) (σ : XS μ) : extF μ g σ.1 = g σ := by
  simp [extF, σ.2]

theorem phi_T (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (g : XS μ → ℝ) : phi μ (Tlin μ g) = 0 := by
  rw [phi_apply]
  have := sumX μ hμ (fun σ => -gen μ (extF μ g) σ)
  have h2 : ∑ σ, μ σ * -gen μ (extF μ g) σ = -expect μ (gen μ (extF μ g)) := by
    unfold expect; rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro σ _; ring
  rw [h2, expect_gen μ hμ] at this
  simpa [Tlin] using this

theorem Tlin_inj (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (g : XS μ → ℝ) (hg : phi μ g = 0)
    (hT : Tlin μ g = 0) : g = 0 := by
  set G := extF μ g with hG
  have hgen : ∀ σ, 0 < μ σ → gen μ G σ = 0 := by
    intro σ hσ
    have := congrFun hT ⟨σ, hσ⟩
    simp [Tlin] at this; exact this
  have hdir : ip μ G (fun σ => -gen μ G σ) = 0 := by
    unfold ip expect; apply Finset.sum_eq_zero; intro σ _
    by_cases hp : 0 < μ σ
    · simp [hgen σ hp]
    · have : μ σ = 0 := le_antisymm (not_lt.mp hp) (hμ.nonneg _)
      simp [this]
  have hc := const_of_dir_zero μ hμ G hdir
  set c := G (fun _ => false)
  have hgc : ∀ σ : XS μ, g σ = c := by
    intro σ; rw [← extF_apply μ g σ]; exact hc σ.1 σ.2
  have : phi μ g = c := by
    rw [phi_apply]
    have e : ∀ σ : XS μ, μ σ.1 * g σ = μ σ.1 * (fun _ => c) σ.1 := fun σ => by simp [hgc σ]
    simp only [e]
    rw [sumX μ hμ (fun _ => c)]
    have : ∑ σ, μ σ * c = c := by
      rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul]
    simpa using this
  have hc0 : c = 0 := by rw [← this]; exact hg
  funext σ; rw [hgc σ, hc0]; rfl

theorem exists_inv (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (u : (V → Bool) → ℝ)
    (hu : expect μ u = 0) : ∃ g : (V → Bool) → ℝ, ∀ σ, 0 < μ σ → -gen μ g σ = u σ := by
  let N := LinearMap.ker (phi μ)
  have hmap : ∀ x ∈ N, Tlin μ x ∈ N := fun x _ => phi_T μ hμ x
  let T' : N →ₗ[ℝ] N := (Tlin μ).restrict hmap
  have hinj : Function.Injective T' := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : Tlin μ x.1 = 0 := by
      have := congrArg Subtype.val hx; simpa [T'] using this
    exact Subtype.ext (Tlin_inj μ hμ x.1 x.2 h1)
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  have hu' : (fun σ : XS μ => u σ.1) ∈ N := by
    show phi μ _ = 0
    rw [phi_apply, sumX μ hμ u]; simpa [expect] using hu
  obtain ⟨x, hx⟩ := hsurj ⟨_, hu'⟩
  refine ⟨extF μ x.1, fun σ hσ => ?_⟩
  have := congrArg Subtype.val hx
  have := congrFun this ⟨σ, hσ⟩
  simpa [T', Tlin] using this

end Dev.Gap

end HardCoreBochner
end

section
namespace HardCoreBochner

open scoped BigOperators

namespace Dev.Gap

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem ip_sub_const_dir (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (f : (V → Bool) → ℝ) :
    ip μ (fun σ => f σ - expect μ f) (fun σ => -gen μ f σ) = ip μ f (fun σ => -gen μ f σ) := by
  set m := expect μ f with hm
  have := expect_gen μ hμ f
  unfold ip expect at *
  have e : ∀ σ, μ σ * ((f σ - m) * -gen μ f σ) = μ σ * (f σ * -gen μ f σ) + m * (μ σ * gen μ f σ) := by
    intro σ; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, one_mul] at *
  rw [this]; ring

theorem var_eq (μ : (V → Bool) → ℝ) (f : (V → Bool) → ℝ) :
    var μ f = ip μ (fun σ => f σ - expect μ f) (fun σ => f σ - expect μ f) := by
  unfold var ip; apply congrArg; funext σ; ring

theorem poincare_of_gap (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (δ : ℝ)
    (hT : ∀ f : (V → Bool) → ℝ, δ * ip μ f (fun σ => -gen μ f σ) ≤ ip μ (gen μ f) (gen μ f))
    (f : (V → Bool) → ℝ) : δ * var μ f ≤ ip μ f (fun σ => -gen μ f σ) := by
  have ha := dir_nonneg μ hμ f
  have hs0 : 0 ≤ var μ f := by
    unfold var expect; exact Finset.sum_nonneg (fun σ _ => mul_nonneg (hμ.nonneg σ) (sq_nonneg _))
  by_cases hδ : δ ≤ 0
  · nlinarith
  push Not at hδ
  set m := expect μ f with hm
  set u : (V → Bool) → ℝ := fun σ => f σ - m with hu
  have hum : expect μ u = 0 := by rw [hu, expect_sub_const μ hμ f m, hm]; ring
  obtain ⟨g, hg⟩ := exists_inv μ hμ u hum
  set h : (V → Bool) → ℝ := fun σ => -gen μ g σ with hh
  have hhu : ∀ σ, 0 < μ σ → h σ = u σ := fun σ hσ => hg σ hσ
  have hs : var μ f = ip μ h h := by
    rw [var_eq]
    exact (ip_congr μ h h u u (fun σ hσ => ⟨hhu σ hσ, hhu σ hσ⟩) hμ).symm
  have hB : ip μ g (fun σ => -gen μ h σ) = ip μ h h := by
    have := (lemma_2_1 μ hμ g h).2
    have e1 : ip μ g (fun σ => -gen μ h σ) = -ip μ g (gen μ h) := by
      unfold ip expect; rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro σ _; ring
    have e2 : ip μ h h = -ip μ (gen μ g) h := by
      unfold ip expect; rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro σ _; simp only [hh]; ring
    rw [e1, e2, this]
  have hcs := B_cs μ hμ g h
  have hgg : ip μ (gen μ g) (gen μ g) = ip μ h h := by
    unfold ip expect; apply Finset.sum_congr rfl; intro σ _; simp only [hh]; ring
  have hTg := hT g
  rw [hgg] at hTg
  have hhh : ip μ h (fun σ => -gen μ h σ) = ip μ f (fun σ => -gen μ f σ) := by
    have h1 : ip μ h (fun σ => -gen μ h σ) = ip μ u (fun σ => -gen μ u σ) :=
      ip_congr μ h _ u _ (fun σ hσ => ⟨hhu σ hσ, by rw [gen_congr μ hμ h u (fun τ hτ => hhu τ hτ) σ hσ]⟩) hμ
    rw [h1]
    have : gen μ u = gen μ f := gen_sub_const μ f m
    rw [this]
    exact ip_sub_const_dir μ hμ f
  rw [hB, hhh] at hcs
  have he := dir_nonneg μ hμ g
  set e := ip μ g (fun σ => -gen μ g σ)
  set s := ip μ h h
  set a := ip μ f (fun σ => -gen μ f σ)
  rw [hs]
  have hs0' : 0 ≤ s := by rw [← hs]; exact hs0
  rcases hs0'.eq_or_lt with h0 | hpos
  · rw [← h0]; simpa using ha
  · by_contra hcon
    push Not at hcon
    nlinarith [mul_le_mul_of_nonneg_right hTg ha, mul_pos hpos (by linarith : 0 < δ * s - a)]

end Dev.Gap

theorem chk_gap_equiv {V : Type*} [Fintype V] [DecidableEq V] (μ : (V → Bool) → ℝ)
    (hμ : IsDownClosedLaw μ) (δ : ℝ) :
    (∀ f : (V → Bool) → ℝ, δ * ip μ f (fun σ => -gen μ f σ) ≤ ip μ (gen μ f) (gen μ f)) ↔
      ∀ f : (V → Bool) → ℝ, δ * var μ f ≤ ip μ f (fun σ => -gen μ f σ) :=
  ⟨Dev.Gap.poincare_of_gap μ hμ δ, Dev.Gap.gap_of_poincare μ hμ δ⟩

end HardCoreBochner
end

theorem solution : type_of% @HardCoreBochner.chk_gap_equiv := @HardCoreBochner.chk_gap_equiv
