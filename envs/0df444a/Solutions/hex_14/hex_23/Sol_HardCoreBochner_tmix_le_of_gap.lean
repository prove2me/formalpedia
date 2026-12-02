-- Prove2me | solution 1 for HardCoreBochner.tmix_le_of_gap
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:06:08.591151+00:00
-- url     : https://prove2.me/submissions/1696f8b1-b65a-45a9-b8b4-45091a6983e8

import Definitions.hex_9f.hex_25.Def_HardCoreBochner_IsDownClosedLaw
import Definitions.hex_99.hex_87.Def_HardCoreBochner_gen
import Definitions.hex_2e.hex_cc.Def_HardCoreBochner_ip
import Definitions.hex_60.hex_1a.Def_HardCoreBochner_pinGen
import Definitions.hex_f4.hex_25.Def_mm_mcmc
import Definitions.hex_fa.hex_d0.Def_HardCoreBochner_dirP
import Definitions.hex_64.hex_9f.Def_HardCoreBochner_rmax
import Definitions.hex_14.hex_bd.Def_mm_coupling
import Definitions.hex_95.hex_27.Def_HardCoreBochner_Mmat
import Definitions.hex_17.hex_67.Def_HardCoreBochner_avail
import Definitions.hex_75.hex_b7.Def_mm_mixing
import Definitions.hex_13.hex_d2.Def_HardCoreBochner_muMin
import Definitions.hex_7f.hex_b4.Def_HardCoreBochner_hcChain

section
namespace HardCoreBochner.Dev.Base

open scoped BigOperators
open HardCoreBochner

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem sum_split (v : V) (F : (V → Bool) → ℝ) :
    ∑ σ, F σ = ∑ σ, (if σ v = false then F σ + F (Function.update σ v true) else 0) := by
  have h1 : ∑ σ, F σ = ∑ σ, (if σ v = false then F σ else 0) + ∑ σ, (if σ v = false then 0 else F σ) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro σ _; split_ifs <;> simp
  have h2 : ∑ σ, (if σ v = false then (0:ℝ) else F σ) = ∑ σ, (if σ v = false then F (Function.update σ v true) else 0) := by
    have e : ∑ σ, (if σ v = false then (0:ℝ) else F σ) = ∑ σ, (if ¬ (σ v = false) then F σ else 0) := by
      apply Finset.sum_congr rfl; intro σ _; split_ifs <;> simp_all
    rw [e, ← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij' (fun σ _ => Function.update σ v false) (fun σ _ => Function.update σ v true) ?_ ?_ ?_ ?_ ?_
    · intro σ _; simp
    · intro σ _; simp
    · intro σ hσ; simp at hσ; funext w; by_cases hw : w = v
      · subst hw; simp [hσ]
      · simp [Function.update_of_ne hw]
    · intro σ hσ; simp at hσ; funext w; by_cases hw : w = v
      · subst hw; simp [hσ]
      · simp [Function.update_of_ne hw]
    · intro σ hσ; simp at hσ; congr 1; funext w; by_cases hw : w = v
      · subst hw; simp [hσ]
      · simp [Function.update_of_ne hw]
  rw [h1, h2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro σ _; split_ifs <;> simp

end HardCoreBochner.Dev.Base
end

section
namespace HardCoreBochner.Dev.Cmp

open scoped BigOperators
open Matrix
open HardCoreBochner HardCoreBochner.Dev.Base

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem filter_eq (σ : V → Bool) (v : V) :
    Finset.univ.filter (fun z : V → Bool => ∀ w : V, w ≠ v → z w = σ w) =
      {Function.update σ v true, Function.update σ v false} := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    cases hz : z v
    · right; funext w; by_cases hw : w = v
      · subst hw; simp [hz]
      · simp [Function.update_of_ne hw, h w hw]
    · left; funext w; by_cases hw : w = v
      · subst hw; simp [hz]
      · simp [Function.update_of_ne hw, h w hw]
  · rintro (h | h) w hw <;> simp [h, Function.update_of_ne hw]

theorem ne_tf (σ : V → Bool) (v : V) : Function.update σ v true ≠ Function.update σ v false := by
  intro h; have := congrFun h v; simp at this

theorem glauber_apply (μ : (V → Bool) → ℝ) (f : (V → Bool) → ℝ) (σ : V → Bool) :
    (MarkovMixing.glauber μ *ᵥ f) σ =
      (Fintype.card V : ℝ)⁻¹ * ∑ v : V,
        (μ (Function.update σ v true) * f (Function.update σ v true) +
          μ (Function.update σ v false) * f (Function.update σ v false)) /
        (μ (Function.update σ v true) + μ (Function.update σ v false)) := by
  simp only [Matrix.mulVec, dotProduct, MarkovMixing.glauber]
  simp only [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  rw [filter_eq σ v, Finset.sum_pair (ne_tf σ v)]
  have : ∀ i : V → Bool, (if ∀ (w : V), w ≠ v → i w = σ w then μ i / (μ (Function.update σ v true) + μ (Function.update σ v false)) else 0) * f i =
      if ∀ (w : V), w ≠ v → i w = σ w then μ i * f i / (μ (Function.update σ v true) + μ (Function.update σ v false)) else 0 := by
    intro i; split_ifs <;> ring
  simp only [this]
  rw [← Finset.sum_filter, filter_eq σ v, Finset.sum_pair (ne_tf σ v)]
  ring

end HardCoreBochner.Dev.Cmp
end

section
namespace HardCoreBochner.Dev.HCM

open scoped BigOperators
open HardCoreBochner MarkovMixing

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem hc_empty : IsHardcore G (fun _ => false) := by
  intro v w _ h; simp at h

theorem Z_pos (lam : ℝ) (hlam : 0 < lam) : 0 < ∑ τ : V → Bool, hardcoreWeight G lam τ := by
  have hnn : ∀ τ, 0 ≤ hardcoreWeight G lam τ := by
    intro τ; unfold hardcoreWeight; split_ifs
    · positivity
    · exact le_rfl
  have h1 : hardcoreWeight G lam (fun _ => false) = 1 := by
    unfold hardcoreWeight; rw [if_pos (hc_empty G)]; simp
  calc (0:ℝ) < hardcoreWeight G lam (fun _ => false) := by rw [h1]; norm_num
    _ ≤ _ := Finset.single_le_sum (fun τ _ => hnn τ) (Finset.mem_univ _)

theorem w_pos (lam : ℝ) (hlam : 0 < lam) (σ : V → Bool) (h : IsHardcore G σ) :
    0 < hardcoreWeight G lam σ := by
  unfold hardcoreWeight; rw [if_pos h]; positivity

theorem mu_pos_iff (lam : ℝ) (hlam : 0 < lam) (σ : V → Bool) :
    0 < hardcoreDist G lam σ ↔ IsHardcore G σ := by
  unfold hardcoreDist
  constructor
  · intro h; by_contra hc
    unfold hardcoreWeight at h; rw [if_neg hc] at h; simp at h
  · intro h; exact div_pos (w_pos G lam hlam σ h) (Z_pos G lam hlam)

theorem mu_nonneg (lam : ℝ) (hlam : 0 < lam) (σ : V → Bool) : 0 ≤ hardcoreDist G lam σ := by
  by_cases h : IsHardcore G σ
  · exact ((mu_pos_iff G lam hlam σ).2 h).le
  · unfold hardcoreDist hardcoreWeight; rw [if_neg h]; simp only [zero_div]; exact le_rfl

theorem downClosed (lam : ℝ) (hlam : 0 < lam) : IsDownClosedLaw (hardcoreDist G lam) := by
  refine ⟨mu_nonneg G lam hlam, ?_, ?_⟩
  · unfold hardcoreDist
    rw [← Finset.sum_div]
    exact div_self (Z_pos G lam hlam).ne'
  · intro σ τ hle hpos
    rw [mu_pos_iff G lam hlam] at hpos ⊢
    intro a b hab ⟨ha, hb⟩
    apply hpos a b hab
    have h1 := hle a; have h2 := hle b
    rw [ha] at h1; rw [hb] at h2
    exact ⟨by revert h1; cases σ a <;> simp, by revert h2; cases σ b <;> simp⟩

end HardCoreBochner.Dev.HCM

namespace HardCoreBochner

open scoped BigOperators

end HardCoreBochner
end

section
namespace HardCoreBochner

open scoped BigOperators
open Matrix HardCoreBochner.Dev.Cmp

namespace Dev.Mix

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem glauber_zero (μ : (V → Bool) → ℝ) (x y : V → Bool) (hy : μ y = 0) :
    MarkovMixing.glauber μ x y = 0 := by
  unfold MarkovMixing.glauber
  simp [hy]

end Dev.Mix

end HardCoreBochner
end

section
namespace HardCoreBochner

open scoped BigOperators
open Matrix HardCoreBochner.Dev.Cmp HardCoreBochner.Dev.Base

namespace Dev.Mix

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def ell (μ : (V → Bool) → ℝ) (x : (V → Bool) → ℝ) (p : V × (V → Bool)) : ℝ :=
  μ (Function.update p.2 p.1 true) * x (Function.update p.2 p.1 true) + μ p.2 * x p.2

noncomputable def wgt (μ : (V → Bool) → ℝ) (p : V × (V → Bool)) : ℝ :=
  if p.2 p.1 = false then (Fintype.card V : ℝ)⁻¹ / (μ (Function.update p.2 p.1 true) + μ p.2) else 0

theorem wgt_nonneg (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (p : V × (V → Bool)) : 0 ≤ wgt μ p := by
  unfold wgt; split_ifs
  · exact div_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (add_nonneg (hμ.nonneg _) (hμ.nonneg _))
  · exact le_rfl

theorem Q_formula (μ : (V → Bool) → ℝ) (x y : (V → Bool) → ℝ) :
    ip μ x (MarkovMixing.glauber μ *ᵥ y) =
      ∑ p : V × (V → Bool), wgt μ p * (ell μ x p * ell μ y p) := by
  unfold ip expect
  have hP : ∀ σ, (MarkovMixing.glauber μ *ᵥ y) σ = (Fintype.card V : ℝ)⁻¹ * ∑ v : V,
        (μ (Function.update σ v true) * y (Function.update σ v true) +
          μ (Function.update σ v false) * y (Function.update σ v false)) /
        (μ (Function.update σ v true) + μ (Function.update σ v false)) := fun σ => glauber_apply μ y σ
  simp only [hP]
  rw [Fintype.sum_prod_type]
  have : ∀ σ, μ σ * (x σ * ((Fintype.card V : ℝ)⁻¹ * ∑ v : V,
        (μ (Function.update σ v true) * y (Function.update σ v true) +
          μ (Function.update σ v false) * y (Function.update σ v false)) /
        (μ (Function.update σ v true) + μ (Function.update σ v false)))) =
      ∑ v : V, (Fintype.card V : ℝ)⁻¹ * (μ σ * (x σ * ((μ (Function.update σ v true) * y (Function.update σ v true) +
          μ (Function.update σ v false) * y (Function.update σ v false)) /
        (μ (Function.update σ v true) + μ (Function.update σ v false))))) := by
    intro σ
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v _; ring
  simp only [this]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  rw [sum_split v]
  apply Finset.sum_congr rfl; intro σ _
  unfold wgt ell
  by_cases h : σ v = false
  · simp only [h, if_true]
    have e1 : Function.update (Function.update σ v true) v true = Function.update σ v true := by simp
    have e2 : Function.update (Function.update σ v true) v false = σ := by
      rw [Function.update_idem]; ext w; by_cases hw : w = v
      · subst hw; simp [h]
      · simp [hw]
    have e3 : Function.update σ v false = σ := by
      ext w; by_cases hw : w = v
      · subst hw; simp [h]
      · simp [hw]
    simp only [e1, e2, e3]
    field_simp
    ring
  · simp [h]

theorem ip_comm (μ : (V → Bool) → ℝ) (f g : (V → Bool) → ℝ) : ip μ f g = ip μ g f := by
  unfold ip expect
  apply Finset.sum_congr rfl; intro σ _; beta_reduce; rw [mul_comm (f σ)]

theorem B_symm (μ : (V → Bool) → ℝ) (x y : (V → Bool) → ℝ) :
    ip μ x (MarkovMixing.glauber μ *ᵥ y) = ip μ y (MarkovMixing.glauber μ *ᵥ x) := by
  rw [Q_formula, Q_formula]
  apply Finset.sum_congr rfl; intro p _; rw [mul_comm (ell μ x p)]

theorem selfadj (μ : (V → Bool) → ℝ) (f g : (V → Bool) → ℝ) :
    ip μ f (MarkovMixing.glauber μ *ᵥ g) = ip μ (MarkovMixing.glauber μ *ᵥ f) g := by
  rw [B_symm, ip_comm]

theorem B_self_nonneg (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (x : (V → Bool) → ℝ) :
    0 ≤ ip μ x (MarkovMixing.glauber μ *ᵥ x) := by
  rw [Q_formula]
  apply Finset.sum_nonneg; intro p _
  exact mul_nonneg (wgt_nonneg μ hμ p) (mul_self_nonneg _)

theorem B_cs (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (x y : (V → Bool) → ℝ) :
    (ip μ x (MarkovMixing.glauber μ *ᵥ y)) ^ 2 ≤
      ip μ x (MarkovMixing.glauber μ *ᵥ x) * ip μ y (MarkovMixing.glauber μ *ᵥ y) := by
  rw [Q_formula, Q_formula, Q_formula]
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (V × (V → Bool)))
    (fun p => Real.sqrt (wgt μ p) * ell μ x p) (fun p => Real.sqrt (wgt μ p) * ell μ y p)
  have e : ∀ (a b : ℝ) (w : ℝ), 0 ≤ w → (Real.sqrt w * a) * (Real.sqrt w * b) = w * (a * b) := by
    intro a b w hw
    have := Real.mul_self_sqrt hw
    calc (Real.sqrt w * a) * (Real.sqrt w * b) = (Real.sqrt w * Real.sqrt w) * (a * b) := by ring
      _ = _ := by rw [this]
  have e2 : ∀ (a : ℝ) (w : ℝ), 0 ≤ w → (Real.sqrt w * a) ^ 2 = w * (a * a) := by
    intro a w hw
    have := Real.mul_self_sqrt hw
    calc (Real.sqrt w * a) ^ 2 = (Real.sqrt w * Real.sqrt w) * (a * a) := by ring
      _ = _ := by rw [this]
  simp only [e _ _ _ (wgt_nonneg μ hμ _), e2 _ _ (wgt_nonneg μ hμ _)] at h
  exact h

theorem selfadj_pow (μ : (V → Bool) → ℝ) (t : ℕ) : ∀ (f g : (V → Bool) → ℝ),
    ip μ f ((MarkovMixing.glauber μ ^ t) *ᵥ g) = ip μ ((MarkovMixing.glauber μ ^ t) *ᵥ f) g := by
  induction t with
  | zero => intro f g; simp
  | succ t ih =>
    intro f g
    have h1 : (MarkovMixing.glauber μ ^ (t + 1)) *ᵥ g =
        (MarkovMixing.glauber μ ^ t) *ᵥ (MarkovMixing.glauber μ *ᵥ g) := by
      rw [Matrix.mulVec_mulVec, pow_succ]
    have h2 : (MarkovMixing.glauber μ ^ (t + 1)) *ᵥ f =
        MarkovMixing.glauber μ *ᵥ ((MarkovMixing.glauber μ ^ t) *ᵥ f) := by
      rw [Matrix.mulVec_mulVec, pow_succ']
    rw [h1, h2, ih, selfadj]

end Dev.Mix

end HardCoreBochner
end

section
namespace HardCoreBochner

open scoped BigOperators
open Matrix HardCoreBochner.Dev.Cmp

namespace Dev.Mix

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem rowsum (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) [Nonempty V] (σ : V → Bool)
    (hσ : 0 < μ σ) : (MarkovMixing.glauber μ *ᵥ (fun _ => (1:ℝ))) σ = 1 := by
  rw [glauber_apply]
  have : ∀ v : V, (μ (Function.update σ v true) * 1 + μ (Function.update σ v false) * 1) /
      (μ (Function.update σ v true) + μ (Function.update σ v false)) = 1 := by
    intro v
    have hpos : 0 < μ (Function.update σ v true) + μ (Function.update σ v false) := by
      rcases Bool.eq_false_or_eq_true (σ v) with h | h
      · have : Function.update σ v true = σ := by
          ext w; by_cases hw : w = v
          · subst hw; simp [h]
          · simp [hw]
        rw [this]; exact add_pos_of_pos_of_nonneg hσ (hμ.nonneg _)
      · have : Function.update σ v false = σ := by
          ext w; by_cases hw : w = v
          · subst hw; simp [h]
          · simp [hw]
        rw [this]; exact add_pos_of_nonneg_of_pos (hμ.nonneg _) hσ
    rw [mul_one, mul_one, div_self hpos.ne']
  rw [Finset.sum_congr rfl (fun v _ => this v)]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem Pone (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) [Nonempty V] (t : ℕ) (σ : V → Bool)
    (hσ : 0 < μ σ) : ((MarkovMixing.glauber μ ^ t) *ᵥ (fun _ => (1:ℝ))) σ = 1 := by
  induction t generalizing σ with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have h : ∀ y, MarkovMixing.glauber μ σ y * ((MarkovMixing.glauber μ ^ t) *ᵥ (fun _ => (1:ℝ))) y =
        MarkovMixing.glauber μ σ y * 1 := by
      intro y
      by_cases hy : 0 < μ y
      · rw [ih y hy]
      · have : μ y = 0 := le_antisymm (not_lt.1 hy) (hμ.nonneg y)
        rw [glauber_zero μ σ y this]; simp
    have h0 := rowsum μ hμ σ hσ
    have e1 : (MarkovMixing.glauber μ *ᵥ ((MarkovMixing.glauber μ ^ t) *ᵥ (fun _ => (1:ℝ)))) σ =
        ∑ y, MarkovMixing.glauber μ σ y * ((MarkovMixing.glauber μ ^ t) *ᵥ (fun _ => (1:ℝ))) y := rfl
    have e2 : (MarkovMixing.glauber μ *ᵥ (fun _ => (1:ℝ))) σ =
        ∑ y, MarkovMixing.glauber μ σ y * 1 := rfl
    rw [e1, Finset.sum_congr rfl (fun y _ => h y), ← e2]; exact h0

theorem mean_pres (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) [Nonempty V] (g : (V → Bool) → ℝ) :
    expect μ (MarkovMixing.glauber μ *ᵥ g) = expect μ g := by
  have h1 : ∀ h : (V → Bool) → ℝ, expect μ h = ip μ (fun _ => 1) h := by
    intro h; unfold ip expect; apply Finset.sum_congr rfl; intro σ _; simp
  have h2 : ∀ σ, μ σ * ((MarkovMixing.glauber μ *ᵥ (fun _ => (1:ℝ))) σ) = μ σ := by
    intro σ
    by_cases hσ : 0 < μ σ
    · rw [rowsum μ hμ σ hσ, mul_one]
    · have : μ σ = 0 := le_antisymm (not_lt.1 hσ) (hμ.nonneg σ)
      rw [this]; simp
  rw [h1 (MarkovMixing.glauber μ *ᵥ g), B_symm μ (fun _ => 1) g, h1 g]
  unfold ip expect
  apply Finset.sum_congr rfl; intro σ _
  have := h2 σ
  beta_reduce
  calc μ σ * (g σ * (MarkovMixing.glauber μ *ᵥ fun _ => (1:ℝ)) σ)
      = g σ * (μ σ * (MarkovMixing.glauber μ *ᵥ fun _ => (1:ℝ)) σ) := by ring
    _ = μ σ * (1 * g σ) := by rw [this]; ring

theorem ip_self_nonneg (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (g : (V → Bool) → ℝ) :
    0 ≤ ip μ g g := by
  unfold ip expect
  apply Finset.sum_nonneg; intro σ _
  exact mul_nonneg (hμ.nonneg σ) (mul_self_nonneg _)

theorem rayleigh (μ : (V → Bool) → ℝ) (γ : ℝ)
    (hgap : ∀ f : (V → Bool) → ℝ, γ * var μ f ≤ dirP μ (MarkovMixing.glauber μ) f)
    (g : (V → Bool) → ℝ) (hg : expect μ g = 0) :
    ip μ g (MarkovMixing.glauber μ *ᵥ g) ≤ (1 - γ) * ip μ g g := by
  have h := hgap g
  have hv : var μ g = ip μ g g := by
    unfold var ip; rw [hg]; unfold expect
    apply Finset.sum_congr rfl; intro σ _; ring
  have hd : dirP μ (MarkovMixing.glauber μ) g = ip μ g g - ip μ g (MarkovMixing.glauber μ *ᵥ g) := by
    unfold dirP ip expect
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro σ _; ring
  rw [hv, hd] at h
  linarith

theorem contract (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) [Nonempty V] (γ : ℝ) (hγ : γ ≤ 1)
    (hgap : ∀ f : (V → Bool) → ℝ, γ * var μ f ≤ dirP μ (MarkovMixing.glauber μ) f)
    (g : (V → Bool) → ℝ) (hg : expect μ g = 0) :
    ip μ (MarkovMixing.glauber μ *ᵥ g) (MarkovMixing.glauber μ *ᵥ g) ≤ (1 - γ) ^ 2 * ip μ g g := by
  set P := MarkovMixing.glauber μ with hP
  have hPg : expect μ (P *ᵥ g) = 0 := by rw [hP, mean_pres μ hμ g, hg]
  have hq := rayleigh μ γ hgap g hg
  have hr := rayleigh μ γ hgap (P *ᵥ g) hPg
  have hq0 := B_self_nonneg μ hμ g
  have hr0 := B_self_nonneg μ hμ (P *ᵥ g)
  have hb : ip μ (P *ᵥ g) (P *ᵥ g) = ip μ g (P *ᵥ (P *ᵥ g)) := (selfadj μ g (P *ᵥ g)).symm
  have hcs := B_cs μ hμ g (P *ᵥ g)
  rw [← hb] at hcs
  have hb0 := ip_self_nonneg μ hμ (P *ᵥ g)
  have ha0 := ip_self_nonneg μ hμ g
  set a := ip μ g g
  set b := ip μ (P *ᵥ g) (P *ᵥ g)
  have hc : 0 ≤ 1 - γ := by linarith
  have hca : 0 ≤ (1 - γ) * a := le_trans hq0 hq
  have h1 : b ^ 2 ≤ (1 - γ) * a * ((1 - γ) * b) := by
    calc b ^ 2 ≤ _ := hcs
      _ ≤ ((1 - γ) * a) * ip μ (P *ᵥ g) (P *ᵥ (P *ᵥ g)) := mul_le_mul_of_nonneg_right hq hr0
      _ ≤ _ := mul_le_mul_of_nonneg_left hr hca
  rcases hb0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have : b * b ≤ ((1 - γ) ^ 2 * a) * b := by nlinarith
    exact le_of_mul_le_mul_right this hpos

theorem iter (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) [Nonempty V] (γ : ℝ) (hγ : γ ≤ 1)
    (hgap : ∀ f : (V → Bool) → ℝ, γ * var μ f ≤ dirP μ (MarkovMixing.glauber μ) f)
    (f : (V → Bool) → ℝ) (hf : expect μ f = 0) (t : ℕ) :
    expect μ ((MarkovMixing.glauber μ ^ t) *ᵥ f) = 0 ∧
    ip μ ((MarkovMixing.glauber μ ^ t) *ᵥ f) ((MarkovMixing.glauber μ ^ t) *ᵥ f) ≤
      ((1 - γ) ^ 2) ^ t * ip μ f f := by
  induction t with
  | zero => simpa using hf
  | succ t ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have e : (MarkovMixing.glauber μ ^ (t + 1)) *ᵥ f =
        MarkovMixing.glauber μ *ᵥ ((MarkovMixing.glauber μ ^ t) *ᵥ f) := by
      rw [Matrix.mulVec_mulVec, pow_succ']
    rw [e]
    refine ⟨by rw [mean_pres μ hμ, ih1], ?_⟩
    calc _ ≤ (1 - γ) ^ 2 * ip μ ((MarkovMixing.glauber μ ^ t) *ᵥ f) ((MarkovMixing.glauber μ ^ t) *ᵥ f) :=
          contract μ hμ γ hγ hgap _ ih1
      _ ≤ (1 - γ) ^ 2 * (((1 - γ) ^ 2) ^ t * ip μ f f) :=
          mul_le_mul_of_nonneg_left ih2 (sq_nonneg _)
      _ = _ := by rw [pow_succ]; ring

end Dev.Mix

end HardCoreBochner
end

section
namespace HardCoreBochner

open scoped BigOperators
open Matrix HardCoreBochner.Dev.Cmp

namespace Dev.Mix

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem ip_cs (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (u g : (V → Bool) → ℝ) :
    (ip μ u g) ^ 2 ≤ ip μ u u * ip μ g g := by
  unfold ip expect
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (V → Bool))
    (fun σ => Real.sqrt (μ σ) * u σ) (fun σ => Real.sqrt (μ σ) * g σ)
  have e : ∀ (a b : ℝ) (w : ℝ), 0 ≤ w → (Real.sqrt w * a) * (Real.sqrt w * b) = w * (a * b) := by
    intro a b w hw
    have := Real.mul_self_sqrt hw
    calc (Real.sqrt w * a) * (Real.sqrt w * b) = (Real.sqrt w * Real.sqrt w) * (a * b) := by ring
      _ = _ := by rw [this]
  have e2 : ∀ (a : ℝ) (w : ℝ), 0 ≤ w → (Real.sqrt w * a) ^ 2 = w * (a * a) := by
    intro a w hw
    have := Real.mul_self_sqrt hw
    calc (Real.sqrt w * a) ^ 2 = (Real.sqrt w * Real.sqrt w) * (a * a) := by ring
      _ = _ := by rw [this]
  simp only [e _ _ _ (hμ.nonneg _), e2 _ _ (hμ.nonneg _)] at h
  exact h

def dl (x : V → Bool) : (V → Bool) → ℝ := fun y => if y = x then 1 else 0

theorem mulVec_dl (M : Matrix (V → Bool) (V → Bool) ℝ) (a b : V → Bool) :
    (M *ᵥ dl b) a = M a b := by
  simp [Matrix.mulVec, dotProduct, dl]

theorem ip_dl (μ : (V → Bool) → ℝ) (a : V → Bool) (g : (V → Bool) → ℝ) :
    ip μ (dl a) g = μ a * g a := by
  unfold ip expect dl
  simp

theorem entry_rev (μ : (V → Bool) → ℝ) (t : ℕ) (a b : V → Bool) :
    μ a * (MarkovMixing.glauber μ ^ t) a b = μ b * (MarkovMixing.glauber μ ^ t) b a := by
  have h := selfadj_pow μ t (dl a) (dl b)
  rw [ip_dl, mulVec_dl, ← ip_comm, ip_dl, mulVec_dl] at h
  rw [h]

noncomputable def fx (μ : (V → Bool) → ℝ) (x : V → Bool) : (V → Bool) → ℝ :=
  fun y => (μ x)⁻¹ * dl x y - 1

theorem ident (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) [Nonempty V] (x : V → Bool)
    (hx : 0 < μ x) (t : ℕ) (τ : V → Bool) :
    μ τ * ((MarkovMixing.glauber μ ^ t *ᵥ fx μ x) τ) =
      (MarkovMixing.glauber μ ^ t) x τ - μ τ := by
  have e : fx μ x = (μ x)⁻¹ • dl x - (fun _ => (1:ℝ)) := by
    ext y; simp [fx]
  rw [e, Matrix.mulVec_sub, Matrix.mulVec_smul]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_dl]
  have h1 : μ τ * ((MarkovMixing.glauber μ ^ t *ᵥ fun _ => (1:ℝ)) τ) = μ τ := by
    by_cases hτ : 0 < μ τ
    · rw [Pone μ hμ t τ hτ, mul_one]
    · have : μ τ = 0 := le_antisymm (not_lt.1 hτ) (hμ.nonneg τ)
      rw [this]; simp
  have h2 := entry_rev μ t τ x
  calc μ τ * ((μ x)⁻¹ * (MarkovMixing.glauber μ ^ t) τ x - (MarkovMixing.glauber μ ^ t *ᵥ fun _ => (1:ℝ)) τ)
      = (μ x)⁻¹ * (μ τ * (MarkovMixing.glauber μ ^ t) τ x) - μ τ * ((MarkovMixing.glauber μ ^ t *ᵥ fun _ => (1:ℝ)) τ) := by ring
    _ = (MarkovMixing.glauber μ ^ t) x τ - μ τ := by
      rw [h2, h1]; field_simp

theorem fx_mean (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (x : V → Bool) (hx : 0 < μ x) :
    expect μ (fx μ x) = 0 := by
  unfold expect fx dl
  have : ∀ σ, μ σ * ((μ x)⁻¹ * (if σ = x then (1:ℝ) else 0) - 1) =
      (if σ = x then 1 else 0) - μ σ := by
    intro σ
    by_cases h : σ = x
    · subst h; simp; field_simp
    · simp [h]
  simp only [this]
  rw [Finset.sum_sub_distrib, hμ.sum_eq_one]; simp

theorem fx_norm (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (x : V → Bool) (hx : 0 < μ x) :
    ip μ (fx μ x) (fx μ x) ≤ (μ x)⁻¹ := by
  unfold ip expect fx dl
  have : ∀ σ, μ σ * (((μ x)⁻¹ * (if σ = x then (1:ℝ) else 0) - 1) * ((μ x)⁻¹ * (if σ = x then (1:ℝ) else 0) - 1)) =
      μ σ + (if σ = x then ((μ x)⁻¹ - 2) else 0) := by
    intro σ
    by_cases h : σ = x
    · subst h; simp; field_simp; ring
    · simp [h]
  simp only [this]
  rw [Finset.sum_add_distrib, hμ.sum_eq_one]; simp
  linarith [inv_pos.2 hx]

end Dev.Mix

end HardCoreBochner
end

section
namespace HardCoreBochner

open scoped BigOperators
open Matrix HardCoreBochner.Dev.Cmp

namespace Dev.Mix

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem ip_u_u (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (B : Finset (V → Bool)) :
    ip μ (fun y => (if y ∈ B then (1:ℝ) else 0) - ∑ z ∈ B, μ z)
        (fun y => (if y ∈ B then (1:ℝ) else 0) - ∑ z ∈ B, μ z) ≤ 1 / 4 := by
  set m := ∑ z ∈ B, μ z with hm
  have hB : ∑ y, (if y ∈ B then μ y else 0) = m := by
    rw [hm, ← Finset.sum_filter]; congr 1; ext y; simp
  have : ∀ y, μ y * (((if y ∈ B then (1:ℝ) else 0) - m) * ((if y ∈ B then (1:ℝ) else 0) - m)) =
      (if y ∈ B then μ y else 0) * (1 - 2 * m) + μ y * m ^ 2 := by
    intro y; split_ifs <;> ring
  unfold ip expect
  simp only [this]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hB, hμ.sum_eq_one]
  nlinarith [sq_nonneg (m - 1/2)]

theorem tv_core (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) [Nonempty V] (γ : ℝ) (hγ : γ ≤ 1)
    (hgap : ∀ f : (V → Bool) → ℝ, γ * var μ f ≤ dirP μ (MarkovMixing.glauber μ) f)
    (x : V → Bool) (hx : 0 < μ x) (t : ℕ) (B : Finset (V → Bool)) :
    (∑ y ∈ B, ((MarkovMixing.glauber μ ^ t) x y - μ y)) ^ 2 ≤
      1 / 4 * (((1 - γ) ^ 2) ^ t * (μ x)⁻¹) := by
  set g := (MarkovMixing.glauber μ ^ t) *ᵥ fx μ x with hg
  obtain ⟨hg0, hg1⟩ := iter μ hμ γ hγ hgap (fx μ x) (fx_mean μ hμ x hx) t
  have hS : ∑ y ∈ B, ((MarkovMixing.glauber μ ^ t) x y - μ y) = ∑ y ∈ B, μ y * g y := by
    apply Finset.sum_congr rfl; intro y _; rw [hg, ident μ hμ x hx t y]
  have hip : ip μ (fun y => (if y ∈ B then (1:ℝ) else 0) - ∑ z ∈ B, μ z) g =
      ∑ y ∈ B, μ y * g y := by
    have : ∀ y, μ y * (((if y ∈ B then (1:ℝ) else 0) - ∑ z ∈ B, μ z) * g y) =
        (if y ∈ B then μ y * g y else 0) - (∑ z ∈ B, μ z) * (μ y * g y) := by
      intro y; split_ifs <;> ring
    unfold ip
    unfold expect
    simp only [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h0 : ∑ y, μ y * g y = 0 := hg0
    rw [h0, mul_zero, sub_zero, ← Finset.sum_filter]
    congr 1; ext y; simp
  rw [hS, ← hip]
  calc _ ≤ _ := ip_cs μ hμ _ g
    _ ≤ (1 / 4) * (((1 - γ) ^ 2) ^ t * ip μ (fx μ x) (fx μ x)) := by
        apply mul_le_mul (ip_u_u μ hμ B) hg1 (ip_self_nonneg μ hμ g) (by norm_num)
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul_of_nonneg_left (fx_norm μ hμ x hx) (by positivity)

end Dev.Mix

end HardCoreBochner
end

section
namespace HardCoreBochner

open scoped BigOperators
open Matrix HardCoreBochner.Dev.Cmp

namespace Dev.Mix

theorem numerics (γ mm μx L : ℝ) (t : ℕ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hmm : 0 < mm)
    (hmx : mm ≤ μx) (hL : L = Real.log (4 / mm)) (h2 : 2 * γ < L) (ht : L / γ < t + 1) :
    1 / 4 * (((1 - γ) ^ 2) ^ t * μx⁻¹) < 1 / 16 := by
  have hμx : 0 < μx := lt_of_lt_of_le hmm hmx
  have h1 : ((1 - γ) ^ 2) ^ t ≤ Real.exp (-(2 * γ * t)) := by
    have e1 : (1 - γ) ≤ Real.exp (-γ) := by
      have := Real.one_sub_le_exp_neg γ; exact this
    have e2 : (1 - γ) ^ 2 ≤ Real.exp (-γ) ^ 2 := pow_le_pow_left₀ (by linarith) e1 2
    have e3 : ((1 - γ) ^ 2) ^ t ≤ (Real.exp (-γ) ^ 2) ^ t := pow_le_pow_left₀ (by positivity) e2 t
    refine le_trans e3 (le_of_eq ?_)
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have h3 : γ * t > L - γ := by
    have := (div_lt_iff₀ hγ0).1 ht
    nlinarith
  have h4 : Real.exp (-(2 * γ * t)) < mm / 4 := by
    have : -(2 * γ * t) < -L := by nlinarith
    calc Real.exp (-(2 * γ * t)) < Real.exp (-L) := Real.exp_lt_exp.2 this
      _ = mm / 4 := by
        rw [hL, Real.exp_neg, Real.exp_log (by positivity)]
        field_simp
  have h5 : ((1 - γ) ^ 2) ^ t * μx⁻¹ < 1 / 4 := by
    calc ((1 - γ) ^ 2) ^ t * μx⁻¹ ≤ Real.exp (-(2 * γ * t)) * μx⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hμx.le)
      _ < (mm / 4) * μx⁻¹ := mul_lt_mul_of_pos_right h4 (inv_pos.2 hμx)
      _ ≤ 1 / 4 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
        have : mm * μx⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one hμx]; exact hmx
        nlinarith
  linarith

end Dev.Mix

end HardCoreBochner
end

section
namespace HardCoreBochner

open scoped BigOperators
open Matrix

namespace Dev.Tmix

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem sub_pow (lam : ℝ) (hlam : 0 < lam) (t : ℕ) : ∀ σ τ : {σ : V → Bool // MarkovMixing.IsHardcore G σ},
    (hcChain G lam ^ t) σ τ = (MarkovMixing.glauber (MarkovMixing.hardcoreDist G lam) ^ t) σ.1 τ.1 := by
  induction t with
  | zero => intro σ τ; simp [Matrix.one_apply, Subtype.ext_iff]
  | succ t ih =>
    intro σ τ
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    have : ∀ y : {σ : V → Bool // MarkovMixing.IsHardcore G σ},
        (hcChain G lam) σ y * (hcChain G lam ^ t) y τ =
        MarkovMixing.glauber (MarkovMixing.hardcoreDist G lam) σ.1 y.1 *
          (MarkovMixing.glauber (MarkovMixing.hardcoreDist G lam) ^ t) y.1 τ.1 := by
      intro y; rw [ih y τ]; rfl
    simp only [this]
    rw [← Finset.sum_subtype (Finset.univ.filter (MarkovMixing.IsHardcore G)) (by simp)
      (fun y => MarkovMixing.glauber (MarkovMixing.hardcoreDist G lam) σ.1 y *
          (MarkovMixing.glauber (MarkovMixing.hardcoreDist G lam) ^ t) y τ.1)]
    rw [Finset.sum_filter_of_ne]
    intro y _ hy
    by_contra hc
    apply hy
    have : MarkovMixing.hardcoreDist G lam y = 0 := by
      by_contra h0
      exact hc ((Dev.HCM.mu_pos_iff G lam hlam y).1
        (lt_of_le_of_ne (Dev.HCM.mu_nonneg G lam hlam y) (Ne.symm h0)))
    rw [Dev.Mix.glauber_zero _ _ _ this, zero_mul]

theorem muMin_facts (lam : ℝ) (hlam : 0 < lam) [Nonempty V] :
    0 < muMin (MarkovMixing.hardcoreDist G lam) ∧ muMin (MarkovMixing.hardcoreDist G lam) ≤ 1 / 2 ∧
    ∀ x, 0 < MarkovMixing.hardcoreDist G lam x → muMin (MarkovMixing.hardcoreDist G lam) ≤
      MarkovMixing.hardcoreDist G lam x := by
  set μ := MarkovMixing.hardcoreDist G lam with hμdef
  have hμ : IsDownClosedLaw μ := Dev.HCM.downClosed G lam hlam
  have hne : Nonempty {σ : V → Bool // 0 < μ σ} :=
    ⟨⟨fun _ => false, (Dev.HCM.mu_pos_iff G lam hlam _).2 (Dev.HCM.hc_empty G)⟩⟩
  have hle : ∀ x, 0 < μ x → muMin μ ≤ μ x := by
    intro x hx
    exact ciInf_le (Finite.bddBelow_range (fun σ : {σ : V → Bool // 0 < μ σ} => μ σ.1)) ⟨x, hx⟩
  refine ⟨?_, ?_, hle⟩
  · obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun σ : {σ : V → Bool // 0 < μ σ} => μ σ.1)
    unfold muMin; rw [← hi]; exact i.2
  · obtain ⟨v0⟩ := ‹Nonempty V›
    set σ0 : V → Bool := fun _ => false
    set σ1 : V → Bool := Function.update σ0 v0 true
    have h01 : σ0 ≠ σ1 := by
      intro h; have := congrFun h v0; simp [σ0, σ1] at this
    have hc1 : MarkovMixing.IsHardcore G σ1 := by
      intro a b hab ⟨ha, hb⟩
      have ha' : a = v0 := by
        by_contra hne; simp [σ1, Function.update_apply, hne] at ha
      have hb' : b = v0 := by
        by_contra hne; simp [σ1, Function.update_apply, hne] at hb
      exact G.ne_of_adj hab (ha'.trans hb'.symm)
    have p0 : 0 < μ σ0 := (Dev.HCM.mu_pos_iff G lam hlam _).2 (Dev.HCM.hc_empty G)
    have p1 : 0 < μ σ1 := (Dev.HCM.mu_pos_iff G lam hlam _).2 hc1
    have h2 : μ σ0 + μ σ1 ≤ 1 := by
      rw [← hμ.sum_eq_one, ← Finset.sum_pair h01]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hμ.nonneg _)
    have := hle σ0 p0; have := hle σ1 p1
    linarith

theorem main_ne [Nonempty V] (lam δ : ℝ) (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hgap : ∀ f : (V → Bool) → ℝ,
      δ / ((1 + lam) * Fintype.card V) * var (MarkovMixing.hardcoreDist G lam) f ≤
        dirP (MarkovMixing.hardcoreDist G lam)
          (MarkovMixing.glauber (MarkovMixing.hardcoreDist G lam)) f)
    (σ : {σ : V → Bool // MarkovMixing.IsHardcore G σ}) : ∃ t : ℕ,
      (t : ℝ) ≤ (1 + lam) * Fintype.card V * δ⁻¹ *
          Real.log (4 / muMin (MarkovMixing.hardcoreDist G lam)) ∧
        MarkovMixing.tvDist (MarkovMixing.rowDist (hcChain G lam) t σ) (hcLaw G lam) < 1 / 4 := by
  set μ := MarkovMixing.hardcoreDist G lam with hμdef
  have hμ : IsDownClosedLaw μ := Dev.HCM.downClosed G lam hlam
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  set γ : ℝ := δ / ((1 + lam) * Fintype.card V) with hγ
  have hden : 0 < (1 + lam) * (Fintype.card V : ℝ) := by positivity
  have hγ0 : 0 < γ := div_pos hδ0 hden
  have hγ1 : γ < 1 := by
    rw [hγ, div_lt_one hden]; nlinarith
  obtain ⟨hmm, hmm2, hmle⟩ := muMin_facts G lam hlam
  set mm := muMin μ with hmmdef
  set L := Real.log (4 / mm) with hL
  have hL2 : 2 < L := by
    rw [hL, Real.lt_log_iff_exp_lt (by positivity)]
    have : Real.exp 2 < 8 := by
      rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have h8 : (8:ℝ) ≤ 4 / mm := by
      rw [le_div_iff₀ hmm]; linarith
    linarith
  have hLγ : 0 ≤ L / γ := div_nonneg (by linarith) hγ0.le
  refine ⟨⌊L / γ⌋₊, ?_, ?_⟩
  · have h1 := Nat.floor_le hLγ
    refine le_trans h1 (le_of_eq ?_)
    rw [hγ]
    have : (δ:ℝ) ≠ 0 := hδ0.ne'
    field_simp
  · have ht1 : L / γ < (⌊L / γ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    set t := ⌊L / γ⌋₊
    have hx : 0 < μ σ.1 := (Dev.HCM.mu_pos_iff G lam hlam _).2 σ.2
    have hnum := Dev.Mix.numerics γ mm (μ σ.1) L t hγ0 hγ1 hmm (hmle _ hx) hL (by linarith) ht1
    have hcore : ∀ A : Finset {σ : V → Bool // MarkovMixing.IsHardcore G σ},
        |∑ x ∈ A, MarkovMixing.rowDist (hcChain G lam) t σ x - ∑ x ∈ A, hcLaw G lam x| ≤
          Real.sqrt (1 / 4 * (((1 - γ) ^ 2) ^ t * (μ σ.1)⁻¹)) := by
      intro A
      have e : ∑ x ∈ A, MarkovMixing.rowDist (hcChain G lam) t σ x - ∑ x ∈ A, hcLaw G lam x =
          ∑ y ∈ A.map ⟨Subtype.val, Subtype.val_injective⟩,
            ((MarkovMixing.glauber μ ^ t) σ.1 y - μ y) := by
        rw [Finset.sum_map, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro τ _
        simp only [MarkovMixing.rowDist, Function.Embedding.coeFn_mk]
        rw [sub_pow G lam hlam t σ τ]; rfl
      rw [e]
      exact Real.abs_le_sqrt (Dev.Mix.tv_core μ hμ γ hγ1.le hgap σ.1 hx t _)
    have hsup : MarkovMixing.tvDist (MarkovMixing.rowDist (hcChain G lam) t σ) (hcLaw G lam) ≤
        Real.sqrt (1 / 4 * (((1 - γ) ^ 2) ^ t * (μ σ.1)⁻¹)) :=
      ciSup_le hcore
    refine lt_of_le_of_lt hsup ?_
    rw [Real.sqrt_lt' (by norm_num)]
    linarith

theorem main_empty [IsEmpty V] (lam δ : ℝ) (hlam : 0 < lam)
    (σ : {σ : V → Bool // MarkovMixing.IsHardcore G σ}) : ∃ t : ℕ,
      (t : ℝ) ≤ (1 + lam) * Fintype.card V * δ⁻¹ *
          Real.log (4 / muMin (MarkovMixing.hardcoreDist G lam)) ∧
        MarkovMixing.tvDist (MarkovMixing.rowDist (hcChain G lam) t σ) (hcLaw G lam) < 1 / 4 := by
  refine ⟨0, ?_, ?_⟩
  · simp [Fintype.card_eq_zero]
  · have hμ : IsDownClosedLaw (MarkovMixing.hardcoreDist G lam) := Dev.HCM.downClosed G lam hlam
    have hfun : MarkovMixing.rowDist (hcChain G lam) 0 σ = hcLaw G lam := by
      funext τ
      have hsub : σ = τ := Subtype.ext (Subsingleton.elim _ _)
      have h1 := hμ.sum_eq_one
      rw [Fintype.sum_subsingleton _ τ.1] at h1
      simp [MarkovMixing.rowDist, hcLaw, h1, hsub]
    rw [hfun]
    unfold MarkovMixing.tvDist
    have : (⨆ A : Finset {σ : V → Bool // MarkovMixing.IsHardcore G σ},
        |∑ x ∈ A, hcLaw G lam x - ∑ x ∈ A, hcLaw G lam x|) ≤ 0 := by
      apply ciSup_le; intro A; simp
    linarith

end Dev.Tmix

theorem chk_tmix_le_of_gap {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam δ : ℝ) (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hgap : ∀ f : (V → Bool) → ℝ,
      δ / ((1 + lam) * Fintype.card V) * var (MarkovMixing.hardcoreDist G lam) f ≤
        dirP (MarkovMixing.hardcoreDist G lam)
          (MarkovMixing.glauber (MarkovMixing.hardcoreDist G lam)) f) :
    ∀ σ : {σ : V → Bool // MarkovMixing.IsHardcore G σ}, ∃ t : ℕ,
      (t : ℝ) ≤ (1 + lam) * Fintype.card V * δ⁻¹ *
          Real.log (4 / muMin (MarkovMixing.hardcoreDist G lam)) ∧
        MarkovMixing.tvDist (MarkovMixing.rowDist (hcChain G lam) t σ) (hcLaw G lam) < 1 / 4 := by
  intro σ
  rcases isEmpty_or_nonempty V with h | h
  · exact Dev.Tmix.main_empty G lam δ hlam σ
  · exact Dev.Tmix.main_ne G lam δ hlam hδ0 hδ1 hgap σ

end HardCoreBochner
end

theorem solution : type_of% @HardCoreBochner.chk_tmix_le_of_gap := @HardCoreBochner.chk_tmix_le_of_gap
