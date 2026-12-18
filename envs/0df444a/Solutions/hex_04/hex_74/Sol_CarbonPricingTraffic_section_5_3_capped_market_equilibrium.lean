-- Prove2me | solution 1 for CarbonPricingTraffic.section_5_3_capped_market_equilibrium
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:32:12.855491+00:00
-- url     : https://prove2.me/submissions/022833d9-a11c-418c-b2c4-226afd468dc1

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_cd.hex_ea.Thm_CarbonPricingTraffic_lemma_3_1_wardrop_existence

namespace CarbonPricingTraffic.Aux2

open Inst

/-- Lemma 3.1 (one direction): a minimizer of `⟨c, ·⟩` over `F` uses only cheapest paths. -/
lemma vi_wardrop (N : Inst) (c : N.Flow) (x : N.Flow) (hx : x ∈ N.feasible)
    (hmin : ∀ z ∈ N.feasible, ∑ ip, c ip * x ip ≤ ∑ ip, c ip * z ip)
    (i : N.I) (p q : N.P i) (hp : 0 < x ⟨i, p⟩) : c ⟨i, p⟩ ≤ c ⟨i, q⟩ := by
  classical
  by_cases hpq : p = q
  · subst hpq; exact le_refl _
  set t := x ⟨i, p⟩
  let δ : N.Flow := Pi.single (⟨i, q⟩ : N.Path) 1 - Pi.single (⟨i, p⟩ : N.Path) 1
  let z : N.Flow := x + t • δ
  have hne : (⟨i, q⟩ : N.Path) ≠ ⟨i, p⟩ := fun h => hpq (sigma_mk_injective h).symm
  have hzF : z ∈ N.feasible := by
    refine ⟨fun k => ?_, fun i' => ?_⟩
    · simp only [z, δ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      by_cases hk1 : k = ⟨i, q⟩
      · subst hk1; simp [Pi.single_apply, hne]; linarith [hx.1 ⟨i, q⟩]
      · by_cases hk2 : k = ⟨i, p⟩
        · subst hk2; simp [hne.symm, t]
        · simp [Pi.single_apply, hk1, hk2]; exact hx.1 k
    · simp only [z, δ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, hx.2 i']
      have h : ∀ r : N.P i, ∑ p' : N.P i', t * ((Pi.single (⟨i, r⟩ : N.Path) (1 : ℝ) : N.Flow) ⟨i', p'⟩) =
          if i' = i then t else 0 := by
        intro r
        by_cases hi : i' = i
        · subst hi; simp [Pi.single_apply, sigma_mk_injective.eq_iff]
        · simp [Pi.single_apply, hi]
      rw [h q, h p]; ring
  have := hmin z hzF
  have hcz : ∑ ip, c ip * z ip = ∑ ip, c ip * x ip + t * (c ⟨i, q⟩ - c ⟨i, p⟩) := by
    simp only [z, δ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib]
    simp [Pi.single_apply, mul_comm]
  rw [hcz] at this
  by_contra hc
  push Not at hc
  have := mul_neg_of_pos_of_neg hp (sub_neg.2 hc)
  linarith

end CarbonPricingTraffic.Aux2

namespace CarbonPricingTraffic.MEG

open Inst

/-- path sets of the augmented instance: one price commodity with paths `Bool` per class -/
def P' (N : Inst) (J : Type) : N.I ⊕ J → Type
  | .inl i => N.P i
  | .inr _ => Bool

instance instFP (N : Inst) (J : Type) : ∀ o : N.I ⊕ J, Fintype (P' N J o)
  | .inl i => (inferInstance : Fintype (N.P i))
  | .inr _ => (inferInstance : Fintype Bool)

instance instNP (N : Inst) (J : Type) : ∀ o : N.I ⊕ J, Nonempty (P' N J o)
  | .inl i => (inferInstance : Nonempty (N.P i))
  | .inr _ => (inferInstance : Nonempty Bool)

/-- augmented instance with one price commodity of demand `Λ` per class -/
def aug (N : Inst) (J : Type) [Fintype J] (Λ : ℝ) (hΛ : 0 < Λ) : Inst where
  I := N.I ⊕ J
  P := P' N J
  instFintypeP := instFP N J
  instNonemptyP := instNP N J
  d := fun o => Sum.elim N.d (fun _ => Λ) o
  d_pos := by rintro (i | j) <;> simp [hΛ, N.d_pos]

variable {N : Inst} {J : Type} [Fintype J] {Λ : ℝ} {hΛ : 0 < Λ}

def tp (j : J) : (aug N J Λ hΛ).Path := ⟨.inr j, (true : Bool)⟩
def fp (j : J) : (aug N J Λ hΛ).Path := ⟨.inr j, (false : Bool)⟩

def res (z : (aug N J Λ hΛ).Flow) : N.Flow := fun ip => z ⟨.inl ip.1, ip.2⟩

def emb (x : N.Flow) (μ : J → ℝ) : (aug N J Λ hΛ).Flow
  | ⟨.inl i, p⟩ => x ⟨i, p⟩
  | ⟨.inr j, b⟩ => bif (b : Bool) then μ j else Λ - μ j

lemma hsum (f : (aug N J Λ hΛ).Path → ℝ) :
    ∑ ip, f ip = ∑ ip : N.Path, f ⟨.inl ip.1, ip.2⟩ + ∑ j, (f (tp j) + f (fp j)) := by
  rw [Fintype.sum_sigma]
  change ∑ o : N.I ⊕ J, ∑ p : P' N J o, f ⟨o, p⟩ = _
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  change (∑ b : Bool, f ⟨.inr j, b⟩) = _
  rw [Fintype.sum_bool]
  rfl

lemma res_feas {z : (aug N J Λ hΛ).Flow} (hz : z ∈ (aug N J Λ hΛ).feasible) :
    res z ∈ N.feasible :=
  ⟨fun ip => hz.1 _, fun i => hz.2 (.inl i)⟩

lemma emb_feas {x : N.Flow} (hx : x ∈ N.feasible) {μ : J → ℝ} (h0 : ∀ j, 0 ≤ μ j)
    (h1 : ∀ j, μ j ≤ Λ) : emb (hΛ := hΛ) x μ ∈ (aug N J Λ hΛ).feasible := by
  refine ⟨?_, ?_⟩
  · rintro ⟨(i | j), p⟩
    · exact hx.1 _
    · change 0 ≤ bif (p : Bool) then μ j else Λ - μ j
      cases (p : Bool) <;> simp <;> linarith [h0 j, h1 j]
  · rintro (i | j)
    · exact hx.2 i
    · change (∑ b : Bool, bif b then μ j else Λ - μ j) = Λ
      rw [Fintype.sum_bool]; simp

lemma res_cont : Continuous (res (N := N) (J := J) (Λ := Λ) (hΛ := hΛ)) :=
  continuous_pi fun ip => continuous_apply _

/-- costs of the augmented game -/
noncomputable def cost (τ : N.Flow → N.Flow) (g : J → N.Flow → N.Flow) (B : J → ℝ) :
    (aug N J Λ hΛ).Flow → (aug N J Λ hΛ).Flow := fun z ip => match ip with
  | ⟨.inl i, p⟩ => τ (res z) ⟨i, p⟩ + ∑ j, z (tp j) * g j (res z) ⟨i, p⟩
  | ⟨.inr j, b⟩ => bif (b : Bool) then B j - totalExt g j (res z) else 0

lemma cost_cont (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (g : J → N.Flow → N.Flow)
    (hg : ∀ j, ContinuousOn (g j) N.feasible)
    (B : J → ℝ) : ContinuousOn (cost (hΛ := hΛ) τ g B) (aug N J Λ hΛ).feasible := by
  have hmaps : Set.MapsTo (res (hΛ := hΛ)) (aug N J Λ hΛ).feasible N.feasible :=
    fun z hz => res_feas hz
  have hτr : ContinuousOn (fun z => τ (res (hΛ := hΛ) z)) (aug N J Λ hΛ).feasible :=
    hτ.comp res_cont.continuousOn hmaps
  have hgr : ∀ j, ContinuousOn (fun z => g j (res (hΛ := hΛ) z)) (aug N J Λ hΛ).feasible :=
    fun j => (hg j).comp res_cont.continuousOn hmaps
  have hG : ∀ j, ContinuousOn (fun z : (aug N J Λ hΛ).Flow => totalExt g j (res z))
      (aug N J Λ hΛ).feasible := by
    intro j
    unfold Inst.totalExt
    exact continuousOn_finsetSum _ fun ip _ =>
      ((continuous_apply ip).comp_continuousOn (hgr j)).mul
        ((continuous_apply ip).comp res_cont).continuousOn
  refine continuousOn_pi.2 ?_
  rintro ⟨(i | j), p⟩
  · have e : ∀ z, cost (hΛ := hΛ) τ g B z ⟨.inl i, p⟩ =
        τ (res z) ⟨i, p⟩ + ∑ j, z (tp j) * g j (res z) ⟨i, p⟩ := fun z => rfl
    simp only [e]
    have h2 : ContinuousOn (fun z : (aug N J Λ hΛ).Flow => ∑ j, z (tp j) * g j (res z) ⟨i, p⟩)
        (aug N J Λ hΛ).feasible :=
      continuousOn_finsetSum Finset.univ fun j _ =>
        (continuous_apply (tp (hΛ := hΛ) j)).continuousOn.mul
          ((continuous_apply (⟨i, p⟩ : N.Path)).comp_continuousOn (hgr j))
    exact ((continuous_apply (⟨i, p⟩ : N.Path)).comp_continuousOn hτr).add h2
  · have e : ∀ z, cost (hΛ := hΛ) τ g B z ⟨.inr j, p⟩ =
        bif (p : Bool) then B j - totalExt g j (res z) else 0 := fun z => rfl
    simp only [e]
    cases (p : Bool)
    · exact continuousOn_const
    · exact continuousOn_const.sub (hG j)

end CarbonPricingTraffic.MEG

open CarbonPricingTraffic CarbonPricingTraffic.Inst CarbonPricingTraffic.MEG in
theorem solution (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (g : J → N.Flow → N.Flow)
    (hg : ∀ j, ContinuousOn (g j) N.feasible) (B : J → ℝ) (Λ : ℝ) (hΛ : 0 < Λ) :
    ∃ price : J → ℝ, (∀ j, 0 ≤ price j ∧ price j ≤ Λ) ∧ ∃ x ∈ N.WE τ g price,
      ∀ j, (Inst.totalExt g j x < B j → price j = 0) ∧ (B j < Inst.totalExt g j x → price j = Λ) := by
  classical
  set G : J → N.Flow → ℝ := fun j w => Inst.totalExt g j w with hGdef
  obtain ⟨z, hzF, hVI, -⟩ := lemma_3_1_wardrop_existence (aug N J Λ hΛ)
    (cost (hΛ := hΛ) τ g B) (cost_cont τ hτ g hg B)
  set x := res z with hxdef
  set lam : J → ℝ := fun j => z (tp j) with hlamdef
  have hxF : x ∈ N.feasible := res_feas hzF
  have hl0 : ∀ j, 0 ≤ lam j := fun j => hzF.1 (tp j)
  have hdem : ∀ j, z (tp j) + z (fp j) = Λ := by
    intro j
    have h := hzF.2 (.inr j)
    change (∑ b : Bool, z ⟨.inr j, b⟩) = Λ at h
    rw [Fintype.sum_bool] at h
    exact h
  have hlΛ : ∀ j, lam j ≤ Λ := fun j => by linarith [hzF.1 (fp j), hdem j]
  have hsplit : ∀ w : N.Flow, ∑ ip, pricedCost τ g lam x ip * w ip =
      ∑ ip, τ x ip * w ip + ∑ j, lam j * ∑ ip, g j x ip * w ip := by
    intro w
    simp only [pricedCost, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ip _ => by ring
  have hval : ∀ (w : N.Flow) (μ : J → ℝ),
      ∑ ip, cost (hΛ := hΛ) τ g B z ip * emb (hΛ := hΛ) w μ ip =
      ∑ j, (B j - G j x) * μ j + ∑ ip, pricedCost τ g lam x ip * w ip := by
    intro w μ
    rw [hsum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [cost, emb, tp, fp, hGdef, x]
  have hz : z = emb (hΛ := hΛ) x lam := by
    funext ip
    rcases ip with ⟨(i | j), p⟩
    · rfl
    · change z ⟨.inr j, p⟩ = bif (p : Bool) then lam j else Λ - lam j
      cases hp : (p : Bool)
      · have : p = false := hp
        subst this; simp; change z (fp j) = Λ - z (tp j); linarith [hdem j]
      · have : p = true := hp
        subst this; rfl
  have hVI' : ∀ w ∈ N.feasible, ∀ μ : J → ℝ, (∀ j, 0 ≤ μ j) → (∀ j, μ j ≤ Λ) →
      ∑ j, (B j - G j x) * lam j + ∑ ip, pricedCost τ g lam x ip * x ip ≤
      ∑ j, (B j - G j x) * μ j + ∑ ip, pricedCost τ g lam x ip * w ip := by
    intro w hw μ h0 h1
    have h := hVI _ (emb_feas hw h0 h1)
    rw [hval] at h
    have h' := hval x lam
    rw [← hz] at h'
    linarith
  have hWE : x ∈ N.WE τ g lam := by
    refine ⟨hxF, fun i p q hp => ?_⟩
    refine CarbonPricingTraffic.Aux2.vi_wardrop N _ x hxF (fun w hw => ?_) i p q hp
    have := hVI' w hw lam hl0 hlΛ
    linarith
  have hprice : ∀ j, ∀ m, 0 ≤ m → m ≤ Λ → (B j - G j x) * lam j ≤ (B j - G j x) * m := by
    intro j m h0 h1
    have h := hVI' x hxF (Function.update lam j m)
      (fun k => by by_cases hk : k = j <;> simp [Function.update, hk, h0, hl0 k])
      (fun k => by by_cases hk : k = j <;> simp [Function.update, hk, h1, hlΛ k])
    have e : ∑ k, (B k - G k x) * Function.update lam j m k =
        ∑ k, (B k - G k x) * lam k + (B j - G j x) * (m - lam j) := by
      have : ∀ k, (B k - G k x) * Function.update lam j m k =
          (B k - G k x) * lam k + if k = j then (B j - G j x) * (m - lam j) else 0 := by
        intro k
        by_cases hk : k = j
        · subst hk; simp; ring
        · simp [Function.update, hk]
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [e] at h
    nlinarith
  have hviol : ∀ j, B j < G j x → lam j = Λ := by
    intro j hj
    have h := hprice j Λ hΛ.le le_rfl
    have : 0 ≤ lam j - Λ := by
      by_contra hc
      push Not at hc
      nlinarith
    linarith [hlΛ j]
  have hslack : ∀ j, G j x < B j → lam j = 0 := by
    intro j hj
    have h := hprice j 0 le_rfl hΛ.le
    have : lam j ≤ 0 := by nlinarith
    linarith [hl0 j]
  exact ⟨lam, fun j => ⟨hl0 j, hlΛ j⟩, x, hWE, fun j => ⟨hslack j, hviol j⟩⟩
