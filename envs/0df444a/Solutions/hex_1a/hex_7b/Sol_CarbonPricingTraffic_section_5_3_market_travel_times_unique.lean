-- Prove2me | solution 1 for CarbonPricingTraffic.section_5_3_market_travel_times_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:52:14.249137+00:00
-- url     : https://prove2.me/submissions/c669e40e-ad69-4808-afb2-9526287b5bb3

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_1b.hex_01.Thm_CarbonPricingTraffic_section_5_3_market_monotone_uniqueness
import Theorems.hex_8b.hex_42.Thm_CarbonPricingTraffic_section_5_3_market_equilibrium_iff_vi

namespace CarbonPricingTraffic.Aux

open Inst

lemma feasible_closed (N : Inst) : IsClosed N.feasible := by
  have h1 : IsClosed {x : N.Flow | ∀ ip, 0 ≤ x ip} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun ip => isClosed_le continuous_const (continuous_apply ip)
  have h2 : IsClosed {x : N.Flow | ∀ i, ∑ p : N.P i, x ⟨i, p⟩ = N.d i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq
      (continuous_finsetSum _ fun p _ => continuous_apply _) continuous_const
  exact h1.inter h2

lemma feasible_le (N : Inst) {x : N.Flow} (hx : x ∈ N.feasible) (ip : N.Path) :
    x ip ≤ N.d ip.1 := by
  obtain ⟨i, p⟩ := ip
  rw [← hx.2 i]
  exact Finset.single_le_sum (f := fun q : N.P i => x ⟨i, q⟩) (fun q _ => hx.1 ⟨i, q⟩)
    (Finset.mem_univ p)

lemma feasible_compact (N : Inst) : IsCompact N.feasible := by
  refine (isCompact_Icc (a := (0 : N.Flow)) (b := fun ip => N.d ip.1)).of_isClosed_subset
    (feasible_closed N) fun x hx => ⟨fun ip => hx.1 ip, fun ip => feasible_le N hx ip⟩

lemma feasible_nonempty (N : Inst) : N.feasible.Nonempty := by
  classical
  let p0 : ∀ i, N.P i := fun i => Classical.arbitrary _
  refine ⟨fun ip => if ip.2 = p0 ip.1 then N.d ip.1 else 0, fun ip => ?_, fun i => ?_⟩
  · dsimp only; split_ifs
    · exact (N.d_pos _).le
    · exact le_refl _
  · simp

lemma feasible_convex (N : Inst) : Convex ℝ N.feasible := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun ip => ?_, fun i => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 ip)) (mul_nonneg hb (hy.1 ip))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2 i, hy.2 i]
    rw [← add_mul, hab, one_mul]

/-- linear functionals are continuous -/
lemma continuous_lin {N : Inst} (c : N.Flow) : Continuous fun x : N.Flow => ∑ ip, c ip * x ip :=
  continuous_finsetSum _ fun ip _ => continuous_const.mul (continuous_apply ip)

/-- a pairing of converging sequences converges -/
lemma tendsto_pair {κ : Type} [Fintype κ] {c x : ℕ → κ → ℝ} {c₀ x₀ : κ → ℝ}
    (hc : Filter.Tendsto c Filter.atTop (nhds c₀)) (hx : Filter.Tendsto x Filter.atTop (nhds x₀)) :
    Filter.Tendsto (fun n => ∑ ip, c n ip * x n ip) Filter.atTop (nhds (∑ ip, c₀ ip * x₀ ip)) :=
  tendsto_finsetSum _ fun ip _ =>
    ((continuous_apply ip).tendsto _ |>.comp hc).mul ((continuous_apply ip).tendsto _ |>.comp hx)

/-- composition with a function continuous on `F` -/
lemma tendsto_on {N : Inst} {f : N.Flow → N.Flow} (hf : ContinuousOn f N.feasible)
    {x : ℕ → N.Flow} {x₀ : N.Flow} (hxF : ∀ n, x n ∈ N.feasible) (hx₀ : x₀ ∈ N.feasible)
    (hx : Filter.Tendsto x Filter.atTop (nhds x₀)) :
    Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds (f x₀)) :=
  (hf x₀ hx₀).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hx, Filter.Eventually.of_forall hxF⟩)

end CarbonPricingTraffic.Aux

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

namespace CarbonPricingTraffic.Pot

open Filter Topology Set
open Classical

variable {ι : Type} [Fintype ι]
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

lemma grad_apply (Φ : (ι → ℝ) → ℝ) (c : ι → ℝ) (x : ι → ℝ)
    (h : ∀ a, fderivWithin ℝ Φ (Set.Ici 0) x (Pi.single a 1) = c a) (d : ι → ℝ) :
    fderivWithin ℝ Φ (Set.Ici 0) x d = ∑ a, c a * d a := by
  have : d = ∑ a, d a • (Pi.single a (1:ℝ) : ι → ℝ) := by
    ext k; simp [Pi.single_apply]
  conv_lhs => rw [this]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, h, smul_eq_mul, mul_comm]

lemma line_mem {x z : ι → ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ x + t • (z - x) := by
  intro k
  have h1 := hx k; have h2 := hz k
  simp only [Pi.zero_apply] at h1 h2
  simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  nlinarith

lemma slope_tendsto (Φ : (ι → ℝ) → ℝ) (hd : DifferentiableOn ℝ Φ (Set.Ici 0)) {x z : ι → ℝ}
    (hx : 0 ≤ x) (hz : 0 ≤ z) :
    Tendsto (fun t => (Φ (x + t • (z - x)) - Φ x) / t) (𝓝[>] 0)
      (𝓝 (fderivWithin ℝ Φ (Set.Ici 0) x (z - x))) := by
  have hF : HasFDerivWithinAt Φ (fderivWithin ℝ Φ (Ici 0) x) (Ici 0) x :=
    (hd x hx).hasFDerivWithinAt
  have hl : HasDerivWithinAt (fun t : ℝ => x + t • (z - x)) (z - x) (Icc 0 1) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).smul_const (z - x)).const_add x
    simpa using this.hasDerivWithinAt
  have hmaps : MapsTo (fun t : ℝ => x + t • (z - x)) (Icc 0 1) (Ici 0) :=
    fun t ht => line_mem hx hz ht.1 ht.2
  have hc := hF.comp_hasDerivWithinAt_of_eq 0 hl hmaps (by simp)
  rw [hasDerivWithinAt_iff_tendsto_slope] at hc
  have e : Icc (0:ℝ) 1 \ {0} = Ioc 0 1 := by
    ext t; simp only [Set.mem_sdiff, mem_Icc, mem_singleton_iff, mem_Ioc]
    constructor
    · rintro ⟨⟨h0, h1⟩, hne⟩; exact ⟨lt_of_le_of_ne h0 (Ne.symm hne), h1⟩
    · rintro ⟨h0, h1⟩; exact ⟨⟨h0.le, h1⟩, h0.ne'⟩
  rw [e, nhdsWithin_Ioc_eq_nhdsGT one_pos] at hc
  refine hc.congr' (Eventually.of_forall fun t => ?_)
  simp [slope_def_field, Function.comp]

end CarbonPricingTraffic.Pot

namespace CarbonPricingTraffic.Pot2

open Filter Topology Set CarbonPricingTraffic.Pot CarbonPricingTraffic.Aux

variable {N : Inst}

lemma feas_nonneg {x : N.Flow} (hx : x ∈ N.feasible) : (0 : N.Flow) ≤ x := fun ip => hx.1 ip

lemma line_feas {x z : N.Flow} (hx : x ∈ N.feasible) (hz : z ∈ N.feasible) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : x + t • (z - x) ∈ N.feasible := by
  have := feasible_convex N hx hz (sub_nonneg.2 ht1) ht0 (by ring)
  convert this using 1
  ext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

lemma pot_slope {Φ : N.Flow → ℝ} {c : N.Flow → N.Flow} (hΦ : HasPotentialOn N.feasible Φ c)
    {x z : N.Flow} (hx : x ∈ N.feasible) (hz : z ∈ N.feasible) :
    Tendsto (fun t => (Φ (x + t • (z - x)) - Φ x) / t) (𝓝[>] 0)
      (𝓝 (∑ ip, c x ip * (z ip - x ip))) := by
  have := slope_tendsto Φ hΦ.1 (feas_nonneg hx) (feas_nonneg hz)
  rwa [grad_apply Φ (c x) x (hΦ.2 x hx)] at this

lemma ev_Ioc : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT one_pos

lemma pot_grad_le {Φ : N.Flow → ℝ} {c : N.Flow → N.Flow} (hΦ : IsConvexPotential N.feasible Φ c)
    {x z : N.Flow} (hx : x ∈ N.feasible) (hz : z ∈ N.feasible) :
    ∑ ip, c x ip * (z ip - x ip) ≤ Φ z - Φ x := by
  refine le_of_tendsto (pot_slope hΦ.1 hx hz) ?_
  filter_upwards [ev_Ioc] with t ht
  rw [div_le_iff₀ ht.1]
  have hc := hΦ.2.2 (x := x) (y := z) (feas_nonneg hx) (feas_nonneg hz)
    (sub_nonneg.2 ht.2) ht.1.le (by ring)
  have e : (1 - t) • x + t • z = x + t • (z - x) := by
    ext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [e] at hc
  simp only [smul_eq_mul] at hc
  nlinarith

lemma pot_affine {Φ : N.Flow → ℝ} {c : N.Flow → N.Flow} (hΦ : HasPotentialOn N.feasible Φ c)
    (haff : IsAffineOnOrthant Φ) {x z : N.Flow} (hx : x ∈ N.feasible) (hz : z ∈ N.feasible) :
    ∑ ip, c x ip * (z ip - x ip) = Φ z - Φ x := by
  obtain ⟨a, b, hab⟩ := haff
  refine tendsto_nhds_unique (pot_slope hΦ hx hz) (tendsto_const_nhds.congr' ?_)
  filter_upwards [ev_Ioc] with t ht
  have hl : x + t • (z - x) ∈ Ici (0 : N.Flow) :=
    feas_nonneg (line_feas hx hz ht.1.le ht.2)
  rw [hab _ hl, hab _ (feas_nonneg hx), hab _ (feas_nonneg hz)]
  have e : ∑ k, a k * (x + t • (z - x)) k = ∑ k, a k * x k + t * (∑ k, a k * z k - ∑ k, a k * x k) := by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun k _ => by ring
  rw [e, eq_div_iff ht.1.ne']; ring

lemma pot_contOn {Φ : N.Flow → ℝ} {c : N.Flow → N.Flow} (hΦ : HasPotentialOn N.feasible Φ c) :
    ContinuousOn Φ N.feasible :=
  hΦ.1.continuousOn.mono fun x hx => feas_nonneg hx

end CarbonPricingTraffic.Pot2

namespace CarbonPricingTraffic.Aux3

lemma lin_comb {κ : Type} [Fintype κ] (c u v : κ → ℝ) (a b : ℝ) :
    ∑ k, c k * (a * u k + b * v k) = a * ∑ k, c k * u k + b * ∑ k, c k * v k := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

lemma sum_update_mul {κ : Type} [Fintype κ] [DecidableEq κ] (f a : κ → ℝ) (j : κ) (v : ℝ) :
    ∑ k, Function.update f j v k * a k = ∑ k, f k * a k + (v - f j) * a j := by
  have : ∀ k, Function.update f j v k * a k = f k * a k + (if k = j then (v - f j) * a j else 0) := by
    intro k
    by_cases hk : k = j
    · subst hk; simp; ring
    · simp [hk]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma pricedCost_pair {N : Inst} {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (g : J → N.Flow → N.Flow) (price : J → ℝ) (x z : N.Flow) :
    ∑ ip, Inst.pricedCost τ g price x ip * z ip =
      ∑ ip, τ x ip * z ip + ∑ j, price j * ∑ ip, g j x ip * z ip := by
  simp only [Inst.pricedCost, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ip _ => by ring

end CarbonPricingTraffic.Aux3
namespace CarbonPricingTraffic.Aux4

open Inst

lemma wardrop_vi {N : Inst} (c x : N.Flow) (hx : x ∈ N.feasible)
    (hw : ∀ (i : N.I) (p q : N.P i), 0 < x ⟨i, p⟩ → c ⟨i, p⟩ ≤ c ⟨i, q⟩)
    (z : N.Flow) (hz : z ∈ N.feasible) : ∑ ip, c ip * x ip ≤ ∑ ip, c ip * z ip := by
  let μ : N.I → ℝ := fun i => Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => c ⟨i, p⟩)
  have hμle : ∀ ip : N.Path, μ ip.1 ≤ c ip := fun ip =>
    Finset.inf'_le (fun p : N.P ip.1 => c ⟨ip.1, p⟩) (Finset.mem_univ ip.2)
  have hμeq : ∀ ip : N.Path, c ip * x ip = μ ip.1 * x ip := by
    intro ⟨i, p⟩
    rcases (hx.1 ⟨i, p⟩).lt_or_eq with h | h
    · have h1 : c ⟨i, p⟩ ≤ μ i := Finset.le_inf' _ _ (fun q _ => hw i p q h)
      rw [le_antisymm h1 (hμle ⟨i, p⟩)]
    · rw [← h]; simp
  have hsum : ∀ w : N.Flow, w ∈ N.feasible → ∑ ip, μ ip.1 * w ip = ∑ i, μ i * N.d i := by
    intro w hw
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hw.2 i, Finset.mul_sum]
  calc ∑ ip, c ip * x ip = ∑ ip, μ ip.1 * x ip := Finset.sum_congr rfl fun ip _ => hμeq ip
    _ = ∑ ip, μ ip.1 * z ip := by rw [hsum x hx, hsum z hz]
    _ ≤ ∑ ip, c ip * z ip :=
      Finset.sum_le_sum fun ip _ => mul_le_mul_of_nonneg_right (hμle ip) (hz.1 ip)

lemma sum_sub_mul {κ : Type} [Fintype κ] (c u v : κ → ℝ) :
    ∑ k, c k * (u k - v k) = ∑ k, c k * u k - ∑ k, c k * v k := by
  simp only [mul_sub, Finset.sum_sub_distrib]

end CarbonPricingTraffic.Aux4

open CarbonPricingTraffic CarbonPricingTraffic.Aux CarbonPricingTraffic.Pot CarbonPricingTraffic.Pot2 CarbonPricingTraffic.Aux3 CarbonPricingTraffic.Aux4 Filter Topology in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g0 : J → N.Path → ℝ) (B : J → ℝ) :
    (∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) = 0 → τ x = τ y) ∧
    ∀ (l₁ l₂ : J → ℝ) (x₁ x₂ : N.Flow),
      (∀ j, 0 ≤ l₁ j) → x₁ ∈ N.WE τ (Inst.constExt g0) l₁ → N.Respects (Inst.constExt g0) B x₁ →
      (∀ j, l₁ j * (Inst.totalExt (Inst.constExt g0) j x₁ - B j) = 0) →
      (∀ j, 0 ≤ l₂ j) → x₂ ∈ N.WE τ (Inst.constExt g0) l₂ → N.Respects (Inst.constExt g0) B x₂ →
      (∀ j, l₂ j * (Inst.totalExt (Inst.constExt g0) j x₂ - B j) = 0) →
      τ x₁ = τ x₂ ∧ Φ x₁ = Φ x₂ ∧ ∑ ip, τ x₁ ip * x₁ ip = ∑ ip, τ x₂ ip * x₂ ip := by
  classical
  have orth : ∀ v ∈ N.feasible, ∀ z : N.Flow, 0 ≤ z →
      ∑ ip, τ v ip * (z ip - v ip) ≤ Φ z - Φ v := by
    intro v hv z hz
    have hs := slope_tendsto Φ hΦ.1.1 (feas_nonneg hv) hz
    rw [grad_apply Φ (τ v) v (hΦ.1.2 v hv)] at hs
    refine le_of_tendsto hs ?_
    filter_upwards [ev_Ioc] with t ht
    rw [div_le_iff₀ ht.1]
    have hc := hΦ.2.2 (x := v) (y := z) (feas_nonneg hv) hz
      (sub_nonneg.2 ht.2) ht.1.le (by ring)
    have e : (1 - t) • v + t • z = v + t • (z - v) := by
      ext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [e] at hc
    simp only [smul_eq_mul] at hc
    nlinarith
  -- if `Φ u − Φ v = ⟨τ v, u − v⟩` then `τ v ≤ τ u` coordinatewise
  have key : ∀ u ∈ N.feasible, ∀ v ∈ N.feasible,
      Φ u - Φ v = ∑ ip, τ v ip * (u ip - v ip) → ∀ a, τ v a ≤ τ u a := by
    intro u hu v hv hcv a
    set e : N.Flow := Pi.single a 1 with he
    have he0 : 0 ≤ e := by
      intro k; simp only [he, Pi.zero_apply, Pi.single_apply]; split_ifs <;> norm_num
    have hz : 0 ≤ u + e := add_nonneg (feas_nonneg hu) he0
    have hs := slope_tendsto Φ hΦ.1.1 (feas_nonneg hu) hz
    rw [grad_apply Φ (τ u) u (hΦ.1.2 u hu)] at hs
    have hlim : ∑ k, τ u k * (u + e - u) k = τ u a := by
      simp only [add_sub_cancel_left, he, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hlim] at hs
    refine ge_of_tendsto hs ?_
    filter_upwards [ev_Ioc] with t ht
    rw [le_div_iff₀ ht.1]
    have hpt : 0 ≤ u + t • (u + e - u) := by
      intro k
      have h1 := feas_nonneg hu k
      have h2 := he0 k
      simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h1 h2 ⊢
      nlinarith [ht.1]
    have O := orth v hv _ hpt
    have eO : ∑ ip, τ v ip * ((u + t • (u + e - u)) ip - v ip) =
        ∑ ip, τ v ip * (u ip - v ip) + t * τ v a := by
      have : ∀ ip, τ v ip * ((u + t • (u + e - u)) ip - v ip) =
          τ v ip * (u ip - v ip) + t * (τ v ip * e ip) := by
        intro ip; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      rw [Finset.sum_congr rfl fun ip _ => this ip, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 2
      simp only [he, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
    rw [eO, ← hcv] at O
    linarith
  have para : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) = 0 → τ x = τ y ∧ Φ x = Φ y + ∑ ip, τ y ip * (x ip - y ip) := by
    intro x hx y hy h0
    have P1 := pot_grad_le hΦ hx hy
    have P2 := pot_grad_le hΦ hy hx
    have eg : ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) =
        -(∑ ip, τ x ip * (y ip - x ip)) - ∑ ip, τ y ip * (x ip - y ip) := by
      rw [neg_eq_neg_one_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [eg] at h0
    have E1 : Φ x - Φ y = ∑ ip, τ y ip * (x ip - y ip) := by linarith
    have E2 : Φ y - Φ x = ∑ ip, τ x ip * (y ip - x ip) := by linarith
    refine ⟨funext fun a => le_antisymm (key y hy x hx E2 a) (key x hx y hy E1 a), by linarith⟩
  have hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) := by
    intro x hx y hy
    have P1 := pot_grad_le hΦ hx hy
    have P2 := pot_grad_le hΦ hy hx
    have eg : ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) =
        -(∑ ip, τ x ip * (y ip - x ip)) - ∑ ip, τ y ip * (x ip - y ip) := by
      rw [neg_eq_neg_one_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [eg]; linarith
  refine ⟨fun x hx y hy h0 => (para x hx y hy h0).1, ?_⟩
  intro l₁ l₂ x₁ x₂ hl₁ hx₁ hB₁ hc₁ hl₂ hx₂ hB₂ hc₂
  have hgap := (section_5_3_market_monotone_uniqueness N τ hmon g0 B l₁ l₂ x₁ x₂ hl₁ hx₁ hB₁ hc₁
    hl₂ hx₂ hB₂ hc₂).1
  obtain ⟨hτ, hΦ12⟩ := para x₁ hx₁.1 x₂ hx₂.1 hgap
  have V1 := ((section_5_3_market_equilibrium_iff_vi N τ g0 B x₁).1 ⟨l₁, hl₁, hx₁, hB₁, hc₁⟩).2.2
    x₂ hx₂.1 hB₂
  have V2 := ((section_5_3_market_equilibrium_iff_vi N τ g0 B x₂).1 ⟨l₂, hl₂, hx₂, hB₂, hc₂⟩).2.2
    x₁ hx₁.1 hB₁
  rw [hτ] at V1
  have hT : ∑ ip, τ x₁ ip * x₁ ip = ∑ ip, τ x₂ ip * x₂ ip := by rw [hτ]; linarith
  refine ⟨hτ, ?_, hT⟩
  rw [hΦ12, sum_sub_mul]
  linarith
