-- Prove2me | solution 1 for CarbonPricingTraffic.corollary_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:46:36.741407+00:00
-- url     : https://prove2.me/submissions/284cf07b-aef3-4245-b351-2a76ec50d5ec

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_d6.hex_22.Def_CarbonPricingTraffic_Threshold
import Theorems.hex_98.hex_2f.Thm_Kakutani1941_FixedPoint_kakutani_fixed_point

namespace KakPi

/-- Kakutani's fixed point theorem on a finite product `ι → ℝ`, with a sequentially closed graph. -/
theorem kakutani_pi {ι : Type} [Fintype ι] (S : Set (ι → ℝ)) (hS : IsCompact S)
    (hSc : Convex ℝ S) (hSne : S.Nonempty) (Φ : (ι → ℝ) → Set (ι → ℝ))
    (hΦS : ∀ x ∈ S, Φ x ⊆ S) (hΦne : ∀ x ∈ S, (Φ x).Nonempty)
    (hΦconv : ∀ x ∈ S, Convex ℝ (Φ x))
    (hgraph : ∀ (x y : ℕ → ι → ℝ) (x₀ y₀ : ι → ℝ), (∀ n, x n ∈ S) → x₀ ∈ S →
      Filter.Tendsto x Filter.atTop (nhds x₀) → (∀ n, y n ∈ Φ (x n)) →
      Filter.Tendsto y Filter.atTop (nhds y₀) → y₀ ∈ Φ x₀) :
    ∃ x ∈ S, x ∈ Φ x := by
  have hrank : Module.finrank ℝ (ι → ℝ) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (Fintype.card ι))) := by simp
  let e : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (Fintype.card ι)) :=
    ContinuousLinearEquiv.ofFinrankEq hrank
  let S' := e '' S
  let Φ' : EuclideanSpace ℝ (Fin (Fintype.card ι)) → Set (EuclideanSpace ℝ (Fin (Fintype.card ι))) :=
    fun y => e '' Φ (e.symm y)
  have hS'c : IsCompact S' := hS.image e.continuous
  have hmem : ∀ y ∈ S', e.symm y ∈ S := by
    rintro _ ⟨x, hx, rfl⟩; simpa using hx
  have H1 : ∀ x ∈ S', Kakutani1941.FixedPoint.IsClosedConvexSubset S' (Φ' x) := by
    intro y hy
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hΦS _ (hmem y hy) hz, rfl⟩
    · -- closed: the image of a sequentially closed set
      have hcl : IsClosed (Φ (e.symm y)) := by
        refine isClosed_of_closure_subset fun z hz => ?_
        obtain ⟨w, hw, hwt⟩ := mem_closure_iff_seq_limit.1 hz
        exact hgraph (fun _ => e.symm y) w (e.symm y) z (fun _ => hmem y hy) (hmem y hy)
          tendsto_const_nhds hw hwt
      have : Φ' y = e.symm ⁻¹' Φ (e.symm y) := by
        ext z; constructor
        · rintro ⟨w, hw, rfl⟩; simpa using hw
        · intro hz; exact ⟨e.symm z, hz, by simp⟩
      rw [this]; exact hcl.preimage e.symm.continuous
    · exact (hΦconv _ (hmem y hy)).linear_image e.toLinearEquiv.toLinearMap
  have H2 : ∀ x ∈ S', (Φ' x).Nonempty := by
    intro y hy; exact (hΦne _ (hmem y hy)).image _
  have H3 : Kakutani1941.FixedPoint.IsUpperSemicontinuous S' Φ' := by
    intro x y x₀ y₀ hx hx₀ hxt hy hyt
    have h := hgraph (fun n => e.symm (x n)) (fun n => e.symm (y n)) (e.symm x₀) (e.symm y₀)
      (fun n => hmem _ (hx n)) (hmem _ hx₀) ((e.symm.continuous.tendsto _).comp hxt) ?_
      ((e.symm.continuous.tendsto _).comp hyt)
    · exact ⟨e.symm y₀, h, by simp⟩
    · intro n
      obtain ⟨w, hw, hwy⟩ := hy n
      have : w = e.symm (y n) := by rw [← hwy]; simp
      rw [← this]; exact hw

  obtain ⟨y, hyS, hyΦ⟩ := Kakutani1941.FixedPoint.kakutani_fixed_point (S := S')
    hS'c.isBounded hS'c.isClosed (hSc.linear_image e.toLinearEquiv.toLinearMap)
    (hSne.image _) Φ' H1 H2 H3
  refine ⟨e.symm y, hmem y hyS, ?_⟩
  obtain ⟨z, hz, hzy⟩ := hyΦ
  have : z = e.symm y := by rw [← hzy]; simp
  rw [this] at hz; exact hz

end KakPi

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

namespace CarbonPricingTraffic.WEx

open CarbonPricingTraffic.Aux CarbonPricingTraffic.Aux2

/-- Existence of Wardrop equilibria for costs continuous on `F` (Kakutani). -/
lemma wardrop_exists (N : Inst) (c : N.Flow → N.Flow) (hc : ContinuousOn c N.feasible) :
    ∃ x, N.IsWardrop c x := by
  set S := N.feasible
  have hlin : ∀ (c : N.Flow) (x y : N.Flow) (a b : ℝ),
      ∑ ip, c ip * (a • x + b • y) ip = a * ∑ ip, c ip * x ip + b * ∑ ip, c ip * y ip := by
    intro c x y a b
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  let Φ : N.Flow → Set N.Flow :=
    fun u => {x | x ∈ S ∧ ∀ z ∈ S, ∑ ip, c u ip * x ip ≤ ∑ ip, c u ip * z ip}
  obtain ⟨u, huS, hfix⟩ := KakPi.kakutani_pi S (feasible_compact N) (feasible_convex N)
    (feasible_nonempty N) Φ
    (fun u _ x hx => hx.1)
    (fun u _ => by
      obtain ⟨x, hx, hmin⟩ := (feasible_compact N).exists_isMinOn (feasible_nonempty N)
        (continuous_lin (c u)).continuousOn
      exact ⟨x, hx, fun z hz => hmin hz⟩)
    (fun u _ => by
      intro x hx y hy a b ha hb hab
      refine ⟨feasible_convex N hx.1 hy.1 ha hb hab, fun z hz => ?_⟩
      rw [hlin]
      have := hx.2 z hz; have := hy.2 z hz
      have : a * ∑ ip, c u ip * x ip + b * ∑ ip, c u ip * y ip ≤
          a * ∑ ip, c u ip * z ip + b * ∑ ip, c u ip * z ip := by gcongr
      rw [← add_mul, hab, one_mul] at this; exact this)
    (by
      intro x y x₀ y₀ hx hx₀ hxt hy hyt
      refine ⟨(feasible_closed N).mem_of_tendsto hyt (Filter.Eventually.of_forall fun n => (hy n).1),
        fun z hz => ?_⟩
      have hct := tendsto_on hc (fun n => hx n) hx₀ hxt
      exact le_of_tendsto_of_tendsto' (tendsto_pair hct hyt) (tendsto_pair hct tendsto_const_nhds)
        fun n => (hy n).2 z hz)
  exact ⟨u, huS, fun i p q hp => vi_wardrop N (c u) u huS hfix.2 i p q hp⟩

end CarbonPricingTraffic.WEx

namespace CarbonPricingTraffic.C31

open CarbonPricingTraffic.Aux CarbonPricingTraffic.WEx Inst

variable {N : Inst}

lemma gStar_spec (g0 : N.Path → ℝ) (i : N.I) :
    (∃ q : N.P i, g0 ⟨i, q⟩ = gStar g0 i) ∧ ∀ p : N.P i, gStar g0 i ≤ g0 ⟨i, p⟩ := by
  have hset : {r | ∃ p : N.P i, r = g0 ⟨i, p⟩} = Set.range fun p : N.P i => g0 ⟨i, p⟩ := by
    ext r; simp [eq_comm]
  have hfin := Set.finite_range fun p : N.P i => g0 ⟨i, p⟩
  have hne := Set.range_nonempty fun p : N.P i => g0 ⟨i, p⟩
  unfold gStar; rw [hset]
  refine ⟨?_, fun p => csInf_le hfin.bddBelow ⟨p, rfl⟩⟩
  obtain ⟨q, hq⟩ := hne.csInf_mem hfin
  exact ⟨q, hq⟩

lemma gCirc_spec (g0 : N.Path → ℝ) (i : N.I) (h : ∃ p : N.P i, gStar g0 i < g0 ⟨i, p⟩) :
    gStar g0 i < gCirc g0 i ∧ ∀ p : N.P i, gStar g0 i < g0 ⟨i, p⟩ → gCirc g0 i ≤ g0 ⟨i, p⟩ := by
  set T := {r | ∃ p : N.P i, gStar g0 i < g0 ⟨i, p⟩ ∧ r = g0 ⟨i, p⟩}
  have hfin : T.Finite := (Set.finite_range fun p : N.P i => g0 ⟨i, p⟩).subset
    (by rintro r ⟨p, -, rfl⟩; exact ⟨p, rfl⟩)
  have hne : T.Nonempty := by obtain ⟨p, hp⟩ := h; exact ⟨_, p, hp, rfl⟩
  refine ⟨?_, fun p hp => csInf_le hfin.bddBelow ⟨p, hp, rfl⟩⟩
  obtain ⟨p, hp, hpe⟩ := hne.csInf_mem hfin
  unfold gCirc; rw [hpe]; exact hp

lemma tau_bounds {τ : N.Flow → N.Flow} (hτ : ContinuousOn τ N.feasible) (i : N.I)
    (x : N.Flow) (hx : x ∈ N.feasible) (p : N.P i) :
    tauInf τ i ≤ τ x ⟨i, p⟩ ∧ τ x ⟨i, p⟩ ≤ tauSup τ i := by
  obtain ⟨C, hC⟩ := (feasible_compact N).exists_bound_of_continuousOn hτ
  have hb : ∀ y ∈ N.feasible, ∀ q : N.P i, |τ y ⟨i, q⟩| ≤ C := fun y hy q =>
    (norm_le_pi_norm (τ y) ⟨i, q⟩).trans (hC y hy)
  refine ⟨csInf_le ⟨-C, ?_⟩ ⟨x, hx, p, rfl⟩, le_csSup ⟨C, ?_⟩ ⟨x, hx, p, rfl⟩⟩
  · rintro r ⟨y, hy, q, rfl⟩; exact (abs_le.1 (hb y hy q)).1
  · rintro r ⟨y, hy, q, rfl⟩; exact (abs_le.1 (hb y hy q)).2

lemma pc_apply (τ : N.Flow → N.Flow) (g0 : N.Path → ℝ) (t : ℝ) (x : N.Flow) (ip : N.Path) :
    pricedCost τ (N.single g0) (fun _ => t) x ip = τ x ip + t * g0 ip := by
  simp [pricedCost, Inst.single]

/-- Above the threshold only paths of minimal externality carry flow. -/
lemma only_cheapest {τ : N.Flow → N.Flow} (hτ : ContinuousOn τ N.feasible) (g0 : N.Path → ℝ)
    (t : ℝ) (ht0 : 0 ≤ t) (hterm : ∀ i, cor31Term τ g0 i < t) (x : N.Flow)
    (hx : x ∈ N.WE1 τ g0 t) (i : N.I) (p : N.P i) (hp : 0 < x ⟨i, p⟩) :
    g0 ⟨i, p⟩ = gStar g0 i := by
  obtain ⟨⟨q, hq⟩, hle⟩ := gStar_spec g0 i
  by_contra hne
  have hlt : gStar g0 i < g0 ⟨i, p⟩ := lt_of_le_of_ne (hle p) (Ne.symm hne)
  have hex : ∃ p : N.P i, gStar g0 i < g0 ⟨i, p⟩ := ⟨p, hlt⟩
  obtain ⟨hgc, hgcle⟩ := gCirc_spec g0 i hex
  have hw := hx.2 i p q hp
  rw [pc_apply, pc_apply] at hw
  have hT := hterm i
  unfold cor31Term at hT
  rw [if_pos hex, div_lt_iff₀ (by linarith)] at hT
  obtain ⟨hp1, hp2⟩ := tau_bounds hτ i x hx.1 p
  obtain ⟨hq1, hq2⟩ := tau_bounds hτ i x hx.1 q
  have h1 : t * (gCirc g0 i - gStar g0 i) ≤ t * (g0 ⟨i, p⟩ - g0 ⟨i, q⟩) := by
    rw [hq]; exact mul_le_mul_of_nonneg_left (by linarith [hgcle p hlt]) ht0
  nlinarith

lemma G1_eq_min {τ : N.Flow → N.Flow} (hτ : ContinuousOn τ N.feasible) (g0 : N.Path → ℝ)
    (t : ℝ) (ht0 : 0 ≤ t) (hterm : ∀ i, cor31Term τ g0 i < t) (x : N.Flow)
    (hx : x ∈ N.WE1 τ g0 t) (y : N.Flow) (hy : y ∈ N.feasible) : N.G1 g0 x ≤ N.G1 g0 y := by
  have hxs : ∀ ip : N.Path, g0 ip * x ip = gStar g0 ip.1 * x ip := by
    rintro ⟨i, p⟩
    rcases (hx.1.1 ⟨i, p⟩).lt_or_eq with h | h
    · rw [only_cheapest hτ g0 t ht0 hterm x hx i p h]
    · rw [← h]; ring
  have hys : ∀ ip : N.Path, gStar g0 ip.1 * y ip ≤ g0 ip * y ip := by
    rintro ⟨i, p⟩; exact mul_le_mul_of_nonneg_right ((gStar_spec g0 i).2 p) (hy.1 _)
  have hsum : ∀ z ∈ N.feasible, ∑ ip : N.Path, gStar g0 ip.1 * z ip = ∑ i, gStar g0 i * N.d i := by
    intro z hz
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => by dsimp only; rw [← Finset.mul_sum, hz.2 i]
  calc N.G1 g0 x = ∑ ip : N.Path, gStar g0 ip.1 * x ip := Finset.sum_congr rfl fun ip _ => hxs ip
    _ = ∑ ip : N.Path, gStar g0 ip.1 * y ip := by rw [hsum x hx.1, hsum y hy]
    _ ≤ N.G1 g0 y := Finset.sum_le_sum fun ip _ => hys ip

end CarbonPricingTraffic.C31

open CarbonPricingTraffic CarbonPricingTraffic.C31 CarbonPricingTraffic.WEx in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible)
    (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip) :
    (∀ B : Unit → ℝ, N.BudgetFeasible (N.single g0) B →
        N.StrictlyImplementable τ (N.single g0) B) ∧
    ∀ t : ℝ, 0 ≤ t → (∀ i, Inst.cor31Term τ g0 i < t) →
      ∀ x ∈ N.WE1 τ g0 t, ∀ y ∈ N.feasible, N.G1 g0 x ≤ N.G1 g0 y := by
  refine ⟨fun B hB => ?_, fun t ht0 hterm x hx y hy => G1_eq_min hτ g0 t ht0 hterm x hx y hy⟩
  set t : ℝ := ∑ i, |Inst.cor31Term τ g0 i| + 1
  have ht0 : 0 ≤ t := by positivity
  have hterm : ∀ i, Inst.cor31Term τ g0 i < t := fun i =>
    lt_of_le_of_lt ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |Inst.cor31Term τ g0 i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i))) (lt_add_one _)
  obtain ⟨y, hy, hyB⟩ := hB.2
  have hG : ∀ z : N.Flow, Inst.totalExt (N.single g0) () z = N.G1 g0 z := fun z => by
    simp [Inst.totalExt, Inst.single, Inst.G1]
  have hcont : ContinuousOn (Inst.pricedCost τ (N.single g0) (fun _ => t)) N.feasible :=
    continuousOn_pi.2 fun ip => ((continuous_apply ip).comp_continuousOn hτ).add
      (continuousOn_const : ContinuousOn (fun _ : N.Flow => ∑ _j : Unit, t * g0 ip) _)
  have hresp : ∀ x ∈ N.WE1 τ g0 t, N.Respects (N.single g0) B x := by
    intro x hx j
    cases j
    rw [hG]
    exact (G1_eq_min hτ g0 t ht0 hterm x hx y hy).trans ((hG y).symm ▸ hyB ())
  obtain ⟨x, hx⟩ := wardrop_exists N _ hcont
  exact ⟨hB.1, fun _ => t, fun _ => ht0, ⟨x, hx, hresp x hx⟩, fun x hx => hresp x hx⟩
