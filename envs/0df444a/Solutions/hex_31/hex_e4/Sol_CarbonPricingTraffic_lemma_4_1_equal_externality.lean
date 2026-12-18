-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_4_1_equal_externality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:58:06.663487+00:00
-- url     : https://prove2.me/submissions/820c4f6b-2e03-4196-a68a-688faa46645f

import Mathlib
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_c7.hex_4b.Thm_CarbonPricingTraffic_proposition_4_1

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

namespace CarbonPricingTraffic.C51

open Filter Topology Set

theorem uniqueDiffOn_orthant {ι : Type} [Fintype ι] : UniqueDiffOn ℝ (Ici (0 : ι → ℝ)) := by
  refine uniqueDiffOn_convex (convex_Ici (0 : ι → ℝ)) ⟨fun _ => 1, ?_⟩
  rw [mem_interior]
  refine ⟨Set.pi Set.univ (fun _ => Ioi 0), fun y hy => ?_,
    isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi), fun i _ => by simp⟩
  exact fun i => (hy i (Set.mem_univ i)).le

open Classical in
/-- `Φ + t G` is a convex potential of `c^t` (single class, constant externalities, `t ≥ 0`). -/
theorem pot_price (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : N.Path → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    IsConvexPotential N.feasible (fun x => Φ x + t * N.G1 g0 x)
      (Inst.pricedCost τ (N.single g0) (fun _ => t)) := by
  obtain ⟨⟨hd, hg⟩, hc⟩ := hΦ
  set L : N.Flow →L[ℝ] ℝ := t • ∑ ip, g0 ip • ContinuousLinearMap.proj ip with hL
  have hlin : ∀ x, HasFDerivAt (fun x : N.Flow => t * N.G1 g0 x) L x := by
    intro x
    have : (fun x : N.Flow => t * N.G1 g0 x) = fun x => L x := by
      funext y
      simp only [hL, Inst.G1, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [this]
    exact L.hasFDerivAt
  refine ⟨⟨hd.add fun x _ => (hlin x).differentiableAt.differentiableWithinAt, fun x hx a => ?_⟩, ?_⟩
  · have hx0 : x ∈ Ici (0 : N.Flow) := hx.1
    have h1 : HasFDerivWithinAt (fun x => Φ x + t * N.G1 g0 x)
        (fderivWithin ℝ Φ (Ici 0) x + L) (Ici 0) x :=
      (hd x hx0).hasFDerivWithinAt.add (hlin x).hasFDerivWithinAt
    rw [h1.fderivWithin (uniqueDiffOn_orthant x hx0), ContinuousLinearMap.add_apply]
    have h2 := hg x hx a
    have h3 : L (Pi.single a 1) = t * g0 a := by
      simp only [hL, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hp : Inst.pricedCost τ (N.single g0) (fun _ => t) x a = τ x a + t * g0 a := by
      simp only [Inst.pricedCost, Inst.single, Fintype.univ_unit, Finset.sum_singleton]
    rw [hp]
    convert congrArg₂ (· + ·) h2 h3 using 3
    all_goals (congr 1; exact Subsingleton.elim _ _)
  · refine hc.add ⟨convex_Ici 0, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
    simp only [Inst.G1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ip _ => by ring

end CarbonPricingTraffic.C51

open CarbonPricingTraffic CarbonPricingTraffic.C51 in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : N.Path → ℝ)
    (t₁ t₂ : ℝ) (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE1 τ g0 t₁) (hx₂ : x₂ ∈ N.WE1 τ g0 t₂) (hG : N.G1 g0 x₁ = N.G1 g0 x₂) :
    Φ x₁ = Φ x₂ ∧ ∀ t ∈ Set.Icc t₁ t₂, x₁ ∈ N.WE1 τ g0 t ∧ x₂ ∈ N.WE1 τ g0 t := by
  -- equilibria at price `t ≥ 0` are exactly the minimizers of `Φ + t G` over `F`
  have hWE : ∀ t, 0 ≤ t → ∀ x ∈ N.feasible,
      (x ∈ N.WE1 τ g0 t ↔ ∀ y ∈ N.feasible, Φ x + t * N.G1 g0 x ≤ Φ y + t * N.G1 g0 y) := by
    intro t ht0 x hx
    exact (proposition_4_1 N _ _ (pot_price N τ Φ hΦ g0 t ht0)).1 x hx
  have hF₁ : x₁ ∈ N.feasible := hx₁.1
  have hF₂ : x₂ ∈ N.feasible := hx₂.1
  have ht₂ : 0 ≤ t₂ := ht₁.trans ht
  have m₁ := (hWE t₁ ht₁ x₁ hF₁).1 hx₁
  have m₂ := (hWE t₂ ht₂ x₂ hF₂).1 hx₂
  have h12 := m₁ x₂ hF₂
  have h21 := m₂ x₁ hF₁
  have hΦeq : Φ x₁ = Φ x₂ := by rw [hG] at h12 h21; linarith
  refine ⟨hΦeq, fun t htI => ?_⟩
  have ht0 : 0 ≤ t := ht₁.trans htI.1
  -- `x₁` minimizes `Φ + t G` for every `t ∈ [t₁, t₂]`
  have key : ∀ y ∈ N.feasible, Φ x₁ + t * N.G1 g0 x₁ ≤ Φ y + t * N.G1 g0 y := by
    intro y hy
    have a₁ := m₁ y hy
    have a₂ := m₂ y hy
    rw [← hG, ← hΦeq] at a₂
    rcases eq_or_lt_of_le ht with heq | hlt
    · have : t = t₁ := le_antisymm (heq ▸ htI.2) htI.1
      rw [this]; exact a₁
    · -- write `t = (1 - θ) t₁ + θ t₂` with `θ ∈ [0,1]`
      set θ := (t - t₁) / (t₂ - t₁) with hθ
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith [htI.1]) (by linarith)
      have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one (by linarith)]; linarith [htI.2]
      have htθ : t = (1 - θ) * t₁ + θ * t₂ := by
        rw [hθ]; field_simp; ring
      rw [htθ]
      nlinarith [mul_le_mul_of_nonneg_left a₁ (sub_nonneg.2 hθ1), mul_le_mul_of_nonneg_left a₂ hθ0]
  refine ⟨(hWE t ht0 x₁ hF₁).2 key, (hWE t ht0 x₂ hF₂).2 fun y hy => ?_⟩
  have := key y hy
  rw [hΦeq, hG] at this
  exact this
