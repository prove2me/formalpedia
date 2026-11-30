-- Prove2me | solution 1 for DirKKTBilevel.VP.Supplement.theorem_4_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:37:48.30947+00:00
-- url     : https://prove2.me/submissions/09661cb5-c51b-408e-bc18-4e69d026e825

import Mathlib
import Definitions.hex_b3.hex_0e.Def_DirKKTBilevel_VP_Model
import Definitions.hex_93.hex_83.Def_DirKKTBilevel_VP_Supplement_Variational
import Definitions.hex_5a.hex_17.Def_DirKKTBilevel_VP_Supplement_Sensitivity

open Filter Topology
open NonconvexSplitting.Shared SetConstrSOC.Directional DirKKTBilevel.VP

open DirKKTBilevel
open DirKKTBilevel.VP
open DirKKTBilevel.VP.Supplement
set_option maxHeartbeats 0

/-- Theorem 4.2, pp. 19–20: (i) under the restricted inf-compactness at `x̄` in direction `u` with
compact `Ω`, RCR-regularity of `𝓕` at each `(x̄, y) ∈ gph S` and RS at each `(x̄, y) ∈ gph S` in
direction `u`, `V` is directionally Lipschitz continuous at `x̄` in direction `u` and
`∅ ≠ ∂V(x̄; u) ⊆ Θ(x̄; u)` (26)–(27); (ii) if some `ȳ ∈ S(x̄)` has `S` inner semi-continuous at
`(x̄, ȳ)` in direction `u` and `𝓕` is RCR-regular at `(x̄, ȳ)`, then `V` is directionally
Lipschitz at `x̄` in direction `u` and
`∅ ≠ ∂V(x̄; u) ⊆ ⋃_{v ∈ Σ(x̄,ȳ,u)} {∇ₓf(x̄,ȳ) + ∇ₓg(x̄,ȳ)ᵀλ_g | λ_g ∈ Λ(x̄,ȳ) ∩ {∇g(x̄,ȳ)(u,v)}^⊥}`.
`Σ` (25) is formed with `V'(x̄; u)`, whose existence is part of each conclusion. -/
theorem solution {n m p : ℕ} (f : Z n m → ℝ) (g : Z n m → E p)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (x u : E n) :
    (∀ Ω : Set (E m), IsRestrInfCompactDir f g x u Ω → (∀ y ∈ solMap f g x, IsRCR g x y) →
        (∀ y ∈ solMap f g x, IsRSDir g x y u) →
        DirLipschitzAtEReal (valueFn f g) x u ∧
          ∃ dV : ℝ, HasDirDerivAtE (valueFn f g) x u dV ∧
            (dirSubdiff (valueFn f g) x u).Nonempty ∧
            dirSubdiff (valueFn f g) x u ⊆ Theta f g x u Ω dV) ∧
    (∀ y : E m, IsDirInnerSemicont f g x y u → IsRCR g x y →
        DirLipschitzAtEReal (valueFn f g) x u ∧
          ∃ dV : ℝ, HasDirDerivAtE (valueFn f g) x u dV ∧
            (dirSubdiff (valueFn f g) x u).Nonempty ∧
            dirSubdiff (valueFn f g) x u ⊆
              ⋃ v ∈ sigmaSet f g x y u dV, Wset f g x y u v) := by
                (
                classical
                have cara : ∀ {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V] (a : ι → V) (ν : ι → ℝ),
                    ∃ l : ι → ℝ, (∀ i, 0 ≤ l i * ν i) ∧ (∀ i, ν i = 0 → l i = 0) ∧
                      ∑ i, l i • a i = ∑ i, ν i • a i ∧
                      (∀ β : ι → ℝ, (∀ i, l i = 0 → β i = 0) → ∑ i, β i • a i = 0 → β = 0) := by
                  intro ι V _ _ _ a ν
                  classical
                  let Q : ℕ → Prop := fun N => ∃ l : ι → ℝ, (∀ i, 0 ≤ l i * ν i) ∧ (∀ i, ν i = 0 → l i = 0) ∧
                      ∑ i, l i • a i = ∑ i, ν i • a i ∧ (Finset.univ.filter (fun i => l i ≠ 0)).card = N
                  have hQ : ∃ N, Q N := ⟨_, ν, fun i => mul_self_nonneg _, fun i h => h, rfl, rfl⟩
                  obtain ⟨l, h1, h2, h3, h4⟩ := Nat.find_spec hQ
                  refine ⟨l, h1, h2, h3, ?_⟩
                  intro β hβ hs
                  by_contra hne
                  have key : ∀ β : ι → ℝ, (∀ i, l i = 0 → β i = 0) → ∑ i, β i • a i = 0 →
                      (∃ i, 0 < l i * β i) → False := by
                    intro β hβ hs hex
                    let F := Finset.univ.filter (fun i => 0 < l i * β i)
                    have hF : F.Nonempty := by
                      obtain ⟨i, hi⟩ := hex
                      exact ⟨i, by simp [F, hi]⟩
                    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image F (fun i => l i / β i) hF
                    have hj' : 0 < l j * β j := by simpa [F] using hj
                    have hβj : β j ≠ 0 := by rintro h; simp [h] at hj'
                    have hlj : l j ≠ 0 := by rintro h; simp [h] at hj'
                    set t := l j / β j with ht
                    have ht0 : 0 < t := by
                      rw [ht, div_eq_mul_inv]
                      have : l j * (β j)⁻¹ = (l j * β j) * ((β j)⁻¹)^2 := by field_simp
                      rw [this]; positivity
                    have hlt := Nat.find_min hQ (m := (Finset.univ.filter (fun i => l i - t * β i ≠ 0)).card) (by
                      rw [← h4]
                      apply Finset.card_lt_card
                      rw [Finset.ssubset_iff_of_subset]
                      · refine ⟨j, by simp [hlj], ?_⟩
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
                        rw [ht]; field_simp; ring
                      · intro i hi
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                        intro h0
                        apply hi
                        rw [h0, hβ i h0]; simp)
                    apply hlt
                    refine ⟨fun i => l i - t * β i, ?_, ?_, ?_, rfl⟩
                    · intro i
                      -- sign
                      have hl2 : 0 ≤ (l i - t * β i) * l i := by
                        by_cases hi : 0 < l i * β i
                        · have hm := hmin i (by simp [F, hi])
                          have hβi : β i ≠ 0 := by rintro h; simp [h] at hi
                          have : (l i - t * β i) * l i = (l i / β i - t) * (l i * β i) := by field_simp
                          rw [this]
                          apply mul_nonneg _ hi.le
                          linarith
                        · have : (l i - t * β i) * l i = l i * l i - t * (l i * β i) := by ring
                          rw [this]
                          push Not at hi
                          have := mul_self_nonneg (l i)
                          nlinarith
                      by_cases hl0 : l i = 0
                      · simp [hl0, hβ i hl0]
                      · have hsq : 0 < l i * l i := mul_self_pos.mpr hl0
                        have h5 := mul_nonneg hl2 (h1 i)
                        have h6 : (l i - t * β i) * l i * (l i * ν i) = (l i * l i) * ((l i - t * β i) * ν i) := by ring
                        rw [h6] at h5
                        exact nonneg_of_mul_nonneg_right h5 hsq
                    · intro i hi
                      have := h2 i hi
                      simp [this, hβ i this]
                    · rw [← h3]
                      simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hs]
                      simp
                  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
                  have hi' : β i ≠ 0 := by simpa using hi
                  have hli : l i ≠ 0 := fun h => hi' (hβ i h)
                  rcases lt_or_gt_of_ne (mul_ne_zero hli hi') with h | h
                  · refine key (fun i => - β i) (fun i hi => by simp [hβ i hi]) (by simp [hs]) ⟨i, by simpa using h⟩
                  · exact key β hβ hs ⟨i, h⟩
                have ubound : ∀ {ι V Z : Type} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
                    [FiniteDimensional ℝ V]
                    [PseudoMetricSpace Z] (a : ι → Z → V) (z0 : Z) (ha : ∀ i, ContinuousAt (a i) z0) (A : Set ι)
                    (δ : ℝ) (hδ : 0 < δ) 
                    (hr : ∀ K ⊆ A, ∀ z ∈ Metric.ball z0 δ, Module.finrank ℝ (Submodule.span ℝ ((fun j => a j z) '' K)) =
                        Module.finrank ℝ (Submodule.span ℝ ((fun j => a j z0) '' K))),
                    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ z ∈ Metric.ball z0 η, ∀ l : ι → ℝ, (∀ i, l i ≠ 0 → i ∈ A) →
                      (∀ β : ι → ℝ, (∀ i, l i = 0 → β i = 0) → ∑ i, β i • a i z = 0 → β = 0) →
                      ∑ i, |l i| ≤ C * ‖∑ i, l i • a i z‖ := by
                  intro ι V Z _ _ _ _ _ a z0 ha A δ hδ hr
                  classical
                  -- independent in function form
                  have indep_iff : ∀ (K : Set ι) (z : Z), LinearIndependent ℝ (fun j : K => a j z) ↔
                      (∀ β : ι → ℝ, (∀ i, i ∉ K → β i = 0) → ∑ i, β i • a i z = 0 → β = 0) := by
                    intro K z
                    rw [Fintype.linearIndependent_iff]
                    have hsum : ∀ β : ι → ℝ, (∀ i, i ∉ K → β i = 0) →
                        ∑ i, β i • a i z = ∑ i : K, β i • a i z := by
                      intro β hβ
                      rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ K)) (by simp) (fun i => β i • a i z)]
                      symm
                      apply Finset.sum_filter_of_ne
                      intro i _ hi
                      by_contra h
                      exact hi (by simp [hβ i h])
                    constructor
                    · intro h β hβ hs
                      rw [hsum β hβ] at hs
                      have := h (fun i => β i) hs
                      ext i
                      by_cases hi : i ∈ K
                      · exact this ⟨i, hi⟩
                      · exact hβ i hi
                    · intro h γ hs i
                      have := h (fun i => if hi : i ∈ K then γ ⟨i, hi⟩ else 0) (by intro i hi; simp [hi]) (by
                        rw [hsum _ (by intro i hi; simp [hi])]
                        simpa using hs)
                      have := congrFun this i
                      simpa using this
                  have single : ∀ K : Set ι, K ⊆ A → ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ z ∈ Metric.ball z0 η,
                      LinearIndependent ℝ (fun j : K => a j z) → ∀ l : ι → ℝ, (∀ i, i ∉ K → l i = 0) →
                      ∑ i, |l i| ≤ C * ‖∑ i, l i • a i z‖ := by
                    intro K hK
                    by_cases hi : LinearIndependent ℝ (fun j : K => a j z0)
                    · -- antilipschitz on the subspace
                      rw [indep_iff] at hi
                      let W : Submodule ℝ (ι → ℝ) :=
                        { carrier := {β | ∀ i, i ∉ K → β i = 0}
                          add_mem' := by intro x y hx hy i hi; simp [hx i hi, hy i hi]
                          zero_mem' := by intro i _; rfl
                          smul_mem' := by intro c x hx i hi; simp [hx i hi] }
                      let Φ : (ι → ℝ) →ₗ[ℝ] V := ∑ i, (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ).smulRight (a i z0)
                      have hΦ : ∀ β, Φ β = ∑ i, β i • a i z0 := by intro β; simp [Φ]
                      have hker : LinearMap.ker (Φ.domRestrict W) = ⊥ := by
                        rw [LinearMap.ker_eq_bot']
                        intro β hβ
                        have : Φ β.1 = 0 := hβ
                        rw [hΦ] at this
                        exact Subtype.ext (hi β.1 β.2 this)
                      obtain ⟨c, hc, hanti⟩ := LinearMap.exists_antilipschitzWith _ hker
                      let N : ℝ := Fintype.card ι
                      have hN : 0 ≤ N := Nat.cast_nonneg _
                      have hbase : ∀ l : ι → ℝ, (∀ i, i ∉ K → l i = 0) →
                          ∑ i, |l i| ≤ (N * c) * ‖∑ i, l i • a i z0‖ := by
                        intro l hl
                        have h1 := hanti.le_mul_norm (map_zero _) ⟨l, hl⟩ 
                        have h2 : (Φ.domRestrict W) ⟨l, hl⟩ = ∑ i, l i • a i z0 := hΦ l
                        rw [h2] at h1
                        have h3 : ‖(⟨l, hl⟩ : W)‖ = ‖l‖ := rfl
                        rw [h3] at h1
                        calc ∑ i, |l i| ≤ ∑ i : ι, ‖l‖ := Finset.sum_le_sum (fun i _ => norm_le_pi_norm l i)
                          _ = N * ‖l‖ := by simp [N]
                          _ ≤ N * (c * ‖∑ i, l i • a i z0‖) := by gcongr
                          _ = _ := by ring
                      have hev : ∀ᶠ z in 𝓝 z0, ∀ i, ‖a i z - a i z0‖ < 1 / (2 * (N * c + 1)) := by
                        rw [eventually_all]
                        intro i
                        have := (ha i)
                        rw [Metric.continuousAt_iff'] at this
                        simpa [dist_eq_norm] using this (1 / (2 * (N * c + 1))) (by positivity)
                      obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
                      refine ⟨2 * (N * c + 1), η, by positivity, hη, ?_⟩
                      intro z hz _ l hl
                      have h1 := hbase l hl
                      have h2 : ‖∑ i, l i • a i z0‖ ≤ ‖∑ i, l i • a i z‖ + (∑ i, |l i|) * (1 / (2 * (N * c + 1))) := by
                        have : ∑ i, l i • a i z0 = ∑ i, l i • a i z - ∑ i, l i • (a i z - a i z0) := by
                          simp [smul_sub]
                        rw [this]
                        refine (norm_sub_le _ _).trans ?_
                        gcongr
                        rw [Finset.sum_mul]
                        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
                        rw [norm_smul, Real.norm_eq_abs]
                        gcongr
                        exact (hball z hz i).le
                      have hS : 0 ≤ ∑ i, |l i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
                      set S := ∑ i, |l i|
                      set T := ‖∑ i, l i • a i z‖
                      have hT : 0 ≤ T := norm_nonneg _
                      have hq : 0 ≤ N * (c:ℝ) := by positivity
                      set q := N * (c:ℝ)
                      have h3 : S ≤ (q+1) * (T + S * (1 / (2 * (q + 1)))) := by
                        refine h1.trans ?_
                        refine mul_le_mul (by linarith) h2 (norm_nonneg _) (by positivity)
                      have h4 : (q+1) * (T + S * (1 / (2 * (q + 1)))) = (q+1) * T + S / 2 := by field_simp
                      rw [h4] at h3
                      nlinarith
                    · refine ⟨1, δ, one_pos, hδ, ?_⟩
                      intro z hz hz'
                      exfalso
                      apply hi
                      rw [linearIndependent_iff_card_eq_finrank_span] at hz' ⊢
                      have := hr K hK z hz
                      have e : ∀ z, Set.range (fun j : K => a j z) = (fun j => a j z) '' K := by
                        intro z; ext; simp
                      rw [Set.finrank, e] at hz' ⊢
                      rw [hz', this]
                  choose! C η hC hη hb using single
                  let Cs : ℝ := ∑ K : Set ι, |C K|
                  have hne : (Finset.univ : Finset (Set ι)).Nonempty := ⟨∅, by simp⟩
                  have hfin : ∃ η0 : ℝ, 0 < η0 ∧ ∀ K ⊆ A, η0 ≤ η K := by
                    obtain ⟨K0, _, hK0⟩ := Finset.exists_min_image Finset.univ (fun K : Set ι => if K ⊆ A then η K else 1) hne
                    refine ⟨if K0 ⊆ A then η K0 else 1, ?_, ?_⟩
                    · split_ifs with h
                      · exact hη K0 h
                      · exact one_pos
                    · intro K hK
                      have := hK0 K (by simp)
                      simpa [hK] using this
                  obtain ⟨η0, h0, hle⟩ := hfin
                  refine ⟨Cs + 1, η0, by positivity, h0, ?_⟩
                  intro z hz l hlA hind
                  have hK : {i | l i ≠ 0} ⊆ A := fun i hi => hlA i hi
                  have := hb {i | l i ≠ 0} hK z (Metric.ball_subset_ball (hle _ hK) hz) (by
                    rw [indep_iff]
                    intro β hβ
                    exact hind β (fun i hi => hβ i (by simp [hi]))) l (by intro i hi; simpa using hi)
                  refine this.trans ?_
                  gcongr
                  have h1 : |C {i | l i ≠ 0}| ≤ Cs := Finset.single_le_sum (f := fun K => |C K|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
                  have := le_abs_self (C {i | l i ≠ 0})
                  linarith
                have penalty : ∀ {ι Y : Type} [Fintype ι] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
                    [FiniteDimensional ℝ Y] (h : ι → Y → ℝ) (G : ι → Y → Y →L[ℝ] ℝ)
                    (hG : ∀ i z, HasFDerivAt (h i) (G i z) z) (P : Set ι) (y' y'' : Y)
                    (hy1 : ∀ i, h i y'' ≤ 0) (hy2 : ∀ i ∈ P, h i y'' = 0)
                    (hmin : ∀ c, (∀ i, h i c ≤ 0) → (∀ i ∈ P, h i c = 0) → ‖y'' - y'‖ ≤ ‖c - y'‖),
                    ∀ r > 0, ∃ z, ‖z - y''‖ < r ∧ ∃ ν : ι → ℝ,
                      (∀ d, inner ℝ ((y' - z) + (y'' - z)) d = ∑ i, ν i * G i z d) ∧ (∀ i ∉ P, 0 ≤ ν i) ∧
                      (∀ i, h i y'' < 0 → ν i = 0) := by
                  intro ι Y _ _ _ _ h G hG P y' y'' hy1 hy2 hmin
                  classical
                  have hcont : ∀ i, Continuous (h i) := fun i =>
                    continuous_iff_continuousAt.mpr (fun z => (hG i z).continuousAt)
                  -- shrink r
                  intro r0 hr0
                  have hev : ∀ᶠ z in 𝓝 y'', ∀ i, h i y'' < 0 → h i z < 0 := by
                    rw [eventually_all]
                    intro i
                    by_cases hi : h i y'' < 0
                    · filter_upwards [(hcont i).continuousAt.eventually_lt_const hi] with z hz _ using hz
                    · exact Eventually.of_forall (fun z hz => absurd hz hi)
                  obtain ⟨r1, hr1, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
                  obtain ⟨r, hr, hrr0, hrr1⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ r0 ∧ r < r1 := 
                    ⟨min r0 (r1/2), by positivity, min_le_left _ _, by linarith [min_le_right r0 (r1/2)]⟩
                  let pen : Y → ℝ := fun z => ∑ i, ((max (h i z) 0)^2 + (if i ∈ P then (h i z)^2 else 0))
                  have hpen0 : ∀ z, 0 ≤ pen z := fun z => Finset.sum_nonneg (fun i _ => by split_ifs <;> positivity)
                  have hpen_cont : Continuous pen := by
                    refine continuous_finsetSum _ (fun i _ => ?_)
                    have := hcont i
                    split_ifs <;> fun_prop
                  have hpen_zero : ∀ z, pen z = 0 → (∀ i, h i z ≤ 0) ∧ (∀ i ∈ P, h i z = 0) := by
                    intro z hz
                    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by split_ifs <;> positivity)).mp hz
                    constructor
                    · intro i
                      have h1 := this i (Finset.mem_univ _)
                      have h2 : (max (h i z) 0)^2 = 0 := by
                        split_ifs at h1 <;> nlinarith [sq_nonneg (max (h i z) 0), sq_nonneg (h i z)]
                      have h3 : max (h i z) 0 = 0 := by simpa using h2
                      exact (le_max_left _ _).trans h3.le
                    · intro i hi
                      have h1 := this i (Finset.mem_univ _)
                      rw [if_pos hi] at h1
                      have h2 : (h i z)^2 = 0 := by nlinarith [sq_nonneg (max (h i z) 0), sq_nonneg (h i z)]
                      simpa using h2
                  have hpeny : pen y'' = 0 := by
                    apply Finset.sum_eq_zero
                    intro i _
                    rw [max_eq_right (hy1 i)]
                    split_ifs with hi
                    · simp [hy2 i hi]
                    · simp
                  let q : Y → ℝ := fun z => ‖z - y'‖^2 + ‖z - y''‖^2
                  have hq_cont : Continuous q := by fun_prop
                  -- choose rho
                  have hrho : ∃ n : ℕ, ∀ z ∈ Metric.sphere y'' r, q y'' < q z + n * pen z := by
                    by_contra hcon
                    push Not at hcon
                    choose zs hzs hz using hcon
                    obtain ⟨zb, hzb, φ, hφ, hlim⟩ := (isCompact_sphere y'' r).tendsto_subseq hzs
                    have hpz : pen zb = 0 := by
                      have h1 : Tendsto (fun k => pen (zs (φ k))) atTop (𝓝 (pen zb)) := (hpen_cont.tendsto zb).comp hlim
                      have h2 : Tendsto (fun k : ℕ => q y'' / ((φ k : ℕ) : ℝ)) atTop (𝓝 0) := by
                        have := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hφ.tendsto_atTop
                        exact tendsto_const_nhds.div_atTop this
                      refine le_antisymm (le_of_tendsto_of_tendsto h1 h2 ?_) (hpen0 _)
                      filter_upwards [eventually_ge_atTop 1] with k hk
                      have hk' : (0:ℝ) < φ k := by
                        have := hφ.id_le k
                        have h0 : 0 < φ k := lt_of_lt_of_le hk this
                        exact_mod_cast h0
                      rw [Function.comp_def] at *
                      rw [le_div_iff₀ hk']
                      have := hz (φ k)
                      have hq0 : 0 ≤ q (zs (φ k)) := by simp only [q]; positivity
                      linarith
                    obtain ⟨hc1, hc2⟩ := hpen_zero zb hpz
                    have hm := hmin zb hc1 hc2
                    have h1 : q zb ≤ q y'' := by
                      refine le_of_tendsto ((hq_cont.tendsto zb).comp hlim) (Eventually.of_forall (fun k => ?_))
                      have := hz (φ k)
                      have h2 := hpen0 (zs (φ k))
                      have h3 : (0:ℝ) ≤ (φ k : ℝ) * pen (zs (φ k)) := by positivity
                      simp only [Function.comp_apply]
                      linarith
                    have h2 : ‖zb - y''‖ = r := by simpa [dist_eq_norm] using hzb
                    simp only [q, h2, sub_self, norm_zero] at h1
                    have h3 : ‖y'' - y'‖^2 ≤ ‖zb - y'‖^2 := by gcongr
                    nlinarith
                  obtain ⟨n, hn⟩ := hrho
                  let Φ : Y → ℝ := fun z => q z + n * pen z
                  have hΦc : Continuous Φ := by fun_prop
                  obtain ⟨z, hzB, hzmin⟩ := (isCompact_closedBall y'' r).exists_isMinOn ⟨y'', by simp [hr.le]⟩ hΦc.continuousOn
                  have hzint : z ∈ Metric.ball y'' r := by
                    rcases (Metric.mem_closedBall.mp hzB).lt_or_eq with h | h
                    · exact h
                    · exfalso
                      have h1 := hn z h
                      have h2 : Φ z ≤ Φ y'' := hzmin (by simp [hr.le])
                      have h3 : Φ y'' = q y'' := by simp [Φ, hpeny]
                      have h4 : Φ z = q z + n * pen z := rfl
                      linarith
                  have hloc : IsLocalMin Φ z := hzmin.isLocalMin (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hzint) Metric.ball_subset_closedBall)
                  have hzn : ‖z - y''‖ < r := by simpa [dist_eq_norm] using hzint
                  have hmaxsq : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (max s 0)^2) (2 * max s 0) s := by
                    intro s
                    rcases lt_trichotomy s 0 with hs | hs | hs
                    · rw [max_eq_right hs.le, mul_zero]
                      refine (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq ?_
                      filter_upwards [gt_mem_nhds hs] with w hw
                      rw [max_eq_right hw.le]; simp
                    · subst hs
                      rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
                      simp only [zero_add, max_self, smul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
                      refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : ℝ => h^2) ?_ ?_
                      · refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall (fun w => ?_))
                        rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
                        rcases le_total w 0 with h | h
                        · rw [max_eq_right h]; nlinarith [sq_nonneg w]
                        · rw [max_eq_left h]
                      · simpa using (Asymptotics.isLittleO_pow_id (n := 2) (by norm_num) : (fun x : ℝ => x^2) =o[𝓝 0] id)
                    · rw [max_eq_left hs.le]
                      have := (hasDerivAt_pow 2 s)
                      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at this
                      refine this.congr_of_eventuallyEq ?_
                      filter_upwards [lt_mem_nhds hs] with w hw
                      rw [max_eq_left hw.le]
                  let ν : ι → ℝ := fun i => n * (max (h i z) 0 + (if i ∈ P then h i z else 0))
                  have hder : HasFDerivAt Φ ((2 : ℝ) • (innerSL ℝ (z - y')) + (2:ℝ) • (innerSL ℝ (z - y'')) +
                      (n : ℝ) • ∑ i, ((2 * max (h i z) 0) • G i z + (if i ∈ P then (2 * h i z) • G i z else 0))) z := by
                    have hn : ∀ b : Y, HasFDerivAt (fun z : Y => ‖z - b‖^2) ((2:ℝ) • innerSL ℝ (z - b)) z := by
                      intro b
                      have h1 := ((hasFDerivAt_id z).sub_const b).norm_sq
                      have h2 : ((2:ℝ) • innerSL ℝ (z - b) : Y →L[ℝ] ℝ) = (2:ℕ) • innerSL ℝ (z - b) := by
                        ext d; simp
                      rw [h2]
                      simpa using h1
                    refine ((hn y').add (hn y'')).add (HasFDerivAt.const_mul ?_ _)
                    refine HasFDerivAt.fun_sum (fun i _ => ?_)
                    refine HasFDerivAt.add ?_ ?_
                    · exact (hmaxsq (h i z)).comp_hasFDerivAt z (hG i z)
                    · split_ifs with hi
                      · have := (hasDerivAt_pow 2 (h i z)).comp_hasFDerivAt z (hG i z)
                        have h2 : ((2 * h i z) • G i z : Y →L[ℝ] ℝ) = (((2:ℕ):ℝ) * h i z ^ (2-1)) • G i z := by
                          simp
                        rw [h2]
                        exact this
                      · exact hasFDerivAt_const _ _
                  have hz0 := hloc.hasFDerivAt_eq_zero hder
                  refine ⟨z, hzn.trans_le hrr0, ν, ?_, ?_, ?_⟩
                  · intro d
                    have h1 := congrArg (fun L => L d) hz0
                    simp only [add_apply, smul_apply, innerSL_apply_apply, sum_apply, zero_apply, smul_eq_mul] at h1
                    have h2 : ∑ i, ν i * G i z d = (n:ℝ) / 2 * ∑ i, ((2 * max (h i z) 0) * G i z d + (if i ∈ P then (2 * h i z) • G i z else 0) d) := by
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl (fun i _ => ?_)
                      by_cases hi : i ∈ P
                      · simp [ν, hi]; ring
                      · simp [ν, hi]; ring
                    rw [h2]
                    have h3 : inner ℝ ((y' - z) + (y'' - z)) d = - inner ℝ (z - y') d - inner ℝ (z - y'') d := by
                      rw [← neg_sub z y', ← neg_sub z y'', inner_add_left, inner_neg_left, inner_neg_left]; ring
                    rw [h3]
                    linarith
                  · intro i hi
                    simp only [ν, hi, if_false]
                    positivity
                  · intro i hi
                    have h1 := hball z (by rw [Metric.mem_ball, dist_eq_norm]; linarith) i hi
                    have h2 : i ∉ P := fun hP => by have := hy2 i hP; linarith
                    simp [ν, h2, max_eq_right h1.le]
                have hb : ∀ {ι X : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
                    [FiniteDimensional ℝ X] (c : X) (a : ι → X) (M : ℝ) (hM : 0 ≤ M) (A : ι → Prop) [DecidablePred A]
                    (H : ∀ d, 0 ≤ inner ℝ c d + M * ∑ i, (if A i then max (inner ℝ (a i) d) 0 else 0)),
                    ∃ l : ι → ℝ, (∀ i, 0 ≤ l i) ∧ (∀ i, l i ≤ M) ∧ (∀ i, ¬ A i → l i = 0) ∧ c + ∑ i, l i • a i = 0 := by
                  intro ι X _ _ _ _ c a M hM A _ H
                  classical
                  let B : Set (ι → ℝ) := Set.pi Set.univ (fun i => if A i then Set.Icc 0 M else {0})
                  have hBc : IsCompact B := isCompact_univ_pi (fun i => by split_ifs; exact isCompact_Icc; exact isCompact_singleton)
                  have hBx : Convex ℝ B := convex_pi (fun i _ => by split_ifs; exact convex_Icc _ _; exact convex_singleton _)
                  let Φ : (ι → ℝ) →ₗ[ℝ] X := ∑ i, (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ).smulRight (a i)
                  have hΦ : ∀ β, Φ β = ∑ i, β i • a i := by intro β; simp [Φ]
                  have hΦc : Continuous Φ := LinearMap.continuous_of_finiteDimensional Φ
                  by_cases hmem : -c ∈ Φ '' B
                  · obtain ⟨l, hl, hlc⟩ := hmem
                    have hl' : ∀ i, l i ∈ (if A i then Set.Icc (0:ℝ) M else {0}) := fun i => hl i (Set.mem_univ i)
                    refine ⟨l, ?_, ?_, ?_, ?_⟩
                    · intro i; have := hl' i; split_ifs at this
                      · exact this.1
                      · exact (Set.mem_singleton_iff.mp this).ge
                    · intro i; have := hl' i; split_ifs at this
                      · exact this.2
                      · exact (Set.mem_singleton_iff.mp this).le.trans hM
                    · intro i hi; have := hl' i; rw [if_neg hi] at this; exact this
                    · rw [← hΦ, hlc]; simp
                  · exfalso
                    obtain ⟨f, s, hs1, hs2⟩ := geometric_hahn_banach_closed_point (hBx.linear_image Φ) (hBc.image hΦc).isClosed hmem
                    let d : X := (InnerProductSpace.toDual ℝ X).symm f
                    have hd : ∀ w, f w = inner ℝ w d := by
                      intro w
                      rw [real_inner_comm]
                      exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := w) (y := f)).symm
                    let l : ι → ℝ := fun i => if A i then (if 0 ≤ inner ℝ (a i) d then M else 0) else 0
                    have hlB : l ∈ B := by
                      intro i _
                      by_cases hi : A i
                      · simp only [l, hi, if_true]
                        split_ifs <;> simp [hM]
                      · simp [l, hi]
                    have h1 := hs1 (Φ l) ⟨l, hlB, rfl⟩
                    have h2 := H d
                    rw [hd, hΦ, sum_inner] at h1
                    rw [hd, inner_neg_left] at hs2
                    have h3 : ∑ i, inner ℝ (l i • a i) d = M * ∑ i, (if A i then max (inner ℝ (a i) d) 0 else 0) := by
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl (fun i _ => ?_)
                      rw [real_inner_smul_left]
                      by_cases hi : A i
                      · by_cases h0 : 0 ≤ inner ℝ (a i) d
                        · simp [l, hi, h0]
                        · simp [l, hi, h0]
                          exact Or.inr (le_of_not_ge h0)
                      · simp [l, hi]
                    linarith
                have ptdiff : ∀ {n m : ℕ} (x x' : E n) (y y' : E m),
                    ‖(WithLp.toLp 2 (x', y') : Z n m) - WithLp.toLp 2 (x, y)‖ ≤ ‖x' - x‖ + ‖y' - y‖ := by
                  intro n m x x' y y'
                  have : (WithLp.toLp 2 (x', y') : Z n m) - WithLp.toLp 2 (x, y) = WithLp.toLp 2 (x' - x, 0) + WithLp.toLp 2 (0, y' - y) := by
                    rw [← WithLp.toLp_sub, ← WithLp.toLp_add]; simp
                  rw [this]
                  refine (norm_add_le _ _).trans ?_
                  rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]
                have gY : ∀ {n m : ℕ} (h : Z n m → ℝ) (z : Z n m) (v : E m),
                    inner ℝ (gradY h z) v = fderiv ℝ h z (WithLp.toLp 2 (0, v)) := by
                  intro n m h z v
                  have : inner ℝ (gradient h z) (WithLp.toLp 2 (0, v) : Z n m) = fderiv ℝ h z (WithLp.toLp 2 (0, v)) := by
                    rw [gradient]; exact InnerProductSpace.toDual_symm_apply
                  rw [← this, WithLp.prod_inner_apply]
                  simp [gradY]
                have gX : ∀ {n m : ℕ} (h : Z n m → ℝ) (z : Z n m) (v : E n),
                    inner ℝ (gradX h z) v = fderiv ℝ h z (WithLp.toLp 2 (v, 0)) := by
                  intro n m h z v
                  have : inner ℝ (gradient h z) (WithLp.toLp 2 (v, 0) : Z n m) = fderiv ℝ h z (WithLp.toLp 2 (v, 0)) := by
                    rw [gradient]; exact InnerProductSpace.toDual_symm_apply
                  rw [← this, WithLp.prod_inner_apply]
                  simp [gradX]
                have splitd : ∀ {n m : ℕ} (D : Z n m →L[ℝ] ℝ) (u : E n) (v : E m),
                    D (WithLp.toLp 2 (u, v)) = D (WithLp.toLp 2 (u, 0)) + D (WithLp.toLp 2 (0, v)) := by
                  intro n m D u v
                  rw [← map_add, ← WithLp.toLp_add]; simp
                have gcomp : ∀ {n m p : ℕ} (g : Z n m → E p), ContDiff ℝ 1 g → ∀ i, ContDiff ℝ 1 (fun z => g z i) := by
                  intro n m p g hg i
                  exact (contDiff_euclidean.mp hg) i
                have gYcont : ∀ {n m : ℕ} (h : Z n m → ℝ), ContDiff ℝ 1 h → Continuous (gradY h) ∧ Continuous (gradX h) := by
                  intro n m h hh
                  have h1 : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by norm_num)
                  have h2 : Continuous (gradient h) := (InnerProductSpace.toDual ℝ (Z n m)).symm.continuous.comp h1
                  constructor
                  · exact (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)).comp h2
                  · exact (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)).comp h2
                have strict : ∀ {n m : ℕ} (h : Z n m → ℝ), ContDiff ℝ 1 h → ∀ z0 : Z n m, ∀ ω > 0, ∃ η > 0,
                    ∀ z ∈ Metric.ball z0 η, ∀ z' ∈ Metric.ball z0 η, |h z - h z' - fderiv ℝ h z0 (z - z')| ≤ ω * ‖z - z'‖ := by
                  intro n m h hh z0 ω hω
                  have h1 : HasStrictFDerivAt h (fderiv ℝ h z0) z0 := hh.contDiffAt.hasStrictFDerivAt (by norm_num)
                  have h2 := (h1.isLittleO.def hω)
                  obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff_ball.mp h2
                  refine ⟨η, hη, fun z hz z' hz' => ?_⟩
                  have := hb (z, z') (by rw [← ball_prod_same]; exact ⟨hz, hz'⟩)
                  simpa using this
                have EB : ∀ {n m p : ℕ} (g : Z n m → E p) (hg : ContDiff ℝ 1 g) (x : E n) (y : E m) (hR : IsRCR g x y)
                    (P : Set (Fin p)) [DecidablePred (· ∈ P)], ∃ κ η : ℝ, 0 < κ ∧ 0 < η ∧ ∀ x' ∈ Metric.ball x η, ∀ y' ∈ Metric.ball y η,
                      (∃ yh ∈ Metric.ball y η, (∀ i, g (WithLp.toLp 2 (x', yh)) i ≤ 0) ∧ ∀ i ∈ P, g (WithLp.toLp 2 (x', yh)) i = 0) →
                      ∃ y'', (∀ i, g (WithLp.toLp 2 (x', y'')) i ≤ 0) ∧ (∀ i ∈ P, g (WithLp.toLp 2 (x', y'')) i = 0) ∧
                        ‖y'' - y'‖ ≤ κ * ∑ i, (max (g (WithLp.toLp 2 (x', y')) i) 0 + if i ∈ P then |g (WithLp.toLp 2 (x', y')) i| else 0) := by
                  intro n m p g hg x y hR P _
                  obtain ⟨hfeas, δ, hδ, hrk⟩ := hR
                  set z0 : Z n m := WithLp.toLp 2 (x, y) with hz0
                  obtain ⟨C, η1, hC, hη1, hU⟩ := ubound (fun i z => gradY (fun w => g w i) z) z0
                    (fun i => (gYcont _ (gcomp g hg i)).1.continuousAt) (activeLL g x y) δ hδ hrk
                  set ω : ℝ := 1 / (4 * C) with hω
                  have hω0 : 0 < ω := by positivity
                  have hev : ∀ᶠ z in 𝓝 z0, (∀ i, g z0 i < 0 → g z i < 0) ∧ (∀ i, ‖fderiv ℝ (fun w => g w i) z - fderiv ℝ (fun w => g w i) z0‖ < ω) := by
                    rw [eventually_and]
                    constructor
                    · rw [eventually_all]
                      intro i
                      by_cases hi : g z0 i < 0
                      · filter_upwards [(gcomp g hg i).continuous.continuousAt.eventually_lt_const hi] with z hz _ using hz
                      · exact Eventually.of_forall (fun z hz => absurd hz hi)
                    · rw [eventually_all]
                      intro i
                      have : ContinuousAt (fderiv ℝ (fun w => g w i)) z0 := ((gcomp g hg i).continuous_fderiv (by norm_num)).continuousAt
                      rw [Metric.continuousAt_iff'] at this
                      simpa [dist_eq_norm] using this ω hω0
                  obtain ⟨η2, hη2, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
                  choose η3 hη3 hst using fun i => strict _ (gcomp g hg i) z0 ω hω0
                  obtain ⟨η0, hη0, h01, h02, h03⟩ : ∃ η0 : ℝ, 0 < η0 ∧ η0 ≤ η1 ∧ η0 ≤ η2 ∧ ∀ i, η0 ≤ η3 i := by
                    have : ∀ᶠ η0 : ℝ in 𝓝[>] 0, η0 ≤ η1 ∧ η0 ≤ η2 ∧ ∀ i, η0 ≤ η3 i := by
                      have hh : ∀ b : ℝ, 0 < b → ∀ᶠ η0 : ℝ in 𝓝[>] 0, η0 ≤ b := fun b hb =>
                        nhdsWithin_le_nhds ((gt_mem_nhds hb).mono (fun _ h => le_of_lt h))
                      exact (hh _ hη1).and ((hh _ hη2).and (eventually_all.mpr (fun i => hh _ (hη3 i))))
                    obtain ⟨a, ha, hb⟩ := (this.and self_mem_nhdsWithin).exists
                    exact ⟨a, hb, ha⟩
                  refine ⟨2 * C, η0 / 8, by positivity, by positivity, ?_⟩
                  intro x' hx' y' hy' ⟨yh, hyh, hyh1, hyh2⟩
                  rw [Metric.mem_ball, dist_eq_norm] at hx' hy' hyh
                  have hin : ∀ w : E m, ‖w - y‖ < η0 / 2 → (WithLp.toLp 2 (x', w) : Z n m) ∈ Metric.ball z0 η0 := by
                    intro w hw
                    rw [Metric.mem_ball, dist_eq_norm]
                    have := ptdiff x x' y w
                    linarith
                  let CC : Set (E m) := {c | (∀ i, g (WithLp.toLp 2 (x', c)) i ≤ 0) ∧ ∀ i ∈ P, g (WithLp.toLp 2 (x', c)) i = 0}
                  have hptc : Continuous (fun c : E m => (WithLp.toLp 2 (x', c) : Z n m)) :=
                    (WithLp.prod_continuous_toLp 2 _ _).comp (by fun_prop)
                  have hgc : ∀ i, Continuous (fun c : E m => g (WithLp.toLp 2 (x', c)) i) := fun i =>
                    (gcomp g hg i).continuous.comp hptc
                  have hCC : IsClosed CC := by
                    have : CC = (⋂ i, {c | g (WithLp.toLp 2 (x', c)) i ≤ 0}) ∩ ⋂ i, ⋂ (_ : i ∈ P), {c | g (WithLp.toLp 2 (x', c)) i = 0} := by
                      ext c; simp [CC]
                    rw [this]
                    exact (isClosed_iInter (fun i => isClosed_le (hgc i) continuous_const)).inter
                      (isClosed_iInter (fun i => isClosed_iInter (fun _ => isClosed_eq (hgc i) continuous_const)))
                  obtain ⟨y'', hy''C, hdist⟩ := hCC.exists_infDist_eq_dist ⟨yh, hyh1, hyh2⟩ y'
                  have hmin : ∀ c ∈ CC, ‖y'' - y'‖ ≤ ‖c - y'‖ := by
                    intro c hc
                    have := Metric.infDist_le_dist_of_mem (x := y') hc
                    rw [hdist, dist_comm, dist_comm y', dist_eq_norm, dist_eq_norm] at this
                    exact this
                  refine ⟨y'', hy''C.1, hy''C.2, ?_⟩
                  have hy''y : ‖y'' - y‖ < 3 * (η0 / 8) := by
                    have h1 := hmin yh ⟨hyh1, hyh2⟩
                    have h2 : ‖yh - y'‖ ≤ ‖yh - y‖ + ‖y' - y‖ := by
                      have : yh - y' = (yh - y) - (y' - y) := by abel
                      rw [this]; exact norm_sub_le _ _
                    have h3 : ‖y'' - y‖ ≤ ‖y'' - y'‖ + ‖y' - y‖ := by
                      have : y'' - y = (y'' - y') + (y' - y) := by abel
                      rw [this]; exact norm_add_le _ _
                    linarith
                  set S := ∑ i, (max (g (WithLp.toLp 2 (x', y')) i) 0 + if i ∈ P then |g (WithLp.toLp 2 (x', y')) i| else 0) with hS
                  have hSi0 : ∀ i, 0 ≤ (max (g (WithLp.toLp 2 (x', y')) i) 0 + if i ∈ P then |g (WithLp.toLp 2 (x', y')) i| else 0) := by
                    intro i
                    split_ifs <;> positivity
                  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun i _ => hSi0 i)
                  let inr : E m →L[ℝ] Z n m := ((WithLp.prodContinuousLinearEquiv 2 ℝ (E n) (E m)).symm : (E n × E m) →L[ℝ] Z n m) ∘L ContinuousLinearMap.inr ℝ (E n) (E m)
                  have hinr : ∀ v, inr v = WithLp.toLp 2 (0, v) := fun v => rfl
                  have hinrd : ∀ z : E m, HasFDerivAt (fun c : E m => (WithLp.toLp 2 (x', c) : Z n m)) inr z := by
                    intro z
                    have : (fun c : E m => (WithLp.toLp 2 (x', c) : Z n m)) = fun c => WithLp.toLp 2 (x', 0) + inr c := by
                      ext c : 1
                      rw [hinr, ← WithLp.toLp_add]; simp
                    rw [this]
                    exact inr.hasFDerivAt.const_add _
                  have hpen := penalty (fun i (c : E m) => g (WithLp.toLp 2 (x', c)) i)
                    (fun i c => (fderiv ℝ (fun w => g w i) (WithLp.toLp 2 (x', c))).comp inr)
                    (fun i z => (((gcomp g hg i).differentiable (by norm_num)) _).hasFDerivAt.comp z (hinrd z)) P y' y''
                    hy''C.1 hy''C.2 (fun c h1 h2 => hmin c ⟨h1, h2⟩)
                  let F : E m → ℝ := fun z => C * ‖(y' - z) + (y'' - z)‖ * (S + ∑ i, |g (WithLp.toLp 2 (x', z)) i - g (WithLp.toLp 2 (x', y'')) i| + 2 * ω * ‖y' - z‖) - inner ℝ ((y' - z) + (y'' - z)) (y' - z)
                  have hFc : Continuous F := by
                    refine Continuous.sub (Continuous.mul (by fun_prop) ?_) (by fun_prop)
                    refine Continuous.add (Continuous.add continuous_const (continuous_finsetSum _ (fun i _ => ?_))) (by fun_prop)
                    exact ((hgc i).sub continuous_const).abs
                  have hcl : y'' ∈ closure {z | 0 ≤ F z} := by
                    rw [Metric.mem_closure_iff]
                    intro ε hε
                    obtain ⟨z, hz, ν, hν, hνP, hνa⟩ := hpen (min ε (η0 / 8)) (by positivity)
                    refine ⟨z, ?_, by rw [dist_comm, dist_eq_norm]; exact hz.trans_le (min_le_left _ _)⟩
                    have hz' := hz.trans_le (min_le_right _ _)
                    have hzy : ‖z - y‖ < η0 / 2 := by
                      have h3 : ‖z - y‖ ≤ ‖z - y''‖ + ‖y'' - y‖ := by
                        have : z - y = (z - y'') + (y'' - y) := by abel
                        rw [this]; exact norm_add_le _ _
                      linarith
                    have hzin := hin z hzy
                    have hyin := hin y' (by linarith)
                    obtain ⟨l, hl1, hl2, hl3, hl4⟩ := cara (fun i => gradY (fun w => g w i) (WithLp.toLp 2 (x', z))) ν
                    have he : (y' - z) + (y'' - z) = ∑ i, l i • gradY (fun w => g w i) (WithLp.toLp 2 (x', z)) := by
                      rw [hl3]
                      refine ext_inner_right ℝ (fun d => ?_)
                      rw [hν d, sum_inner]
                      refine Finset.sum_congr rfl (fun i _ => ?_)
                      rw [real_inner_smul_left, gY]
                      rfl
                    have hsupp0 : ∀ i, l i ≠ 0 → g (WithLp.toLp 2 (x', y'')) i = 0 := by
                      intro i hi
                      by_contra hne
                      have := lt_of_le_of_ne (hy''C.1 i) hne
                      exact hi (hl2 i (hνa i this))
                    have hsupp : ∀ i, l i ≠ 0 → i ∈ activeLL g x y := by
                      intro i hi
                      by_contra hne
                      have h1 : g z0 i < 0 := lt_of_le_of_ne (hfeas i) hne
                      have h2 := (hball (WithLp.toLp 2 (x', y'')) (Metric.ball_subset_ball h02 (hin y'' (by linarith)))).1 i h1
                      exact (ne_of_lt h2) (hsupp0 i hi)
                    have hlb := hU _ (Metric.ball_subset_ball h01 hzin) l hsupp hl4
                    rw [← he] at hlb
                    have hterm : ∀ i, l i * inner ℝ (gradY (fun w => g w i) (WithLp.toLp 2 (x', z))) (y' - z) ≤
                        |l i| * (S + ∑ i, |g (WithLp.toLp 2 (x', z)) i - g (WithLp.toLp 2 (x', y'')) i| + 2 * ω * ‖y' - z‖) := by
                      intro i
                      rw [gY]
                      have e1 := hst i _ (Metric.ball_subset_ball (h03 i) hyin) _ (Metric.ball_subset_ball (h03 i) hzin)
                      have e2 : (WithLp.toLp 2 (x', y') : Z n m) - WithLp.toLp 2 (x', z) = WithLp.toLp 2 (0, y' - z) := by
                        rw [← WithLp.toLp_sub]; simp
                      rw [e2, WithLp.norm_toLp_snd] at e1
                      have e3 := ((hball _ (Metric.ball_subset_ball h02 hzin)).2 i).le
                      have e4 := (fderiv ℝ (fun w => g w i) (WithLp.toLp 2 (x', z)) - fderiv ℝ (fun w => g w i) z0).le_of_opNorm_le e3 (WithLp.toLp 2 (0, y' - z))
                      rw [WithLp.norm_toLp_snd, Real.norm_eq_abs, sub_apply] at e4
                      set a1 := fderiv ℝ (fun w => g w i) (WithLp.toLp 2 (x', z)) (WithLp.toLp 2 (0, y' - z))
                      set a0 := fderiv ℝ (fun w => g w i) z0 (WithLp.toLp 2 (0, y' - z))
                      set gy := g (WithLp.toLp 2 (x', y')) i with hgy
                      set gz := g (WithLp.toLp 2 (x', z)) i with hgz
                      set gyy := g (WithLp.toLp 2 (x', y'')) i with hgyy
                      have e5 : |a1 - (gy - gz)| ≤ 2 * ω * ‖y' - z‖ := by
                        have : a1 - (gy - gz) = (a1 - a0) - (gy - gz - a0) := by ring
                        rw [this]
                        refine (abs_sub _ _).trans ?_
                        linarith
                      have e6 : l i * (a1 - (gy - gz)) ≤ |l i| * (2 * ω * ‖y' - z‖) := by
                        refine (le_abs_self _).trans ?_
                        rw [abs_mul]; gcongr
                      have e7 : l i * gyy = 0 := by
                        by_cases h : l i = 0
                        · simp [h]
                        · rw [hgyy, hsupp0 i h, mul_zero]
                      have e8 : |gz - gyy| ≤ ∑ i, |g (WithLp.toLp 2 (x', z)) i - g (WithLp.toLp 2 (x', y'')) i| :=
                        Finset.single_le_sum (f := fun i => |g (WithLp.toLp 2 (x', z)) i - g (WithLp.toLp 2 (x', y'')) i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
                      have e9 : - (l i * (gz - gyy)) ≤ |l i| * |gz - gyy| := by
                        rw [← abs_mul]; exact neg_le_abs _
                      have e10 := mul_le_mul_of_nonneg_left e8 (abs_nonneg (l i))
                      have e11 : max gy 0 + (if i ∈ P then |gy| else 0) ≤ S :=
                        Finset.single_le_sum (f := fun i => (max (g (WithLp.toLp 2 (x', y')) i) 0 + if i ∈ P then |g (WithLp.toLp 2 (x', y')) i| else 0)) (fun i _ => hSi0 i) (Finset.mem_univ i)
                      have e12 : l i * gy ≤ |l i| * S := by
                        refine le_trans ?_ (mul_le_mul_of_nonneg_left e11 (abs_nonneg (l i)))
                        by_cases hi : i ∈ P
                        · rw [if_pos hi]
                          have : l i * gy ≤ |l i| * |gy| := by rw [← abs_mul]; exact le_abs_self _
                          have h2 : 0 ≤ |l i| * max gy 0 := by positivity
                          linarith
                        · rw [if_neg hi, add_zero]
                          have hl0 : 0 ≤ l i := by
                            rcases (hνP i hi).eq_or_lt with h | h
                            · rw [hl2 i h.symm]
                            · exact nonneg_of_mul_nonneg_left (hl1 i) h
                          rw [abs_of_nonneg hl0]
                          exact mul_le_mul_of_nonneg_left (le_max_left _ _) hl0
                      nlinarith
                    have hT0 : 0 ≤ (S + ∑ i, |g (WithLp.toLp 2 (x', z)) i - g (WithLp.toLp 2 (x', y'')) i| + 2 * ω * ‖y' - z‖) := by
                      have : 0 ≤ ∑ i, |g (WithLp.toLp 2 (x', z)) i - g (WithLp.toLp 2 (x', y'')) i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
                      positivity
                    show 0 ≤ F z
                    have : inner ℝ ((y' - z) + (y'' - z)) (y' - z) ≤ C * ‖(y' - z) + (y'' - z)‖ * (S + ∑ i, |g (WithLp.toLp 2 (x', z)) i - g (WithLp.toLp 2 (x', y'')) i| + 2 * ω * ‖y' - z‖) := by
                      calc inner ℝ ((y' - z) + (y'' - z)) (y' - z) = ∑ i, l i * inner ℝ (gradY (fun w => g w i) (WithLp.toLp 2 (x', z))) (y' - z) := by
                            rw [he, sum_inner]; simp only [real_inner_smul_left]
                        _ ≤ ∑ i, |l i| * (S + ∑ i, |g (WithLp.toLp 2 (x', z)) i - g (WithLp.toLp 2 (x', y'')) i| + 2 * ω * ‖y' - z‖) := Finset.sum_le_sum (fun i _ => hterm i)
                        _ = (∑ i, |l i|) * (S + ∑ i, |g (WithLp.toLp 2 (x', z)) i - g (WithLp.toLp 2 (x', y'')) i| + 2 * ω * ‖y' - z‖) := by rw [Finset.sum_mul]
                        _ ≤ _ := mul_le_mul_of_nonneg_right hlb hT0
                    simp only [F]
                    linarith
                  have hcl2 : 0 ≤ F y'' := (isClosed_le continuous_const hFc).closure_subset hcl
                  simp only [F, sub_self, add_zero, abs_zero, Finset.sum_const_zero, real_inner_self_eq_norm_sq] at hcl2
                  rw [norm_sub_rev]
                  set b := ‖y' - y''‖
                  have hb : 0 ≤ b := norm_nonneg _
                  have h1 : C * (2 * ω) = 1 / 2 := by rw [hω]; field_simp; norm_num
                  rcases hb.eq_or_lt with h | h
                  · rw [← h]; positivity
                  · have h2 : b * b ≤ b * (C * S + b / 2) := by nlinarith
                    have := le_of_mul_le_mul_left h2 h
                    linarith
                have ptsub : ∀ {n m : ℕ} (a c : E n) (b d : E m), (WithLp.toLp 2 (a, b) : Z n m) - WithLp.toLp 2 (c, d) = WithLp.toLp 2 (a - c, b - d) := by
                  intro n m a c b d
                  rfl
                have ptsmul : ∀ {n m : ℕ} (c : ℝ) (a : E n) (b : E m), c • (WithLp.toLp 2 (a, b) : Z n m) = WithLp.toLp 2 (c • a, c • b) := by
                  intro n m c a b
                  rfl
                have lagr : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {p : ℕ} (f : X → ℝ) (g : Fin p → X → ℝ) (l : Fin p → ℝ) (z0 : X)
                    (_ : DifferentiableAt ℝ f z0) (_ : ∀ i, DifferentiableAt ℝ (g i) z0) (w : X),
                    fderiv ℝ (fun z => f z + ∑ i, l i * g i z) z0 w = fderiv ℝ f z0 w + ∑ i, l i * fderiv ℝ (g i) z0 w := by
                  intro X _ _ p f g l z0 hf hg w
                  have h1 : HasFDerivAt (fun z => f z + ∑ i, l i * g i z) (fderiv ℝ f z0 + ∑ i, l i • fderiv ℝ (g i) z0) z0 := by
                    refine hf.hasFDerivAt.add (HasFDerivAt.fun_sum (fun i _ => ?_))
                    exact (hg i).hasFDerivAt.const_mul (l i)
                  rw [h1.fderiv]
                  simp
                have lip : ∀ {n m : ℕ} (h : Z n m → ℝ), ContDiff ℝ 1 h → ∀ z0 : Z n m, ∃ L > 0, ∃ η > 0,
                    ∀ z ∈ Metric.ball z0 η, ∀ z' ∈ Metric.ball z0 η, |h z - h z'| ≤ L * ‖z - z'‖ := by
                  intro n m h hh z0
                  obtain ⟨η, hη, hb⟩ := strict h hh z0 1 one_pos
                  refine ⟨‖fderiv ℝ h z0‖ + 1, by positivity, η, hη, fun z hz z' hz' => ?_⟩
                  have h1 := hb z hz z' hz'
                  have h2 := (fderiv ℝ h z0).le_opNorm (z - z')
                  rw [Real.norm_eq_abs] at h2
                  have : h z - h z' = (h z - h z' - fderiv ℝ h z0 (z - z')) + fderiv ℝ h z0 (z - z') := by ring
                  rw [this]
                  refine (abs_add_le _ _).trans ?_
                  linarith
                have seqo : ∀ {n m : ℕ} (h : Z n m → ℝ), ContDiff ℝ 1 h → ∀ (z0 : Z n m) (z z' : ℕ → Z n m) (t : ℕ → ℝ) (K : ℝ),
                    (∀ k, 0 < t k) → Tendsto z atTop (𝓝 z0) → Tendsto z' atTop (𝓝 z0) → (∀ᶠ k in atTop, ‖z k - z' k‖ ≤ K * t k) →
                    Tendsto (fun k => (t k)⁻¹ * (h (z k) - h (z' k) - fderiv ℝ h z0 (z k - z' k))) atTop (𝓝 0) := by
                  intro n m h hh z0 z z' t K ht hz hz' hK
                  rw [Metric.tendsto_nhds]
                  intro ε hε
                  obtain ⟨η, hη, hb⟩ := strict h hh z0 (ε / (2 * (|K| + 1))) (by positivity)
                  filter_upwards [hz.eventually (Metric.ball_mem_nhds z0 hη), hz'.eventually (Metric.ball_mem_nhds z0 hη), hK] with k h1 h2 h3
                  have h4 := hb _ h1 _ h2
                  rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (ht k)), inv_mul_lt_iff₀ (ht k)]
                  refine h4.trans_lt ?_
                  have h5 : ‖z k - z' k‖ ≤ (|K| + 1) * t k := h3.trans (by have := ht k; have := le_abs_self K; gcongr; linarith)
                  calc ε / (2 * (|K| + 1)) * ‖z k - z' k‖ ≤ ε / (2 * (|K| + 1)) * ((|K| + 1) * t k) := by gcongr
                    _ = t k * (ε / 2) := by field_simp
                    _ < t k * ε := by have := ht k; gcongr; linarith
                have seqd : ∀ {n m : ℕ} (h : Z n m → ℝ), ContDiff ℝ 1 h → ∀ (z0 : Z n m) (z z' : ℕ → Z n m) (t : ℕ → ℝ) (d : Z n m),
                    (∀ k, 0 < t k) → Tendsto z atTop (𝓝 z0) → Tendsto z' atTop (𝓝 z0) → Tendsto (fun k => (t k)⁻¹ • (z k - z' k)) atTop (𝓝 d) →
                    Tendsto (fun k => (t k)⁻¹ * (h (z k) - h (z' k))) atTop (𝓝 (fderiv ℝ h z0 d)) := by
                  intro n m h hh z0 z z' t d ht hz hz' hd
                  have h1 := seqo h hh z0 z z' t (‖d‖ + 1) ht hz hz' (by
                    have := hd.norm.eventually_lt_const (lt_add_one ‖d‖)
                    filter_upwards [this] with k hk
                    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (ht k), inv_mul_lt_iff₀ (ht k)] at hk
                    linarith)
                  have h2 := ((fderiv ℝ h z0).continuous.tendsto d).comp hd
                  have h3 := h1.add h2
                  rw [zero_add] at h3
                  refine h3.congr (fun k => ?_)
                  simp only [Function.comp_apply, map_smul, smul_eq_mul]
                  ring
                have slope : ∀ {n m : ℕ} (h : Z n m → ℝ), ContDiff ℝ 1 h → ∀ (z d : Z n m),
                    Tendsto (fun s : ℝ => s⁻¹ * (h (z + s • d) - h z)) (𝓝[>] 0) (𝓝 (fderiv ℝ h z d)) := by
                  intro n m h hh z d
                  have h1 : HasFDerivAt h (fderiv ℝ h z) z := (hh.differentiable (by norm_num) z).hasFDerivAt
                  have h2 := (h1.hasLineDerivAt d).tendsto_slope_zero_right
                  simpa using h2
                have nb : ∀ {n : ℕ} (u : E n) (t : ℕ → ℝ) (us : ℕ → E n) (ε δ : ℝ), 0 < ε → 0 < δ → (∀ k, 0 < t k) →
                    Tendsto t atTop (𝓝 0) → Tendsto us atTop (𝓝 u) →
                    ∀ᶠ k in atTop, ∀ᶠ w in 𝓝 (t k • us k), w ∈ DirKKTBilevel.VP.dirNbhd ε δ u := by
                  intro n u t us ε δ hε hδ ht ht0 hus
                  have hlim : Tendsto (fun k => t k • us k) atTop (𝓝 0) := by
                    have := ht0.smul hus; simpa using this
                  have hn : ∀ᶠ k in atTop, ‖t k • us k‖ < ε := by
                    have := hlim.norm; rw [norm_zero] at this
                    exact this.eventually_lt_const hε
                  by_cases hu : u = 0
                  · filter_upwards [hn] with k hk
                    have : IsOpen {w : E n | ‖w‖ < ε} := isOpen_lt (by fun_prop) (by fun_prop)
                    filter_upwards [this.mem_nhds hk] with w hw
                    subst hu
                    exact ⟨hw, by simp⟩
                  · have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
                    have h1 : Tendsto (fun k => δ * ‖us k‖ * ‖u‖ - ‖‖u‖ • us k - ‖us k‖ • u‖) atTop (𝓝 (δ * ‖u‖ * ‖u‖ - ‖‖u‖ • u - ‖u‖ • u‖)) := by
                      refine Tendsto.sub ((hus.norm.const_mul δ).mul_const _) (((hus.const_smul _).sub (hus.norm.smul_const u)).norm)
                    rw [sub_self, norm_zero, sub_zero] at h1
                    have h2 := h1.eventually_const_lt (show 0 < δ * ‖u‖ * ‖u‖ by positivity)
                    filter_upwards [hn, h2] with k hk hk2
                    have : IsOpen {w : E n | ‖w‖ < ε ∧ ‖‖u‖ • w - ‖w‖ • u‖ < δ * ‖w‖ * ‖u‖} :=
                      (show IsOpen {w : E n | ‖w‖ < ε} from isOpen_lt (by fun_prop) (by fun_prop)).inter
                        (show IsOpen {w : E n | ‖‖u‖ • w - ‖w‖ • u‖ < δ * ‖w‖ * ‖u‖} from isOpen_lt (by fun_prop) (by fun_prop))
                    filter_upwards [this.mem_nhds ⟨hk, by
                      have e : ‖u‖ • t k • us k - ‖t k • us k‖ • u = t k • (‖u‖ • us k - ‖us k‖ • u) := by
                        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ht k), smul_sub, smul_comm, mul_smul]
                      rw [e, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (ht k)]
                      have := ht k
                      nlinarith⟩] with w hw
                    exact ⟨hw.1, hw.2.le⟩
                have ptlim : ∀ {n m : ℕ} (x : E n) (y : E m) (xs : ℕ → E n) (ys : ℕ → E m), Tendsto xs atTop (𝓝 x) → Tendsto ys atTop (𝓝 y) →
                    Tendsto (fun k => (WithLp.toLp 2 (xs k, ys k) : Z n m)) atTop (𝓝 (WithLp.toLp 2 (x, y))) := by
                  intro n m x y xs ys hx hy
                  exact ((WithLp.prod_continuous_toLp 2 (E n) (E m)).tendsto (x, y)).comp (hx.prodMk_nhds hy)
                have xslim : ∀ {n : ℕ} (x u : E n) (t : ℕ → ℝ) (us : ℕ → E n),
                    Tendsto t atTop (𝓝 0) → Tendsto us atTop (𝓝 u) → Tendsto (fun k => x + t k • us k) atTop (𝓝 x) := by
                  intro n x u t us ht hu
                  have := (ht.smul hu).const_add x
                  simpa using this
                have EB2 : ∀ {n m p : ℕ} (g : Z n m → E p) (_ : ContDiff ℝ 1 g) (x : E n) (y : E m) (_ : IsRCR g x y)
                    (P : Set (Fin p)), ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ ∀ x' ∈ Metric.ball x η, ∀ x'' ∈ Metric.ball x η, ∀ y' ∈ Metric.ball y η,
                      (∀ i, g (WithLp.toLp 2 (x'', y')) i ≤ 0) → (∀ i ∈ P, g (WithLp.toLp 2 (x'', y')) i = 0) →
                      (∃ yh ∈ Metric.ball y η, (∀ i, g (WithLp.toLp 2 (x', yh)) i ≤ 0) ∧ ∀ i ∈ P, g (WithLp.toLp 2 (x', yh)) i = 0) →
                      ∃ y'', (∀ i, g (WithLp.toLp 2 (x', y'')) i ≤ 0) ∧ (∀ i ∈ P, g (WithLp.toLp 2 (x', y'')) i = 0) ∧
                        ‖y'' - y'‖ ≤ K * ‖x' - x''‖ := by
                  intro n m p g hg x y hR P
                  classical
                  obtain ⟨κ, η, hκ, hη, hEB⟩ := EB g hg x y hR P
                  choose L hL η2 hη2 hlip using fun i => lip _ (gcomp g hg i) (WithLp.toLp 2 (x, y))
                  obtain ⟨η0, hη0, h01, h02⟩ : ∃ η0 : ℝ, 0 < η0 ∧ η0 ≤ η ∧ ∀ i, 2 * η0 ≤ η2 i := by
                    have : ∀ᶠ η0 : ℝ in 𝓝[>] 0, η0 ≤ η ∧ ∀ i, 2 * η0 ≤ η2 i := by
                      have hh : ∀ b : ℝ, 0 < b → ∀ᶠ η0 : ℝ in 𝓝[>] 0, η0 ≤ b := fun b hb =>
                        nhdsWithin_le_nhds ((gt_mem_nhds hb).mono (fun _ h => le_of_lt h))
                      exact (hh _ hη).and (eventually_all.mpr (fun i => (hh (η2 i / 2) (by have := hη2 i; linarith)).mono (fun _ h => by linarith)))
                    obtain ⟨a, ha, hb⟩ := (this.and self_mem_nhdsWithin).exists
                    exact ⟨a, hb, ha⟩
                  have hLs : 0 ≤ ∑ i, 2 * L i := Finset.sum_nonneg (fun i _ => by have := hL i; linarith)
                  refine ⟨κ * (∑ i, 2 * L i) + 1, η0, by positivity, hη0, ?_⟩
                  intro x' hx' x'' hx'' y' hy' hf hfP ⟨yh, hyh, hyh2⟩
                  obtain ⟨y'', h1, h2, h3⟩ := hEB x' (Metric.ball_subset_ball h01 hx') y' (Metric.ball_subset_ball h01 hy')
                    ⟨yh, Metric.ball_subset_ball h01 hyh, hyh2⟩
                  refine ⟨y'', h1, h2, h3.trans ?_⟩
                  have hsum : ∑ i, (max (g (WithLp.toLp 2 (x', y')) i) 0 + if i ∈ P then |g (WithLp.toLp 2 (x', y')) i| else 0) ≤
                      ∑ i, 2 * L i * ‖x' - x''‖ := by
                    refine Finset.sum_le_sum (fun i _ => ?_)
                    rw [Metric.mem_ball, dist_eq_norm] at hx' hx'' hy'
                    have hin : ∀ w : E n, ‖w - x‖ < η0 → (WithLp.toLp 2 (w, y') : Z n m) ∈ Metric.ball (WithLp.toLp 2 (x, y)) (η2 i) := by
                      intro w hw
                      rw [Metric.mem_ball, dist_eq_norm]
                      have := ptdiff x w y y'
                      have := h02 i
                      linarith
                    have h4 := hlip i _ (hin x' hx') _ (hin x'' hx'')
                    have h5 := ptdiff x'' x' y' y'
                    rw [sub_self, norm_zero, add_zero] at h5
                    have h6 := h4.trans (mul_le_mul_of_nonneg_left h5 (hL i).le)
                    have h7 := abs_le.mp h6
                    have h8 := hf i
                    have h9 : 0 ≤ L i * ‖x' - x''‖ := by have := hL i; positivity
                    have h10 : max (g (WithLp.toLp 2 (x', y')) i) 0 ≤ L i * ‖x' - x''‖ := max_le (by linarith [h7.2]) h9
                    split_ifs with hi
                    · have h11 := hfP i hi
                      rw [h11, sub_zero] at h6
                      linarith
                    · linarith
                  rw [← Finset.sum_mul] at hsum
                  have h12 : 0 ≤ ‖x' - x''‖ := norm_nonneg _
                  nlinarith
                have Test : ∀ {n m p : ℕ} (f : Z n m → ℝ) (g : Z n m → E p) (_ : ContDiff ℝ 1 f) (_ : ContDiff ℝ 1 g)
                    (x u : E n) (y : E m) (κ ε δ : ℝ), 0 < κ → 0 < ε → 0 < δ →
                    (∀ x', x' - x ∈ DirKKTBilevel.VP.dirNbhd ε δ u → ∀ y' ∈ Metric.ball y ε, ∃ y'' ∈ feasLL g x',
                      ‖y'' - y'‖ ≤ κ * ∑ i, max (g (WithLp.toLp 2 (x', y')) i) 0) →
                    ∃ M η : ℝ, 0 < M ∧ 0 < η ∧ ∀ x1 ∈ Metric.ball x η, ∀ y1 ∈ Metric.ball y η, y1 ∈ feasLL g x1 →
                      ∀ (u' : E n) (v' : E m) (ℓ : ℝ), (∀ᶠ s : ℝ in 𝓝[>] 0, x1 + s • u' - x ∈ DirKKTBilevel.VP.dirNbhd ε δ u) →
                      (∀ e > 0, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ y' ∈ feasLL g (x1 + s • u'), f (WithLp.toLp 2 (x1, y1)) + s * (ℓ - e) ≤ f (WithLp.toLp 2 (x1 + s • u', y'))) →
                      ℓ ≤ fderiv ℝ f (WithLp.toLp 2 (x1, y1)) (WithLp.toLp 2 (u', v')) +
                        M * ∑ i, (if g (WithLp.toLp 2 (x1, y1)) i = 0 then max (fderiv ℝ (fun w => g w i) (WithLp.toLp 2 (x1, y1)) (WithLp.toLp 2 (u', v'))) 0 else 0) := by
                  intro n m p f g hf hg x u y κ ε δ hκ hε hδ hRS
                  obtain ⟨L, hL, r, hr, hlip⟩ := lip f hf (WithLp.toLp 2 (x, y))
                  refine ⟨L * κ, min ε (r / 4), by positivity, by positivity, ?_⟩
                  intro x1 hx1 y1 hy1 hfe u' v' ℓ hnb hlow
                  refine le_of_forall_pos_sub_le (fun e he => ?_)
                  set z1 : Z n m := WithLp.toLp 2 (x1, y1) with hz1
                  set d : Z n m := WithLp.toLp 2 (u', v') with hd
                  have hpt : ∀ s : ℝ, (WithLp.toLp 2 (x1 + s • u', y1 + s • v') : Z n m) = z1 + s • d := by
                    intro s; rw [hz1, hd, ← WithLp.toLp_smul, ← WithLp.toLp_add]; rfl
                  have hsl : ∀ i, Tendsto (fun s : ℝ => s⁻¹ * max (g (z1 + s • d) i) 0) (𝓝[>] 0)
                      (𝓝 (if g z1 i = 0 then max (fderiv ℝ (fun w => g w i) z1 d) 0 else 0)) := by
                    intro i
                    by_cases hi : g z1 i = 0
                    · rw [if_pos hi]
                      have h1 := (slope _ (gcomp g hg i) z1 d).max (tendsto_const_nhds (x := (0:ℝ)))
                      refine h1.congr' ?_
                      filter_upwards [self_mem_nhdsWithin] with s hs
                      rw [hi, sub_zero, mul_max_of_nonneg _ _ (inv_pos.mpr hs).le, mul_zero]
                    · rw [if_neg hi]
                      have hlt : g z1 i < 0 := lt_of_le_of_ne (hfe i) hi
                      have hc : Tendsto (fun s : ℝ => g (z1 + s • d) i) (𝓝[>] 0) (𝓝 (g z1 i)) := by
                        have : Continuous (fun s : ℝ => g (z1 + s • d) i) := (gcomp g hg i).continuous.comp (by fun_prop)
                        have h2 := this.tendsto 0
                        simp only [zero_smul, add_zero] at h2
                        exact h2.mono_left nhdsWithin_le_nhds
                      refine (tendsto_const_nhds (x := (0:ℝ))).congr' ?_
                      filter_upwards [hc.eventually_lt_const hlt] with s hs
                      rw [max_eq_right hs.le, mul_zero]
                  have hsum := tendsto_finsetSum Finset.univ (fun i _ => hsl i)
                  have hlim := (slope f hf z1 d).add (hsum.const_mul (L * κ))
                  have hs0 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
                  have hsum0 : Tendsto (fun s : ℝ => κ * ∑ i, max (g (z1 + s • d) i) 0) (𝓝[>] 0) (𝓝 0) := by
                    have h1 := (hs0.mul hsum).const_mul κ
                    rw [zero_mul, mul_zero] at h1
                    refine h1.congr' ?_
                    filter_upwards [self_mem_nhdsWithin] with s hs
                    rw [← Finset.mul_sum, ← mul_assoc s, mul_inv_cancel₀ (ne_of_gt hs), one_mul]
                  have hx1' : Tendsto (fun s : ℝ => x1 + s • u') (𝓝[>] 0) (𝓝 x1) := by
                    have : Continuous (fun s : ℝ => x1 + s • u') := by fun_prop
                    have h2 := this.tendsto 0
                    simp only [zero_smul, add_zero] at h2
                    exact h2.mono_left nhdsWithin_le_nhds
                  have hy1' : Tendsto (fun s : ℝ => y1 + s • v') (𝓝[>] 0) (𝓝 y1) := by
                    have : Continuous (fun s : ℝ => y1 + s • v') := by fun_prop
                    have h2 := this.tendsto 0
                    simp only [zero_smul, add_zero] at h2
                    exact h2.mono_left nhdsWithin_le_nhds
                  refine ge_of_tendsto hlim ?_
                  have hx1r : x1 ∈ Metric.ball x (r / 4) := Metric.ball_subset_ball (min_le_right _ _) hx1
                  have hy1r : y1 ∈ Metric.ball y (r / 4) := Metric.ball_subset_ball (min_le_right _ _) hy1
                  have hy1e : y1 ∈ Metric.ball y ε := Metric.ball_subset_ball (min_le_left _ _) hy1
                  filter_upwards [self_mem_nhdsWithin, hnb, hlow e he, hsum0.eventually_lt_const (show 0 < r / 4 by positivity),
                    hx1'.eventually (Metric.isOpen_ball.mem_nhds hx1r), hy1'.eventually (Metric.isOpen_ball.mem_nhds hy1r),
                    hy1'.eventually (Metric.isOpen_ball.mem_nhds hy1e)] with s hs h1 h2 h3 h4 h5 h6
                  obtain ⟨y'', hy'', hyd⟩ := hRS _ h1 _ h6
                  rw [hpt] at hyd
                  have h7 := h2 y'' hy''
                  rw [dist_eq_norm] at h4 h5
                  have hb1 : (WithLp.toLp 2 (x1 + s • u', y1 + s • v') : Z n m) ∈ Metric.ball (WithLp.toLp 2 (x, y)) r := by
                    rw [Metric.mem_ball, dist_eq_norm]
                    have := ptdiff x (x1 + s • u') y (y1 + s • v')
                    linarith
                  have hb2 : (WithLp.toLp 2 (x1 + s • u', y'') : Z n m) ∈ Metric.ball (WithLp.toLp 2 (x, y)) r := by
                    rw [Metric.mem_ball, dist_eq_norm]
                    have e1 := ptdiff x (x1 + s • u') y y''
                    have e2 : ‖y'' - y‖ ≤ ‖y'' - (y1 + s • v')‖ + ‖y1 + s • v' - y‖ := by
                      have : y'' - y = (y'' - (y1 + s • v')) + (y1 + s • v' - y) := by abel
                      rw [this]; exact norm_add_le _ _
                    linarith
                  have h8 := hlip _ hb2 _ hb1
                  have h9 := ptdiff (x1 + s • u') (x1 + s • u') (y1 + s • v') y''
                  rw [sub_self, norm_zero, zero_add] at h9
                  have h10 := h8.trans (mul_le_mul_of_nonneg_left (h9.trans hyd) hL.le)
                  rw [hpt] at h10
                  have h11 := (abs_le.mp h10).2
                  have hs' : (0:ℝ) < s := hs
                  have h12 : s * (ℓ - e) ≤ f (z1 + s • d) - f z1 + L * κ * ∑ i, max (g (z1 + s • d) i) 0 := by
                    have : L * (κ * ∑ i, max (g (z1 + s • d) i) 0) = L * κ * ∑ i, max (g (z1 + s • d) i) 0 := by ring
                    linarith
                  rw [← Finset.mul_sum]
                  have h13 : s⁻¹ * (f (z1 + s • d) - f z1) + L * κ * (s⁻¹ * ∑ i, max (g (z1 + s • d) i) 0) = s⁻¹ * (f (z1 + s • d) - f z1 + L * κ * ∑ i, max (g (z1 + s • d) i) 0) := by ring
                  rw [h13, le_inv_mul_iff₀ hs']
                  exact h12
                have UP : ∀ {n m p : ℕ} (f : Z n m → ℝ) (g : Z n m → E p) (_ : ContDiff ℝ 1 f) (_ : ContDiff ℝ 1 g)
                    (x u : E n) (y : E m) (κ ε δ : ℝ), 0 < κ → 0 < ε → 0 < δ →
                    (∀ x', x' - x ∈ DirKKTBilevel.VP.dirNbhd ε δ u → ∀ y' ∈ Metric.ball y ε, ∃ y'' ∈ feasLL g x',
                      ‖y'' - y'‖ ≤ κ * ∑ i, max (g (WithLp.toLp 2 (x', y')) i) 0) → y ∈ feasLL g x →
                    ∀ v ∈ linLL g x y u, ∀ (t : ℕ → ℝ) (us : ℕ → E n), (∀ k, 0 < t k) →
                    Tendsto t atTop (𝓝 0) → Tendsto us atTop (𝓝 u) → ∀ e > 0, ∀ᶠ k in atTop, ∃ y'' ∈ feasLL g (x + t k • us k),
                      f (WithLp.toLp 2 (x + t k • us k, y'')) ≤ f (WithLp.toLp 2 (x, y)) + t k * (fderiv ℝ f (WithLp.toLp 2 (x, y)) (WithLp.toLp 2 (u, v)) + e) := by
                  intro n m p f g hf hg x u y κ ε δ hκ hε hδ hRS hfe v hv t us ht ht0 hus e he
                  obtain ⟨L, hL, r, hr, hlip⟩ := lip f hf (WithLp.toLp 2 (x, y))
                  set z0 : Z n m := WithLp.toLp 2 (x, y) with hz0
                  set d : Z n m := WithLp.toLp 2 (u, v) with hd
                  have hxs := xslim x u t us ht0 hus
                  have hys : Tendsto (fun k => y + t k • v) atTop (𝓝 y) := xslim y v t (fun _ => v) ht0 tendsto_const_nhds
                  let zs : ℕ → Z n m := fun k => WithLp.toLp 2 (x + t k • us k, y + t k • v)
                  have hzs : Tendsto zs atTop (𝓝 z0) := ptlim x y _ _ hxs hys
                  have hzd : Tendsto (fun k => (t k)⁻¹ • (zs k - z0)) atTop (𝓝 d) := by
                    have h1 := ptlim u v us (fun _ => v) hus tendsto_const_nhds
                    refine h1.congr (fun k => ?_)
                    have : zs k - z0 = t k • WithLp.toLp 2 (us k, v) := by
                      rw [← WithLp.toLp_smul]
                      simp only [zs, hz0]
                      rw [← WithLp.toLp_sub]
                      simp
                    rw [this, smul_smul, inv_mul_cancel₀ (ht k).ne', one_smul]
                  have hfd := seqd f hf z0 zs (fun _ => z0) t d ht hzs tendsto_const_nhds hzd
                  have hsl : ∀ i, Tendsto (fun k => (t k)⁻¹ * max (g (zs k) i) 0) atTop (𝓝 0) := by
                    intro i
                    by_cases hi : g z0 i = 0
                    · have h1 := (seqd _ (gcomp g hg i) z0 zs (fun _ => z0) t d ht hzs tendsto_const_nhds hzd).max (tendsto_const_nhds (x := (0:ℝ)))
                      rw [max_eq_right (hv i hi)] at h1
                      refine h1.congr (fun k => ?_)
                      rw [hi, sub_zero, mul_max_of_nonneg _ _ (inv_pos.mpr (ht k)).le, mul_zero]
                    · have hlt : g z0 i < 0 := lt_of_le_of_ne (hfe i) hi
                      have hc : Tendsto (fun k => g (zs k) i) atTop (𝓝 (g z0 i)) := ((gcomp g hg i).continuous.tendsto z0).comp hzs
                      refine (tendsto_const_nhds (x := (0:ℝ))).congr' ?_
                      filter_upwards [hc.eventually_lt_const hlt] with k hk
                      rw [max_eq_right hk.le, mul_zero]
                  have hsum := tendsto_finsetSum Finset.univ (fun i _ => hsl i)
                  rw [Finset.sum_const_zero] at hsum
                  have hlim := hfd.add (hsum.const_mul (L * κ))
                  rw [mul_zero, add_zero] at hlim
                  have hsum0 : Tendsto (fun k => κ * ∑ i, max (g (zs k) i) 0) atTop (𝓝 0) := by
                    have h1 := (ht0.mul hsum).const_mul κ
                    rw [zero_mul, mul_zero] at h1
                    refine h1.congr (fun k => ?_)
                    rw [← Finset.mul_sum, ← mul_assoc (t k), mul_inv_cancel₀ (ht k).ne', one_mul]
                  filter_upwards [nb u t us ε δ hε hδ ht ht0 hus, hlim.eventually_lt_const (lt_add_of_pos_right _ he),
                    hsum0.eventually_lt_const (show 0 < r / 4 by positivity), hxs.eventually (Metric.ball_mem_nhds x (show 0 < r / 4 by positivity)),
                    hys.eventually (Metric.ball_mem_nhds y (show 0 < r / 4 by positivity)), hys.eventually (Metric.ball_mem_nhds y hε)] with k h1 h2 h3 h4 h5 h6
                  obtain ⟨y'', hy'', hyd⟩ := hRS (x + t k • us k) (by simpa using h1.self_of_nhds) _ h6
                  refine ⟨y'', hy'', ?_⟩
                  rw [dist_eq_norm] at h4 h5
                  have hb1 : zs k ∈ Metric.ball z0 r := by
                    rw [Metric.mem_ball, dist_eq_norm]
                    have := ptdiff x (x + t k • us k) y (y + t k • v)
                    linarith
                  have hb2 : (WithLp.toLp 2 (x + t k • us k, y'') : Z n m) ∈ Metric.ball z0 r := by
                    rw [Metric.mem_ball, dist_eq_norm]
                    have e1 := ptdiff x (x + t k • us k) y y''
                    have e2 : ‖y'' - y‖ ≤ ‖y'' - (y + t k • v)‖ + ‖y + t k • v - y‖ := by
                      have : y'' - y = (y'' - (y + t k • v)) + (y + t k • v - y) := by abel
                      rw [this]; exact norm_add_le _ _
                    have e3 : κ * ∑ i, max (g (zs k) i) 0 = κ * ∑ i, max (g (WithLp.toLp 2 (x + t k • us k, y + t k • v)) i) 0 := rfl
                    linarith
                  have h8 := hlip _ hb2 _ hb1
                  have h9 := ptdiff (x + t k • us k) (x + t k • us k) (y + t k • v) y''
                  rw [sub_self, norm_zero, zero_add] at h9
                  have h10 := h8.trans (mul_le_mul_of_nonneg_left (h9.trans hyd) hL.le)
                  have h11 := (abs_le.mp h10).2
                  have h12 : (t k)⁻¹ * (f (zs k) - f z0) + L * κ * ∑ i, (t k)⁻¹ * max (g (zs k) i) 0 = (t k)⁻¹ * (f (zs k) - f z0 + L * κ * ∑ i, max (g (zs k) i) 0) := by
                    rw [← Finset.mul_sum]; ring
                  rw [h12, inv_mul_lt_iff₀ (ht k)] at h2
                  have e3 : L * (κ * ∑ i, max (g (WithLp.toLp 2 (x + t k • us k, y + t k • v)) i) 0) = L * κ * ∑ i, max (g (zs k) i) 0 := by
                    simp only [zs]; ring
                  linarith
                have LOW : ∀ {n m p : ℕ} (f : Z n m → ℝ) (g : Z n m → E p) (_ : ContDiff ℝ 1 f) (_ : ContDiff ℝ 1 g)
                    (x u : E n) (y : E m) (_ : y ∈ solMap f g x) (_ : IsRCR g x y)
                    (t : ℕ → ℝ) (us : ℕ → E n) (_ : ∀ k, 0 < t k) (_ : Tendsto t atTop (𝓝 0)) (_ : Tendsto us atTop (𝓝 u))
                    (ys : ℕ → E m) (_ : Tendsto ys atTop (𝓝 y)) (_ : ∀ k, ys k ∈ solMap f g (x + t k • us k))
                    (ls : ℕ → Fin p → ℝ) (l : Fin p → ℝ) (_ : ∀ k i, 0 ≤ ls k i) (_ : Tendsto ls atTop (𝓝 l))
                    (_ : ∀ k i, ls k i * g (WithLp.toLp 2 (x + t k • us k, ys k)) i = 0)
                    (_ : ∀ k, gradY f (WithLp.toLp 2 (x + t k • us k, ys k)) + ∑ i, ls k i • gradY (fun w => g w i) (WithLp.toLp 2 (x + t k • us k, ys k)) = 0),
                    (WithLp.toLp 2 l : E p) ∈ lagMult f g x y ∧ ∃ v ∈ linLL g x y u,
                      fderiv ℝ f (WithLp.toLp 2 (x, y)) (WithLp.toLp 2 (u, v)) = lagDerivX f g x y (WithLp.toLp 2 l) u ∧
                      ∀ e > 0, ∀ᶠ k in atTop, f (WithLp.toLp 2 (x, y)) + t k * (lagDerivX f g x y (WithLp.toLp 2 l) u - e) ≤ f (WithLp.toLp 2 (x + t k • us k, ys k)) := by
                  intro n m p f g hf hg x u y hsol hR t us ht ht0 hus ys hys hyS ls l hls0 hls hcs hstat
                  set z0 : Z n m := WithLp.toLp 2 (x, y) with hz0
                  have hxs := xslim x u t us ht0 hus
                  let zs : ℕ → Z n m := fun k => WithLp.toLp 2 (x + t k • us k, ys k)
                  have hzs : Tendsto zs atTop (𝓝 z0) := ptlim x y _ _ hxs hys
                  have hlsi : ∀ i, Tendsto (fun k => ls k i) atTop (𝓝 (l i)) := fun i => (tendsto_pi_nhds.mp hls) i
                  have hgz : ∀ i, Tendsto (fun k => g (zs k) i) atTop (𝓝 (g z0 i)) := fun i => ((gcomp g hg i).continuous.tendsto z0).comp hzs
                  have hl0 : ∀ i, 0 ≤ l i := fun i => ge_of_tendsto (hlsi i) (Eventually.of_forall (fun k => hls0 k i))
                  have hlg : ∀ i, l i * g z0 i = 0 := by
                    intro i
                    have h1 := (hlsi i).mul (hgz i)
                    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr (fun k => (hcs k i).symm))
                  have hst : gradY f z0 + ∑ i, l i • gradY (fun w => g w i) z0 = 0 := by
                    have h1 : Tendsto (fun k => gradY f (zs k) + ∑ i, ls k i • gradY (fun w => g w i) (zs k)) atTop
                        (𝓝 (gradY f z0 + ∑ i, l i • gradY (fun w => g w i) z0)) := by
                      refine (((gYcont f hf).1.tendsto z0).comp hzs).add (tendsto_finsetSum _ (fun i _ => ?_))
                      exact (hlsi i).smul ((((gYcont _ (gcomp g hg i)).1).tendsto z0).comp hzs)
                    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr (fun k => (hstat k).symm))
                  refine ⟨⟨hl0, ?_, hst⟩, ?_⟩
                  · exact Finset.sum_eq_zero (fun i _ => hlg i)
                  -- stationarity in y, in fderiv form
                  have hstv : ∀ v : E m, fderiv ℝ f z0 (WithLp.toLp 2 (0, v)) + ∑ i, l i * fderiv ℝ (fun w => g w i) z0 (WithLp.toLp 2 (0, v)) = 0 := by
                    intro v
                    have h1 := congrArg (fun w => inner ℝ w v) hst
                    simp only [inner_add_left, sum_inner, real_inner_smul_left, gY, inner_zero_left] at h1
                    exact h1
                  let P : Set (Fin p) := {i | l i ≠ 0}
                  have hP0 : ∀ i ∈ P, g z0 i = 0 := fun i hi => by
                    rcases mul_eq_zero.mp (hlg i) with h | h
                    · exact absurd h hi
                    · exact h
                  have hPk : ∀ᶠ k in atTop, ∀ i ∈ P, g (zs k) i = 0 := by
                    rw [eventually_all]
                    intro i
                    by_cases hi : l i = 0
                    · exact Eventually.of_forall (fun k hk => absurd hi hk)
                    · filter_upwards [(hlsi i).eventually_ne hi] with k hk _
                      rcases mul_eq_zero.mp (hcs k i) with h | h
                      · exact absurd h hk
                      · exact h
                  obtain ⟨K, η, hK, hη, hEB⟩ := EB2 g hg x y hR P
                  have hgood : ∀ᶠ k in atTop, (x + t k • us k) ∈ Metric.ball x η ∧ ys k ∈ Metric.ball y η ∧ ∀ i ∈ P, g (zs k) i = 0 :=
                    (hxs.eventually (Metric.ball_mem_nhds x hη)).and ((hys.eventually (Metric.ball_mem_nhds y hη)).and hPk)
                  have hxd : ∀ k, ‖(x + t k • us k) - x‖ = t k * ‖us k‖ := by
                    intro k; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (ht k)]
                  have husb : ∀ᶠ k in atTop, ‖us k‖ ≤ ‖u‖ + 1 := (hus.norm.eventually_lt_const (lt_add_one _)).mono (fun _ h => h.le)
                  have hlagu : ∀ u' : E n, lagDerivX f g x y (WithLp.toLp 2 l) u' = fderiv ℝ f z0 (WithLp.toLp 2 (u', 0)) + ∑ i, l i * fderiv ℝ (fun z => g z i) z0 (WithLp.toLp 2 (u', 0)) := fun u' => rfl
                  have hts0 : Tendsto (fun k => t k * ‖us k‖) atTop (𝓝 0) := by
                    have := ht0.mul hus.norm; simpa using this
                  -- the Lagrangian
                  let h : Z n m → ℝ := fun z => f z + ∑ i, l i * g z i
                  have hh : ContDiff ℝ 1 h := hf.add (ContDiff.sum (fun i _ => contDiff_const.mul (gcomp g hg i)))
                  have hDh : ∀ w, fderiv ℝ h z0 w = fderiv ℝ f z0 w + ∑ i, l i * fderiv ℝ (fun z => g z i) z0 w := by
                    intro w
                    exact lagr f (fun i z => g z i) l z0 (hf.differentiable (by norm_num) z0) (fun i => (gcomp g hg i).differentiable (by norm_num) z0) w
                  have hhval : ∀ z, (∀ i ∈ P, g z i = 0) → h z = f z := by
                    intro z hz
                    have : ∑ i, l i * g z i = 0 := by
                      refine Finset.sum_eq_zero (fun i _ => ?_)
                      by_cases hi : l i = 0
                      · rw [hi, zero_mul]
                      · rw [hz i hi, mul_zero]
                    simp only [h, this, add_zero]
                  -- part b
                  have hexa : ∀ k, ∃ a : E m, ‖a - y‖ ≤ K * (t k * ‖us k‖) ∧ (((x + t k • us k) ∈ Metric.ball x η ∧ ys k ∈ Metric.ball y η ∧ ∀ i ∈ P, g (zs k) i = 0) →
                      (∀ i, g (WithLp.toLp 2 (x + t k • us k, a)) i ≤ 0) ∧ ∀ i ∈ P, g (WithLp.toLp 2 (x + t k • us k, a)) i = 0) := by
                    intro k
                    by_cases hk : (x + t k • us k) ∈ Metric.ball x η ∧ ys k ∈ Metric.ball y η ∧ ∀ i ∈ P, g (zs k) i = 0
                    · obtain ⟨a, h1, h2, h3⟩ := hEB (x + t k • us k) hk.1 x (Metric.mem_ball_self hη) y (Metric.mem_ball_self hη) hsol.1 hP0
                        ⟨ys k, hk.2.1, (hyS k).1, hk.2.2⟩
                      rw [hxd] at h3
                      exact ⟨a, h3, fun _ => ⟨h1, h2⟩⟩
                    · refine ⟨y, ?_, fun h => absurd h hk⟩
                      rw [sub_self, norm_zero]
                      have := ht k
                      positivity
                  choose a ha1 ha2 using hexa
                  have hwb : ∀ᶠ k in atTop, (t k)⁻¹ • (a k - y) ∈ Metric.closedBall (0 : E m) (K * (‖u‖ + 1)) := by
                    filter_upwards [husb] with k hk
                    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (ht k), inv_mul_le_iff₀ (ht k)]
                    refine (ha1 k).trans ?_
                    have := ht k
                    calc K * (t k * ‖us k‖) ≤ K * (t k * (‖u‖ + 1)) := by gcongr
                      _ = _ := by ring
                  obtain ⟨v, _, φ, hφ, hv⟩ := tendsto_subseq_of_frequently_bounded Metric.isBounded_closedBall hwb.frequently
                  have hφt := hφ.tendsto_atTop
                  have haz : Tendsto (fun k => (WithLp.toLp 2 (x + t (φ k) • us (φ k), a (φ k)) : Z n m)) atTop (𝓝 z0) := by
                    refine ptlim x y _ _ (hxs.comp hφt) ?_
                    have h1 := xslim y v (t ∘ φ) _ (ht0.comp hφt) hv
                    refine h1.congr (fun k => ?_)
                    simp only [Function.comp_apply]
                    rw [smul_smul, mul_inv_cancel₀ (ht _).ne', one_smul, add_sub_cancel]
                  have had : Tendsto (fun k => ((t ∘ φ) k)⁻¹ • ((WithLp.toLp 2 (x + t (φ k) • us (φ k), a (φ k)) : Z n m) - z0)) atTop (𝓝 (WithLp.toLp 2 (u, v))) := by
                    have h1 := ptlim u v (us ∘ φ) _ (hus.comp hφt) hv
                    refine h1.congr (fun k => ?_)
                    simp only [Function.comp_apply]
                    rw [hz0, ptsub, ptsmul, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ht _).ne', one_smul]
                  have hgd : ∀ i, g z0 i = 0 → Tendsto (fun k => (t (φ k))⁻¹ * g (WithLp.toLp 2 (x + t (φ k) • us (φ k), a (φ k))) i) atTop (𝓝 (fderiv ℝ (fun w => g w i) z0 (WithLp.toLp 2 (u, v)))) := by
                    intro i hi
                    have h1 := seqd _ (gcomp g hg i) z0 _ (fun _ => z0) (t ∘ φ) _ (fun k => ht _) haz tendsto_const_nhds had
                    refine h1.congr (fun k => ?_)
                    simp only [Function.comp_apply, hi, sub_zero]
                  have hgoodφ := hφt.eventually hgood
                  have hvL : v ∈ linLL g x y u := by
                    intro i hi
                    refine le_of_tendsto (hgd i hi) ?_
                    filter_upwards [hgoodφ] with k hk
                    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (ht _)).le ((ha2 _ hk).1 i)
                  have hvP : ∀ i, l i * fderiv ℝ (fun w => g w i) z0 (WithLp.toLp 2 (u, v)) = 0 := by
                    intro i
                    by_cases hi : l i = 0
                    · rw [hi, zero_mul]
                    · have h1 := hgd i (hP0 i hi)
                      have h2 : Tendsto (fun k => (t (φ k))⁻¹ * g (WithLp.toLp 2 (x + t (φ k) • us (φ k), a (φ k))) i) atTop (𝓝 0) := by
                        refine tendsto_const_nhds.congr' ?_
                        filter_upwards [hgoodφ] with k hk
                        rw [(ha2 _ hk).2 i hi, mul_zero]
                      rw [tendsto_nhds_unique h1 h2, mul_zero]
                  refine ⟨v, hvL, ?_, ?_⟩
                  · rw [hlagu]
                    have h1 := hstv v
                    have h2 : ∑ i, l i * fderiv ℝ (fun w => g w i) z0 (WithLp.toLp 2 (u, v)) = 0 := Finset.sum_eq_zero (fun i _ => hvP i)
                    have h3 : ∑ i, l i * fderiv ℝ (fun w => g w i) z0 (WithLp.toLp 2 (u, v)) = ∑ i, l i * fderiv ℝ (fun w => g w i) z0 (WithLp.toLp 2 (u, 0)) + ∑ i, l i * fderiv ℝ (fun w => g w i) z0 (WithLp.toLp 2 (0, v)) := by
                      rw [← Finset.sum_add_distrib]
                      refine Finset.sum_congr rfl (fun i _ => ?_)
                      rw [splitd (fderiv ℝ (fun w => g w i) z0) u v, mul_add]
                    rw [splitd (fderiv ℝ f z0) u v]
                    linarith
                  · -- part c
                    intro e he
                    have hexb : ∀ k, ∃ b : E m, ‖b - ys k‖ ≤ K * (t k * ‖us k‖) ∧ (((x + t k • us k) ∈ Metric.ball x η ∧ ys k ∈ Metric.ball y η ∧ ∀ i ∈ P, g (zs k) i = 0) →
                        (∀ i, g (WithLp.toLp 2 (x, b)) i ≤ 0) ∧ ∀ i ∈ P, g (WithLp.toLp 2 (x, b)) i = 0) := by
                      intro k
                      by_cases hk : (x + t k • us k) ∈ Metric.ball x η ∧ ys k ∈ Metric.ball y η ∧ ∀ i ∈ P, g (zs k) i = 0
                      · obtain ⟨b, h1, h2, h3⟩ := hEB x (Metric.mem_ball_self hη) (x + t k • us k) hk.1 (ys k) hk.2.1 (hyS k).1 hk.2.2
                          ⟨y, Metric.mem_ball_self hη, hsol.1, hP0⟩
                        rw [norm_sub_rev x, hxd] at h3
                        exact ⟨b, h3, fun _ => ⟨h1, h2⟩⟩
                      · refine ⟨ys k, ?_, fun h => absurd h hk⟩
                        rw [sub_self, norm_zero]
                        have := ht k
                        positivity
                    choose b hb1 hb2 using hexb
                    have hby : Tendsto b atTop (𝓝 y) := by
                      have h1 : Tendsto (fun k => b k - ys k) atTop (𝓝 0) :=
                        squeeze_zero_norm hb1 (by simpa using hts0.const_mul K)
                      have h2 := h1.add hys
                      simpa using h2
                    have hbz : Tendsto (fun k => (WithLp.toLp 2 (x, b k) : Z n m)) atTop (𝓝 z0) := ptlim x y (fun _ => x) b tendsto_const_nhds hby
                    have hso := seqo h hh z0 _ zs t ((1 + K) * (‖u‖ + 1)) ht hbz hzs (by
                      filter_upwards [husb] with k hk
                      have h1 := ptdiff (x + t k • us k) x (ys k) (b k)
                      rw [norm_sub_rev x, hxd] at h1
                      have h2 := hb1 k
                      have h3 := ht k
                      refine h1.trans ?_
                      calc t k * ‖us k‖ + ‖b k - ys k‖ ≤ (1 + K) * (t k * ‖us k‖) := by linarith
                        _ ≤ (1 + K) * (t k * (‖u‖ + 1)) := by gcongr
                        _ = _ := by ring)
                    have hlu : Tendsto (fun k => fderiv ℝ h z0 (WithLp.toLp 2 (us k, 0))) atTop (𝓝 (fderiv ℝ h z0 (WithLp.toLp 2 (u, 0)))) :=
                      ((fderiv ℝ h z0).continuous.tendsto _).comp (ptlim u 0 us (fun _ => 0) hus tendsto_const_nhds)
                    have hlagh : lagDerivX f g x y (WithLp.toLp 2 l) u = fderiv ℝ h z0 (WithLp.toLp 2 (u, 0)) := by
                      rw [hlagu, hDh]
                    rw [hlagh]
                    filter_upwards [hgood, hso.eventually_lt_const (show 0 < e / 2 by positivity),
                      hlu.eventually_const_lt (show fderiv ℝ h z0 (WithLp.toLp 2 (u, 0)) - e / 2 < fderiv ℝ h z0 (WithLp.toLp 2 (u, 0)) by linarith)] with k h1 h2 h3
                    have h4 := hb2 k h1
                    have h5 := hsol.2 (b k) h4.1
                    rw [inv_mul_lt_iff₀ (ht k), hhval _ h4.2, hhval _ h1.2.2] at h2
                    have h6 : fderiv ℝ h z0 ((WithLp.toLp 2 (x, b k) : Z n m) - zs k) = - (t k * fderiv ℝ h z0 (WithLp.toLp 2 (us k, 0))) := by
                      have e1 : (WithLp.toLp 2 (x, b k) : Z n m) - zs k = WithLp.toLp 2 (- (t k • us k), b k - ys k) := by
                        simp only [zs]
                        rw [ptsub]
                        congr 2
                        abel
                      have e2 : (WithLp.toLp 2 (- (t k • us k), (0 : E m)) : Z n m) = (- t k) • WithLp.toLp 2 (us k, 0) := by
                        rw [ptsmul, smul_zero, neg_smul]
                      have e3 : fderiv ℝ h z0 (WithLp.toLp 2 (0, b k - ys k)) = 0 := by rw [hDh, hstv]
                      rw [e1, splitd (fderiv ℝ h z0), e3, e2, map_smul, smul_eq_mul]; ring
                    rw [h6] at h2
                    have h7 := mul_lt_mul_of_pos_left h3 (ht k)
                    have h8 : f (zs k) = f (WithLp.toLp 2 (x + t k • us k, ys k)) := rfl
                    have h9 : f z0 ≤ f (WithLp.toLp 2 (x, b k)) := h5
                    linarith
                have COMP : ∀ {n m p : ℕ} (f : Z n m → ℝ) (g : Z n m → E p) (_ : ContDiff ℝ 1 f) (_ : ContDiff ℝ 1 g)
                    (x u : E n) (y : E m) (_ : y ∈ solMap f g x) (_ : IsRCR g x y)
                    (t : ℕ → ℝ) (us : ℕ → E n) (_ : ∀ k, 0 < t k) (_ : Tendsto t atTop (𝓝 0)) (_ : Tendsto us atTop (𝓝 u))
                    (ys : ℕ → E m) (_ : Tendsto ys atTop (𝓝 y)) (_ : ∀ k, ys k ∈ solMap f g (x + t k • us k))
                    (M : ℝ) (Q : ℕ → (Fin p → ℝ) → Prop)
                    (_ : ∀ᶠ k in atTop, ∃ ls : Fin p → ℝ, (∀ i, 0 ≤ ls i) ∧ (∀ i, ls i ≤ M) ∧
                      (∀ i, ls i * g (WithLp.toLp 2 (x + t k • us k, ys k)) i = 0) ∧
                      (gradY f (WithLp.toLp 2 (x + t k • us k, ys k)) + ∑ i, ls i • gradY (fun w => g w i) (WithLp.toLp 2 (x + t k • us k, ys k)) = 0) ∧ Q k ls),
                    ∃ (φ : ℕ → ℕ) (ls : ℕ → Fin p → ℝ) (l : Fin p → ℝ), StrictMono φ ∧ (∀ k, Q (φ k) (ls k)) ∧ Tendsto ls atTop (𝓝 l) ∧
                    (WithLp.toLp 2 l : E p) ∈ lagMult f g x y ∧ ∃ v ∈ linLL g x y u,
                      fderiv ℝ f (WithLp.toLp 2 (x, y)) (WithLp.toLp 2 (u, v)) = lagDerivX f g x y (WithLp.toLp 2 l) u ∧
                      ∀ e > 0, ∀ᶠ k in atTop, f (WithLp.toLp 2 (x, y)) + t (φ k) * (lagDerivX f g x y (WithLp.toLp 2 l) u - e) ≤ f (WithLp.toLp 2 (x + t (φ k) • us (φ k), ys (φ k))) := by
                  intro n m p f g hf hg x u y hsol hR t us ht ht0 hus ys hys hyS M Q hev
                  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
                  choose ls h1 h2 h3 h4 h5 using fun k : ℕ => hN (k + N) (Nat.le_add_left N k)
                  obtain ⟨l, _, ψ, hψ, hl⟩ := (isCompact_Icc (a := (0 : Fin p → ℝ)) (b := fun _ => M)).tendsto_subseq
                    (x := ls) (fun k => ⟨fun i => h1 k i, fun i => h2 k i⟩)
                  have hφ : StrictMono (fun k => ψ k + N) := fun a b hab => Nat.add_lt_add_right (hψ hab) N
                  refine ⟨fun k => ψ k + N, ls ∘ ψ, l, hφ, fun k => h5 (ψ k), hl, ?_⟩
                  exact LOW f g hf hg x u y hsol hR (fun k => t (ψ k + N)) (fun k => us (ψ k + N)) (fun k => ht _)
                    (ht0.comp hφ.tendsto_atTop) (hus.comp hφ.tendsto_atTop) (fun k => ys (ψ k + N)) (hys.comp hφ.tendsto_atTop)
                    (fun k => hyS _) (ls ∘ ψ) l (fun k i => h1 _ i) hl (fun k i => h3 _ i) (fun k => h4 _)
                have MY : ∀ {n m p : ℕ} (f : Z n m → ℝ) (g : Z n m → E p) (_ : ContDiff ℝ 1 f) (_ : ContDiff ℝ 1 g)
                    (x u : E n) (y : E m) (κ ε δ : ℝ), 0 < κ → 0 < ε → 0 < δ →
                    (∀ x', x' - x ∈ DirKKTBilevel.VP.dirNbhd ε δ u → ∀ y' ∈ Metric.ball y ε, ∃ y'' ∈ feasLL g x',
                      ‖y'' - y'‖ ≤ κ * ∑ i, max (g (WithLp.toLp 2 (x', y')) i) 0) →
                    ∀ (t : ℕ → ℝ) (us : ℕ → E n) (_ : ∀ k, 0 < t k) (_ : Tendsto t atTop (𝓝 0)) (_ : Tendsto us atTop (𝓝 u))
                    (ys : ℕ → E m) (_ : Tendsto ys atTop (𝓝 y)) (_ : ∀ k, ys k ∈ solMap f g (x + t k • us k)),
                    ∃ M : ℝ, ∀ᶠ k in atTop, ∃ ls : Fin p → ℝ, (∀ i, 0 ≤ ls i) ∧ (∀ i, ls i ≤ M) ∧
                      (∀ i, ls i * g (WithLp.toLp 2 (x + t k • us k, ys k)) i = 0) ∧
                      (gradY f (WithLp.toLp 2 (x + t k • us k, ys k)) + ∑ i, ls i • gradY (fun w => g w i) (WithLp.toLp 2 (x + t k • us k, ys k)) = 0) ∧ True := by
                  intro n m p f g hf hg x u y κ ε δ hκ hε hδ hRS t us ht ht0 hus ys hys hyS
                  obtain ⟨M, η, hM, hη, hT⟩ := Test f g hf hg x u y κ ε δ hκ hε hδ hRS
                  refine ⟨M, ?_⟩
                  filter_upwards [nb u t us ε δ hε hδ ht ht0 hus, hys.eventually (Metric.ball_mem_nhds y hη),
                    (xslim x u t us ht0 hus).eventually (Metric.ball_mem_nhds x hη)] with k h1 h2 h3
                  obtain ⟨l, hl1, hl2, hl3, hl4⟩ := hb (gradY f (WithLp.toLp 2 (x + t k • us k, ys k)))
                    (fun i => gradY (fun w => g w i) (WithLp.toLp 2 (x + t k • us k, ys k))) M hM.le
                    (fun i => g (WithLp.toLp 2 (x + t k • us k, ys k)) i = 0) (by
                      intro d
                      have h4 := hT _ h3 _ h2 (hyS k).1 0 d 0 (Eventually.of_forall (fun s => by simpa using h1.self_of_nhds)) (by
                        intro e he
                        filter_upwards [self_mem_nhdsWithin] with s hs y' hy'
                        rw [smul_zero, add_zero] at hy' ⊢
                        have h5 := (hyS k).2 y' hy'
                        have hs' : (0:ℝ) < s := hs
                        nlinarith)
                      simp only [gY]
                      exact h4)
                  refine ⟨l, hl1, hl2, ?_, hl4, trivial⟩
                  intro i
                  by_cases hi : g (WithLp.toLp 2 (x + t k • us k, ys k)) i = 0
                  · rw [hi, mul_zero]
                  · rw [hl3 i hi, zero_mul]
                have VF1 : ∀ {n m p : ℕ} (f : Z n m → ℝ) (g : Z n m → E p) (x : E n) (y : E m), y ∈ solMap f g x →
                    valueFn f g x = ((f (WithLp.toLp 2 (x, y)) : ℝ) : EReal) := by
                  intro n m p f g x y hy
                  refine le_antisymm (iInf₂_le y hy.1) (le_iInf₂ (fun y' hy' => ?_))
                  exact EReal.coe_le_coe_iff.mpr (hy.2 y' hy')
                have VF2 : ∀ {n m p : ℕ} (f : Z n m → ℝ) (g : Z n m → E p) (x : E n) (y : E m), y ∈ feasLL g x →
                    valueFn f g x ≤ ((f (WithLp.toLp 2 (x, y)) : ℝ) : EReal) := by
                  intro n m p f g x y hy
                  exact iInf₂_le y hy
                have MX : ∀ {n m p : ℕ} (f : Z n m → ℝ) (g : Z n m → E p) (_ : ContDiff ℝ 1 f) (_ : ContDiff ℝ 1 g)
                    (x u : E n) (y : E m) (κ ε δ : ℝ), 0 < κ → 0 < ε → 0 < δ →
                    (∀ x', x' - x ∈ DirKKTBilevel.VP.dirNbhd ε δ u → ∀ y' ∈ Metric.ball y ε, ∃ y'' ∈ feasLL g x',
                      ‖y'' - y'‖ ≤ κ * ∑ i, max (g (WithLp.toLp 2 (x', y')) i) 0) →
                    ∀ (t : ℕ → ℝ) (us : ℕ → E n) (_ : ∀ k, 0 < t k) (_ : Tendsto t atTop (𝓝 0)) (_ : Tendsto us atTop (𝓝 u))
                    (ys : ℕ → E m) (_ : Tendsto ys atTop (𝓝 y)) (_ : ∀ k, ys k ∈ solMap f g (x + t k • us k))
                    (ξs : ℕ → E n) (_ : ∀ k, IsRegularSubgrad (valueFn f g) (x + t k • us k) (ξs k)),
                    ∃ M : ℝ, ∀ᶠ k in atTop, ∃ ls : Fin p → ℝ, (∀ i, 0 ≤ ls i) ∧ (∀ i, ls i ≤ M) ∧
                      (∀ i, ls i * g (WithLp.toLp 2 (x + t k • us k, ys k)) i = 0) ∧
                      (gradY f (WithLp.toLp 2 (x + t k • us k, ys k)) + ∑ i, ls i • gradY (fun w => g w i) (WithLp.toLp 2 (x + t k • us k, ys k)) = 0) ∧
                      ξs k = gradX f (WithLp.toLp 2 (x + t k • us k, ys k)) + ∑ i, ls i • gradX (fun w => g w i) (WithLp.toLp 2 (x + t k • us k, ys k)) := by
                  intro n m p f g hf hg x u y κ ε δ hκ hε hδ hRS t us ht ht0 hus ys hys hyS ξs hξ
                  obtain ⟨M, η, hM, hη, hT⟩ := Test f g hf hg x u y κ ε δ hκ hε hδ hRS
                  refine ⟨M, ?_⟩
                  filter_upwards [nb u t us ε δ hε hδ ht ht0 hus, hys.eventually (Metric.ball_mem_nhds y hη),
                    (xslim x u t us ht0 hus).eventually (Metric.ball_mem_nhds x hη)] with k h1 h2 h3
                  set z : Z n m := WithLp.toLp 2 (x + t k • us k, ys k) with hz
                  have hgr : ∀ (h : Z n m → ℝ) (w : Z n m), inner ℝ (gradient h z) w = fderiv ℝ h z w := by
                    intro h w; rw [gradient]; exact InnerProductSpace.toDual_symm_apply
                  have hin : ∀ (a b : E n) (v : E m), inner ℝ (WithLp.toLp 2 (a, 0) : Z n m) (WithLp.toLp 2 (b, v)) = inner ℝ a b := by
                    intro a b v; rw [WithLp.prod_inner_apply]; simp
                  obtain ⟨l, hl1, hl2, hl3, hl4⟩ := hb (gradient f z - (WithLp.toLp 2 (ξs k, 0) : Z n m))
                    (fun i => gradient (fun w => g w i) z) M hM.le (fun i => g z i = 0) (by
                      intro d
                      obtain ⟨u', v', rfl⟩ : ∃ u' v', d = WithLp.toLp 2 (u', v') := ⟨(WithLp.ofLp d).1, (WithLp.ofLp d).2, rfl⟩
                      have hcont : Tendsto (fun s : ℝ => s • u') (𝓝[>] 0) (𝓝 0) := by
                        have : Continuous (fun s : ℝ => s • u') := by fun_prop
                        have h2 := this.tendsto 0
                        simp only [zero_smul] at h2
                        exact h2.mono_left nhdsWithin_le_nhds
                      have h4 := hT _ h3 _ h2 (hyS k).1 u' v' (inner ℝ (ξs k) u') (by
                        have h5 : Tendsto (fun s : ℝ => x + t k • us k + s • u' - x) (𝓝[>] 0) (𝓝 (t k • us k)) := by
                          have := hcont.const_add (t k • us k)
                          rw [add_zero] at this
                          refine this.congr (fun s => by abel)
                        exact h5.eventually h1) (by
                        intro e he
                        have h6 := (hξ k).2 (e / (‖u'‖ + 1)) (by positivity)
                        have h7 : Tendsto (fun s : ℝ => x + t k • us k + s • u') (𝓝[>] 0) (𝓝 (x + t k • us k)) := by
                          have := hcont.const_add (x + t k • us k)
                          rwa [add_zero] at this
                        filter_upwards [self_mem_nhdsWithin, h7.eventually h6] with s hs h8 y' hy'
                        have hs' : (0:ℝ) < s := hs
                        have h9 := h8.trans (VF2 f g _ y' hy')
                        rw [VF1 f g _ _ (hyS k), ← EReal.coe_add, EReal.coe_le_coe_iff, add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs'] at h9
                        have h10 : e / (‖u'‖ + 1) * (s * ‖u'‖) ≤ s * e := by
                          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
                          have : 0 ≤ ‖u'‖ := norm_nonneg _
                          have : 0 < e * s := by positivity
                          nlinarith
                        have h11 : s * (inner ℝ (ξs k) u' - e) = s * inner ℝ (ξs k) u' - s * e := by ring
                        linarith)
                      simp only [hgr, inner_sub_left, hin]
                      linarith)
                  have hl4' : ∀ w, fderiv ℝ f z w - inner ℝ (WithLp.toLp 2 (ξs k, 0) : Z n m) w + ∑ i, l i * fderiv ℝ (fun w => g w i) z w = 0 := by
                    intro w
                    have := congrArg (fun q => inner ℝ q w) hl4
                    simpa only [inner_add_left, inner_sub_left, sum_inner, real_inner_smul_left, hgr, inner_zero_left] using this
                  refine ⟨l, hl1, hl2, ?_, ?_, ?_⟩
                  · intro i
                    by_cases hi : g z i = 0
                    · rw [hi, mul_zero]
                    · rw [hl3 i hi, zero_mul]
                  · refine ext_inner_right ℝ (fun v => ?_)
                    have h5 := hl4' (WithLp.toLp 2 (0, v))
                    rw [hin, inner_zero_right, sub_zero] at h5
                    simp only [inner_add_left, sum_inner, real_inner_smul_left, gY, inner_zero_left]
                    exact h5
                  · refine ext_inner_right ℝ (fun v => ?_)
                    have h5 := hl4' (WithLp.toLp 2 (v, 0))
                    rw [hin] at h5
                    simp only [inner_add_left, sum_inner, real_inner_smul_left, gX]
                    linarith
                have lagid : ∀ {n m p : ℕ} (f : Z n m → ℝ) (g : Z n m → E p) (x u : E n) (y : E m) (v : E m) (l : E p), l ∈ lagMult f g x y →
                    fderiv ℝ f (WithLp.toLp 2 (x, y)) (WithLp.toLp 2 (u, v)) + ∑ i, l i * fderiv ℝ (fun z => g z i) (WithLp.toLp 2 (x, y)) (WithLp.toLp 2 (u, v))
                      = lagDerivX f g x y l u := by
                  intro n m p f g x u y v l hl
                  have h1 := congrArg (fun w => inner ℝ w v) hl.2.2
                  simp only [inner_add_left, sum_inner, real_inner_smul_left, gY, inner_zero_left] at h1
                  have h3 : ∑ i, l i * fderiv ℝ (fun w => g w i) (WithLp.toLp 2 (x, y)) (WithLp.toLp 2 (u, v)) = ∑ i, l i * fderiv ℝ (fun w => g w i) (WithLp.toLp 2 (x, y)) (WithLp.toLp 2 (u, 0)) + ∑ i, l i * fderiv ℝ (fun w => g w i) (WithLp.toLp 2 (x, y)) (WithLp.toLp 2 (0, v)) := by
                    rw [← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl (fun i _ => ?_)
                    rw [splitd (fderiv ℝ (fun w => g w i) (WithLp.toLp 2 (x, y))) u v, mul_add]
                  rw [splitd (fderiv ℝ f (WithLp.toLp 2 (x, y))) u v, h3, lagDerivX]
                  linarith
                have CORE : ∀ {n m p : ℕ} (f : Z n m → ℝ) (g : Z n m → E p) (_ : ContDiff ℝ 1 f) (_ : ContDiff ℝ 1 g)
                    (x u : E n) (T : Set (E m))
                    (_ : ∀ y ∈ T, y ∈ solMap f g x ∧ IsRCR g x y ∧ ∃ κ ε δ : ℝ, 0 < κ ∧ 0 < ε ∧ 0 < δ ∧
                      ∀ x', x' - x ∈ DirKKTBilevel.VP.dirNbhd ε δ u → ∀ y' ∈ Metric.ball y ε, ∃ y'' ∈ feasLL g x',
                        ‖y'' - y'‖ ≤ κ * ∑ i, max (g (WithLp.toLp 2 (x', y')) i) 0)
                    (_ : ∀ (t : ℕ → ℝ) (us : ℕ → E n), (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) → Tendsto us atTop (𝓝 u) →
                      ∃ y ∈ T, ∃ (φ : ℕ → ℕ) (ys : ℕ → E m), StrictMono φ ∧ Tendsto ys atTop (𝓝 y) ∧
                        ∀ k, ys k ∈ solMap f g (x + t (φ k) • us (φ k))),
                    ∃ dV : ℝ, HasDirDerivAtE (valueFn f g) x u dV ∧ ∀ ξ ∈ dirSubdiff (valueFn f g) x u, ∃ y ∈ T,
                      (sigmaSet f g x y u dV).Nonempty ∧ ∀ v ∈ sigmaSet f g x y u dV, ξ ∈ Wset f g x y u v := by
                  intro n m p f g hf hg x u T hT H2
                  -- a canonical sequence
                  let t0 : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
                  have ht0p : ∀ k, 0 < t0 k := fun k => by simp only [t0]; positivity
                  have ht00 : Tendsto t0 atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
                  obtain ⟨y0, hy0T, -⟩ := H2 t0 (fun _ => u) ht0p ht00 tendsto_const_nhds
                  set V0 : ℝ := f (WithLp.toLp 2 (x, y0)) with hV0
                  have hVx : valueFn f g x = ((V0 : ℝ) : EReal) := VF1 f g x y0 (hT y0 hy0T).1
                  have hfT : ∀ y ∈ T, f (WithLp.toLp 2 (x, y)) = V0 := by
                    intro y hy
                    have h1 := (hT y hy).1
                    have h2 := (hT y0 hy0T).1
                    exact le_antisymm (h1.2 y0 h2.1) (h2.2 y h1.1)
                  let rD : Set ℝ := {r | ∃ y ∈ T, ∃ v ∈ linLL g x y u, r = fderiv ℝ f (WithLp.toLp 2 (x, y)) (WithLp.toLp 2 (u, v))}
                  have hup : ∀ r ∈ rD, ∀ (t : ℕ → ℝ) (us : ℕ → E n), (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) → Tendsto us atTop (𝓝 u) →
                      ∀ e > 0, ∀ᶠ k in atTop, valueFn f g (x + t k • us k) ≤ ((V0 + t k * (r + e) : ℝ) : EReal) := by
                    rintro r ⟨y, hy, v, hv, rfl⟩ t us ht htl hus e he
                    obtain ⟨hs, _, κ, ε, δ, hκ, hε, hδ, hRS⟩ := hT y hy
                    filter_upwards [UP f g hf hg x u y κ ε δ hκ hε hδ hRS hs.1 v hv t us ht htl hus e he] with k hk
                    obtain ⟨y'', h1, h2⟩ := hk
                    refine (VF2 f g _ y'' h1).trans (EReal.coe_le_coe_iff.mpr ?_)
                    rw [hfT y hy] at h2
                    exact h2
                  have hlow : ∀ (t : ℕ → ℝ) (us : ℕ → E n), (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) → Tendsto us atTop (𝓝 u) →
                      ∃ r ∈ rD, ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k, valueFn f g (x + t (φ k) • us (φ k)) ≠ ⊤ ∧ valueFn f g (x + t (φ k) • us (φ k)) ≠ ⊥) ∧
                      ∀ e > 0, ∀ᶠ k in atTop, ((V0 + t (φ k) * (r - e) : ℝ) : EReal) ≤ valueFn f g (x + t (φ k) • us (φ k)) := by
                    intro t us ht htl hus
                    obtain ⟨y, hy, φ, ys, hφ, hys, hyS⟩ := H2 t us ht htl hus
                    obtain ⟨hs, hR, κ, ε, δ, hκ, hε, hδ, hRS⟩ := hT y hy
                    have hφt := hφ.tendsto_atTop
                    obtain ⟨M, hM⟩ := MY f g hf hg x u y κ ε δ hκ hε hδ hRS (t ∘ φ) (us ∘ φ) (fun k => ht _) (htl.comp hφt) (hus.comp hφt) ys hys hyS
                    obtain ⟨ψ, ls, l, hψ, -, -, -, v, hv, hv2, hv3⟩ := COMP f g hf hg x u y hs hR (t ∘ φ) (us ∘ φ) (fun k => ht _) (htl.comp hφt) (hus.comp hφt) ys hys hyS M (fun _ _ => True) hM
                    refine ⟨_, ⟨y, hy, v, hv, rfl⟩, φ ∘ ψ, hφ.comp hψ, ?_, ?_⟩
                    · intro k
                      have := VF1 f g _ _ (hyS (ψ k))
                      simp only [Function.comp_apply]
                      rw [this]
                      exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
                    · intro e he
                      filter_upwards [hv3 e he] with k hk
                      have := VF1 f g _ _ (hyS (ψ k))
                      simp only [Function.comp_apply] at hk ⊢
                      rw [this, EReal.coe_le_coe_iff, hv2]
                      rw [hfT y hy] at hk
                      exact hk
                  have hcmp : ∀ (t : ℕ → ℝ) (us : ℕ → E n), (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) → Tendsto us atTop (𝓝 u) →
                      ∀ r : ℝ, (∀ e > 0, ∀ᶠ k in atTop, ((V0 + t k * (r - e) : ℝ) : EReal) ≤ valueFn f g (x + t k • us k)) →
                      ∀ r' ∈ rD, r ≤ r' := by
                    intro t us ht htl hus r hr r' hr'
                    refine le_of_forall_pos_le_add (fun e he => ?_)
                    obtain ⟨k, hk1, hk2⟩ := ((hr (e / 2) (by positivity)).and (hup r' hr' t us ht htl hus (e / 2) (by positivity))).exists
                    have h1 := EReal.coe_le_coe_iff.mp (hk1.trans hk2)
                    have h2 : t k * (r - e / 2) ≤ t k * (r' + e / 2) := by linarith
                    have := le_of_mul_le_mul_left h2 (ht k)
                    linarith
                  have hcmp2 : ∀ (t : ℕ → ℝ) (us : ℕ → E n), (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) → Tendsto us atTop (𝓝 u) →
                      ∃ r ∈ rD, (∀ r' ∈ rD, r ≤ r') ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k, valueFn f g (x + t (φ k) • us (φ k)) ≠ ⊤ ∧ valueFn f g (x + t (φ k) • us (φ k)) ≠ ⊥) ∧
                      ∀ e > 0, ∀ᶠ k in atTop, ((V0 + t (φ k) * (r - e) : ℝ) : EReal) ≤ valueFn f g (x + t (φ k) • us (φ k)) := by
                    intro t us ht htl hus
                    obtain ⟨r, hr, φ, hφ, h1, h2⟩ := hlow t us ht htl hus
                    refine ⟨r, hr, ?_, φ, hφ, h1, h2⟩
                    exact hcmp (t ∘ φ) (us ∘ φ) (fun k => ht _) (htl.comp hφ.tendsto_atTop) (hus.comp hφ.tendsto_atTop) r h2
                  obtain ⟨dV, hdV, hdVmin, -⟩ := hcmp2 t0 (fun _ => u) ht0p ht00 tendsto_const_nhds
                  have hfreq : ∀ p : ℝ → Prop, (∀ (t : ℕ → ℝ), (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) → ¬ ∀ k, ¬ p (t k)) → ∀ᶠ t in 𝓝[>] (0:ℝ), p t := by
                    intro p hp
                    by_contra hcon
                    have h1 : ∃ᶠ t in 𝓝[>] (0:ℝ), ¬ p t := not_eventually.mp hcon
                    have h2 := h1.and_eventually self_mem_nhdsWithin
                    obtain ⟨ns, hns, hns2⟩ := Filter.exists_seq_forall_of_frequently h2
                    exact hp ns (fun k => (hns2 k).2) (hns.mono_right nhdsWithin_le_nhds) (fun k => (hns2 k).1)
                  have hfin : ∀ᶠ t in 𝓝[>] (0 : ℝ), valueFn f g (x + t • u) ≠ ⊤ ∧ valueFn f g (x + t • u) ≠ ⊥ := by
                    refine hfreq _ (fun t ht htl hall => ?_)
                    obtain ⟨r, _, _, φ, _, h1, _⟩ := hcmp2 t (fun _ => u) ht htl tendsto_const_nhds
                    exact hall (φ 0) (h1 0)
                  have hder : HasDirDerivAtE (valueFn f g) x u dV := by
                    refine ⟨by rw [hVx]; exact EReal.coe_ne_top _, by rw [hVx]; exact EReal.coe_ne_bot _, hfin, ?_⟩
                    have hmain : ∀ e > 0, ∀ᶠ t in 𝓝[>] (0:ℝ), (valueFn f g (x + t • u) ≤ ((V0 + t * (dV + e) : ℝ) : EReal)) ∧
                        ((V0 + t * (dV - e) : ℝ) : EReal) ≤ valueFn f g (x + t • u) := by
                      intro e he
                      rw [eventually_and]
                      constructor
                      · refine hfreq _ (fun t ht htl hall => ?_)
                        obtain ⟨k, hk⟩ := (hup dV hdV t (fun _ => u) ht htl tendsto_const_nhds e he).exists
                        exact hall k hk
                      · refine hfreq _ (fun t ht htl hall => ?_)
                        obtain ⟨r, hr, hrmin, φ, _, _, h2⟩ := hcmp2 t (fun _ => u) ht htl tendsto_const_nhds
                        obtain ⟨k, hk⟩ := (h2 e he).exists
                        have : r = dV := le_antisymm (hrmin _ hdV) (hdVmin _ hr)
                        rw [this] at hk
                        exact hall _ hk
                    unfold HasDirDerivAt
                    rw [Metric.tendsto_nhds]
                    intro e he
                    filter_upwards [hmain (e / 2) (by positivity), hfin, self_mem_nhdsWithin] with t h1 h2 ht
                    have ht' : (0:ℝ) < t := ht
                    have h3 := EReal.coe_toReal h2.1 h2.2
                    rw [← h3, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff] at h1
                    rw [hVx, EReal.toReal_coe, Real.dist_eq, smul_eq_mul, abs_lt]
                    set w := (valueFn f g (x + t • u)).toReal
                    have e1 : t⁻¹ * (w - V0) ≤ dV + e / 2 := by rw [inv_mul_le_iff₀ ht']; linarith [h1.1]
                    have e2 : dV - e / 2 ≤ t⁻¹ * (w - V0) := by rw [le_inv_mul_iff₀ ht']; linarith [h1.2]
                    constructor <;> linarith
                  refine ⟨dV, hder, ?_⟩
                  rintro ξ ⟨-, -, t, us, ξs, ht, htl, hus, hξs, -, hreg⟩
                  obtain ⟨y, hy, φ, ys, hφ, hys, hyS⟩ := H2 t us ht htl hus
                  obtain ⟨hs, hR, κ, ε, δ, hκ, hε, hδ, hRS⟩ := hT y hy
                  have hφt := hφ.tendsto_atTop
                  obtain ⟨M, hM⟩ := MX f g hf hg x u y κ ε δ hκ hε hδ hRS (t ∘ φ) (us ∘ φ) (fun k => ht _) (htl.comp hφt) (hus.comp hφt) ys hys hyS (ξs ∘ φ) (fun k => hreg _)
                  obtain ⟨ψ, ls, l, hψ, hQ, hls, hlm, v, hv, hv2, hv3⟩ := COMP f g hf hg x u y hs hR (t ∘ φ) (us ∘ φ) (fun k => ht _) (htl.comp hφt) (hus.comp hφt) ys hys hyS M _ hM
                  have hψt := hψ.tendsto_atTop
                  have hzlim : Tendsto (fun k => (WithLp.toLp 2 (x + (t ∘ φ) (ψ k) • (us ∘ φ) (ψ k), ys (ψ k)) : Z n m)) atTop (𝓝 (WithLp.toLp 2 (x, y))) :=
                    ptlim x y _ _ ((xslim x u t us htl hus).comp (hφt.comp hψt)) (hys.comp hψt)
                  have hξeq : ξ = gradX f (WithLp.toLp 2 (x, y)) + ∑ i, l i • gradX (fun z => g z i) (WithLp.toLp 2 (x, y)) := by
                    have h1 : Tendsto (fun k => (ξs ∘ φ) (ψ k)) atTop (𝓝 ξ) := hξs.comp (hφt.comp hψt)
                    have h2 : Tendsto (fun k => gradX f (WithLp.toLp 2 (x + (t ∘ φ) (ψ k) • (us ∘ φ) (ψ k), ys (ψ k)) : Z n m) + ∑ i, ls k i • gradX (fun w => g w i) (WithLp.toLp 2 (x + (t ∘ φ) (ψ k) • (us ∘ φ) (ψ k), ys (ψ k)) : Z n m)) atTop
                        (𝓝 (gradX f (WithLp.toLp 2 (x, y)) + ∑ i, l i • gradX (fun z => g z i) (WithLp.toLp 2 (x, y)))) := by
                      refine (((gYcont f hf).2.tendsto _).comp hzlim).add (tendsto_finsetSum _ (fun i _ => ?_))
                      exact ((tendsto_pi_nhds.mp hls) i).smul ((((gYcont _ (gcomp g hg i)).2).tendsto _).comp hzlim)
                    exact tendsto_nhds_unique h1 (h2.congr (fun k => (hQ k).symm))
                  have hrD : fderiv ℝ f (WithLp.toLp 2 (x, y)) (WithLp.toLp 2 (u, v)) ∈ rD := ⟨y, hy, v, hv, rfl⟩
                  have hle : fderiv ℝ f (WithLp.toLp 2 (x, y)) (WithLp.toLp 2 (u, v)) ≤ dV := by
                    refine hcmp (t ∘ φ ∘ ψ) (us ∘ φ ∘ ψ) (fun k => ht _) (htl.comp (hφt.comp hψt)) (hus.comp (hφt.comp hψt)) _ ?_ dV hdV
                    intro e he
                    filter_upwards [hv3 e he] with k hk
                    have := VF1 f g _ _ (hyS (ψ k))
                    simp only [Function.comp_apply] at hk ⊢
                    rw [this, EReal.coe_le_coe_iff, hv2]
                    rw [hfT y hy] at hk
                    exact hk
                  have heq : dV = fderiv ℝ f (WithLp.toLp 2 (x, y)) (WithLp.toLp 2 (u, v)) := le_antisymm (hdVmin _ hrD) hle
                  refine ⟨y, hy, ⟨v, hv, heq⟩, ?_⟩
                  rintro v' ⟨hv', hv'2⟩
                  refine ⟨WithLp.toLp 2 l, hlm, ?_, hξeq⟩
                  have h1 := lagid f g x u y v' _ hlm
                  rw [← hv2, ← heq, ← hv'2] at h1
                  linarith
                have RSc : ∀ {n m p : ℕ} (g : Z n m → E p) (x u : E n) (y : E m), IsRSDir g x y u →
                    ∃ κ ε δ : ℝ, 0 < κ ∧ 0 < ε ∧ 0 < δ ∧
                      ∀ x', x' - x ∈ DirKKTBilevel.VP.dirNbhd ε δ u → ∀ y' ∈ Metric.ball y ε, ∃ y'' ∈ feasLL g x',
                        ‖y'' - y'‖ ≤ κ * ∑ i, max (g (WithLp.toLp 2 (x', y')) i) 0 := by
                  rintro n m p g x u y ⟨_, κ, ε, δ, hκ, hε, hδ, h⟩
                  refine ⟨2 * κ, ε, δ, by positivity, hε, hδ, ?_⟩
                  intro x' hx' y' hy'
                  have h1 := h x' hx' y' hy'
                  set w := g (WithLp.toLp 2 (x', y')) with hw
                  have h2 : ‖DirKKTBilevel.VP.posPart w‖ ≤ ∑ i, max (w i) 0 := by
                    have e1 : DirKKTBilevel.VP.posPart w = ∑ i, (EuclideanSpace.single i (max (w i) 0) : E p) := by
                      ext j
                      simp [DirKKTBilevel.VP.posPart]
                    rw [e1]
                    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
                    rw [EuclideanSpace.norm_single, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
                  set S := ∑ i, max (w i) 0 with hS
                  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun i _ => le_max_right _ _)
                  rcases hS0.eq_or_lt with h0 | h0
                  · refine ⟨y', ?_, ?_⟩
                    · intro i
                      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => le_max_right (w i) 0)).mp h0.symm i (Finset.mem_univ i)
                      exact (le_max_left _ _).trans this.le
                    · rw [sub_self, norm_zero, ← h0, mul_zero]
                  · have h3 : Metric.infEDist y' (feasLL g x') < ENNReal.ofReal (2 * κ * S) := by
                      refine h1.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_)
                      have : κ * ‖DirKKTBilevel.VP.posPart w‖ ≤ κ * S := by gcongr
                      nlinarith [mul_pos hκ h0]
                    obtain ⟨y'', hy'', hd⟩ := Metric.infEDist_lt_iff.mp h3
                    refine ⟨y'', hy'', ?_⟩
                    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity), dist_comm, dist_eq_norm] at hd
                    exact hd.le
                have RSr : ∀ {n m p : ℕ} (f : Z n m → ℝ) (g : Z n m → E p) (_ : ContDiff ℝ 1 g) (x u : E n) (y : E m), IsDirInnerSemicont f g x y u → IsRCR g x y →
                    ∃ κ ε δ : ℝ, 0 < κ ∧ 0 < ε ∧ 0 < δ ∧
                      ∀ x', x' - x ∈ DirKKTBilevel.VP.dirNbhd ε δ u → ∀ y' ∈ Metric.ball y ε, ∃ y'' ∈ feasLL g x',
                        ‖y'' - y'‖ ≤ κ * ∑ i, max (g (WithLp.toLp 2 (x', y')) i) 0 := by
                  classical
                  rintro n m p f g hg x u y ⟨hs, hli⟩ hR
                  obtain ⟨κ, η, hκ, hη, hEB⟩ := EB g hg x y hR ∅
                  have hnear : ∃ N : ℕ, ∀ x', x' - x ∈ DirKKTBilevel.VP.dirNbhd (1 / ((N:ℝ) + 1)) (1 / ((N:ℝ) + 1)) u → ∃ yh ∈ Metric.ball y η, yh ∈ feasLL g x' := by
                    by_contra hcon
                    push Not at hcon
                    choose xs hxs hno using hcon
                    have hz0 : ∀ k, xs k - x ≠ 0 := by
                      intro k h0
                      have : xs k = x := sub_eq_zero.mp h0
                      refine hno k y (Metric.mem_ball_self hη) ?_
                      rw [this]; exact hs.1
                    have hzp : ∀ k, 0 < ‖xs k - x‖ := fun k => norm_pos_iff.mpr (hz0 k)
                    have hz : Tendsto (fun k => ‖xs k - x‖) atTop (𝓝 0) :=
                      squeeze_zero (fun k => norm_nonneg _) (fun k => (hxs k).1.le) tendsto_one_div_add_atTop_nhds_zero_nat
                    have hseq : ∃ (t : ℕ → ℝ) (us : ℕ → E n), (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧ Tendsto us atTop (𝓝 u) ∧ ∀ k, t k • us k = xs k - x := by
                      by_cases hu : u = 0
                      · refine ⟨fun k => Real.sqrt ‖xs k - x‖, fun k => (Real.sqrt ‖xs k - x‖)⁻¹ • (xs k - x), fun k => Real.sqrt_pos.mpr (hzp k), ?_, ?_, ?_⟩
                        · have := (Real.continuous_sqrt.tendsto 0).comp hz
                          rwa [Real.sqrt_zero] at this
                        · rw [hu]
                          have := (Real.continuous_sqrt.tendsto 0).comp hz
                          rw [Real.sqrt_zero] at this
                          refine squeeze_zero_norm (fun k => ?_) this
                          have hp := Real.sqrt_pos.mpr (hzp k)
                          rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hp, inv_mul_le_iff₀ hp]
                          exact (Real.mul_self_sqrt (norm_nonneg _)).ge
                        · intro k
                          rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hzp k)).ne', one_smul]
                      · have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
                        refine ⟨fun k => ‖xs k - x‖ / ‖u‖, fun k => (‖u‖ / ‖xs k - x‖) • (xs k - x), fun k => div_pos (hzp k) hu', ?_, ?_, ?_⟩
                        · simpa using hz.div_const ‖u‖
                        · rw [tendsto_iff_norm_sub_tendsto_zero]
                          have h1 : Tendsto (fun k : ℕ => 1 / ((k:ℝ) + 1) * ‖u‖) atTop (𝓝 0) := by
                            simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const ‖u‖
                          refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) h1
                          have h2 := (hxs k).2
                          have e : (‖u‖ / ‖xs k - x‖) • (xs k - x) - u = ‖xs k - x‖⁻¹ • (‖u‖ • (xs k - x) - ‖xs k - x‖ • u) := by
                            rw [smul_sub (‖xs k - x‖⁻¹), smul_smul, smul_smul, inv_mul_cancel₀ (hzp k).ne', one_smul, div_eq_inv_mul]
                          rw [e, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ (hzp k)]
                          linarith
                        · intro k
                          rw [smul_smul, div_mul_div_cancel₀ hu'.ne', div_self (hzp k).ne', one_smul]
                    obtain ⟨t, us, ht, htl, hus, htu⟩ := hseq
                    obtain ⟨ys, hys, hyS⟩ := hli t us ht htl hus
                    obtain ⟨k, hk1, hk2⟩ := (hyS.and (hys.eventually (Metric.ball_mem_nhds y hη))).exists
                    rw [htu, add_sub_cancel] at hk1
                    exact hno k (ys k) hk2 hk1.1
                  obtain ⟨N, hN⟩ := hnear
                  have hNp : (0:ℝ) < 1 / ((N:ℝ) + 1) := by positivity
                  refine ⟨κ, min η (1 / ((N:ℝ) + 1)), 1 / ((N:ℝ) + 1), hκ, by positivity, hNp, ?_⟩
                  intro x' hx' y' hy'
                  obtain ⟨yh, hyh, hyh2⟩ := hN x' ⟨hx'.1.trans_le (min_le_right _ _), hx'.2⟩
                  obtain ⟨y'', h1, _, h2⟩ := hEB x' (by rw [Metric.mem_ball, dist_eq_norm]; exact hx'.1.trans_le (min_le_left _ _)) y'
                    (Metric.ball_subset_ball (min_le_left _ _) hy') ⟨yh, hyh, hyh2, fun i hi => absurd hi (Set.notMem_empty i)⟩
                  refine ⟨y'', h1, ?_⟩
                  simpa using h2
                have hvalue : ∀ (a : E n) (b : E m), b ∈ solMap f g a →
                    valueFn f g a = (f (WithLp.toLp 2 (a, b)) : EReal) := by
                  intro a b hb
                  apply le_antisymm
                  · exact iInf₂_le b hb.1
                  · apply le_iInf₂
                    intro c hc
                    exact_mod_cast hb.2 c hc
                have hvalue_le : ∀ (a : E n) (b : E m), b ∈ feasLL g a →
                    valueFn f g a ≤ (f (WithLp.toLp 2 (a, b)) : EReal) := by
                  intro a b hb
                  exact iInf₂_le b hb
                have hposnorm : ∀ (a b : E p), (∀ i, b i ≤ 0) → ‖posPart a‖ ≤ ‖a - b‖ := by
                  intro a b hb
                  have hs : ‖posPart a‖ ^ 2 ≤ ‖a - b‖ ^ 2 := by
                    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
                    apply Finset.sum_le_sum
                    intro i hi
                    change (max (a i) 0) ^ 2 ≤ (a i - b i) ^ 2
                    by_cases ha : a i ≤ 0
                    · rw [max_eq_right ha]
                      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using sq_nonneg (a i - b i)
                    · rw [max_eq_left (le_of_not_ge ha)]
                      have hbi := hb i
                      nlinarith
                  nlinarith [norm_nonneg (posPart a), norm_nonneg (a - b)]
                have hposcont : Continuous (posPart : E p → E p) := by
                  apply (PiLp.continuous_toLp 2 _).comp
                  apply continuous_pi
                  intro i
                  exact (PiLp.continuous_apply 2 (fun _ : Fin p => ℝ) i).max continuous_const
                have hfeasclosed : ∀ a : E n, IsClosed (feasLL g a) := by
                  intro a
                  simp only [feasLL, Set.setOf_forall]
                  apply isClosed_iInter
                  intro i
                  apply isClosed_le _ continuous_const
                  exact (PiLp.continuous_apply 2 (fun _ : Fin p => ℝ) i).comp (hg.continuous.comp
                    ((WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk continuous_id)))
                have hproject : ∀ (a : E n) (b : E m) (r : ℝ), 0 ≤ r →
                    Metric.infEDist b (feasLL g a) ≤ ENNReal.ofReal r →
                    ∃ c ∈ feasLL g a, ‖b - c‖ ≤ r := by
                  intro a b r hr hd
                  have hfinite : Metric.infEDist b (feasLL g a) ≠ ⊤ :=
                    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd
                  have hne : (feasLL g a).Nonempty := by
                    by_contra hempty
                    rw [Set.not_nonempty_iff_eq_empty.mp hempty] at hfinite
                    exact hfinite (by simp)
                  obtain ⟨c, hc, hdist⟩ := (hfeasclosed a).exists_infDist_eq_dist hne b
                  refine ⟨c, hc, ?_⟩
                  rw [← dist_eq_norm, ← hdist]
                  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hd).trans_eq
                    (ENNReal.toReal_ofReal hr)
                have hdir_mono : ∀ {ε δ ε' δ' : ℝ}, ε ≤ ε' → δ ≤ δ' →
                    DirKKTBilevel.VP.dirNbhd ε δ u ⊆ DirKKTBilevel.VP.dirNbhd ε' δ' u := by
                  intro ε δ ε' δ' hε hδ z hz
                  refine ⟨hz.1.trans_le hε, hz.2.trans ?_⟩
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hδ (norm_nonneg z)) (norm_nonneg u)
                let ρ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
                have hρpos : ∀ k, 0 < ρ k := by intro k; dsimp [ρ]; positivity
                have hρlim : Tendsto ρ atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
                have hdirseq : ∀ zs : ℕ → E n,
                    (∀ k, zs k - x ∈ DirKKTBilevel.VP.dirNbhd (ρ k) (ρ k) u) →
                    Tendsto zs atTop (𝓝 x) ∧ ∀ ε δ : ℝ, 0 < ε → 0 < δ →
                      ∀ᶠ k in atTop, zs k - x ∈ DirKKTBilevel.VP.dirNbhd ε δ u := by
                  intro zs hz
                  constructor
                  · apply Metric.tendsto_nhds.mpr
                    intro ε hε
                    filter_upwards [hρlim.eventually (Iio_mem_nhds hε)] with k hk
                    simpa only [dist_eq_norm] using (hz k).1.trans hk
                  · intro ε δ hε hδ
                    filter_upwards [hρlim.eventually (Iio_mem_nhds (lt_min hε hδ))] with k hk
                    exact hdir_mono (le_of_lt (lt_min_iff.mp hk).1)
                      (le_of_lt (lt_min_iff.mp hk).2) (hz k)
                have hISCconeseq : ∀ y : E m, IsDirInnerSemicont f g x y u →
                    ∀ xs : ℕ → E n,
                      (∀ k, xs k - x ∈ DirKKTBilevel.VP.dirNbhd (ρ k) (ρ k) u) →
                      ∃ ys : ℕ → E m, Tendsto ys atTop (𝓝 y) ∧
                        ∀ᶠ k in atTop, ys k ∈ solMap f g (xs k) := by
                  intro y hISC xs hx
                  have hxlim := (hdirseq xs hx).1
                  have hnlim : Tendsto (fun k => ‖xs k - x‖) atTop (𝓝 (0 : ℝ)) := by
                    simpa using (hxlim.sub_const x).norm
                  by_cases hu : u = 0
                  · let ts : ℕ → ℝ := fun k => Real.sqrt ‖xs k - x‖ + ρ k
                    have htpos : ∀ k, 0 < ts k := by
                      intro k
                      exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (hρpos k)
                    have htlim : Tendsto ts atTop (𝓝 (0 : ℝ)) := by
                      simpa [ts] using hnlim.sqrt.add hρlim
                    let us : ℕ → E n := fun k => (ts k)⁻¹ • (xs k - x)
                    have hubound : ∀ k, ‖us k‖ ≤ Real.sqrt ‖xs k - x‖ := by
                      intro k
                      dsimp [us]
                      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (htpos k))]
                      rw [← div_eq_inv_mul]
                      apply (div_le_iff₀ (htpos k)).mpr
                      dsimp [ts]
                      nlinarith [Real.sq_sqrt (norm_nonneg (xs k - x)),
                        mul_nonneg (Real.sqrt_nonneg ‖xs k - x‖) (hρpos k).le]
                    have hulim : Tendsto us atTop (𝓝 u) := by
                      rw [hu]
                      apply squeeze_zero_norm hubound
                      simpa using hnlim.sqrt
                    have heq : ∀ k, x + ts k • us k = xs k := by
                      intro k
                      simp only [us, smul_smul, mul_inv_cancel₀ (htpos k).ne', one_smul, add_sub_cancel]
                    obtain ⟨ys, hys, hsol⟩ := hISC.2 ts us htpos htlim hulim
                    exact ⟨ys, hys, by simpa only [heq] using hsol⟩
                  · have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
                    let ts : ℕ → ℝ := fun k => if xs k = x then ρ k else ‖xs k - x‖ / ‖u‖
                    let us : ℕ → E n := fun k => if xs k = x then u else (‖u‖ / ‖xs k - x‖) • (xs k - x)
                    have htpos : ∀ k, 0 < ts k := by
                      intro k
                      dsimp [ts]
                      split_ifs with hk
                      · exact hρpos k
                      · exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hk)) hunorm
                    have htbound : ∀ k, ts k ≤ ρ k + ‖xs k - x‖ / ‖u‖ := by
                      intro k
                      dsimp [ts]
                      split_ifs
                      · exact le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hunorm.le)
                      · exact le_add_of_nonneg_left (hρpos k).le
                    have htlim : Tendsto ts atTop (𝓝 (0 : ℝ)) := by
                      apply squeeze_zero (fun k => (htpos k).le) htbound
                      simpa using hρlim.add (hnlim.div_const ‖u‖)
                    have hubound : ∀ k, ‖us k - u‖ ≤ ρ k * ‖u‖ := by
                      intro k
                      by_cases hk : xs k = x
                      · simp only [us, if_pos hk, sub_self, norm_zero]
                        exact mul_nonneg (hρpos k).le hunorm.le
                      · have hw : 0 < ‖xs k - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hk)
                        have heq : us k - u = ‖xs k - x‖⁻¹ •
                            (‖u‖ • (xs k - x) - ‖xs k - x‖ • u) := by
                          simp only [us, if_neg hk, smul_sub, smul_smul, inv_mul_cancel₀ hw.ne', one_smul]
                          rw [div_eq_mul_inv, mul_comm ‖u‖]
                        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw)]
                        calc
                          _ ≤ ‖xs k - x‖⁻¹ * (ρ k * ‖xs k - x‖ * ‖u‖) :=
                            mul_le_mul_of_nonneg_left (hx k).2 (inv_nonneg.mpr hw.le)
                          _ = ρ k * ‖u‖ := by field_simp
                    have hulim : Tendsto us atTop (𝓝 u) := by
                      apply tendsto_iff_norm_sub_tendsto_zero.mpr
                      apply squeeze_zero (fun k => norm_nonneg _) hubound
                      simpa using hρlim.mul_const ‖u‖
                    have heq : ∀ k, xs k ≠ x → x + ts k • us k = xs k := by
                      intro k hk
                      have hw : ‖xs k - x‖ ≠ 0 := (norm_pos_iff.mpr (sub_ne_zero.mpr hk)).ne'
                      simp only [ts, us, if_neg hk, smul_smul]
                      have hc : (‖xs k - x‖ / ‖u‖) * (‖u‖ / ‖xs k - x‖) = 1 := by field_simp
                      rw [hc, one_smul, add_sub_cancel]
                    obtain ⟨ys', hys', hsol⟩ := hISC.2 ts us htpos htlim hulim
                    let ys : ℕ → E m := fun k => if xs k = x then y else ys' k
                    have hybound : ∀ k, ‖ys k - y‖ ≤ ‖ys' k - y‖ := by
                      intro k
                      dsimp [ys]
                      split_ifs
                      · simpa only [sub_self, norm_zero] using norm_nonneg (ys' k - y)
                      · rfl
                    have hys : Tendsto ys atTop (𝓝 y) := by
                      apply tendsto_iff_norm_sub_tendsto_zero.mpr
                      exact squeeze_zero (fun k => norm_nonneg _) hybound
                        (tendsto_iff_norm_sub_tendsto_zero.mp hys')
                    refine ⟨ys, hys, ?_⟩
                    filter_upwards [hsol] with k hk
                    by_cases hxk : xs k = x
                    · simpa only [ys, if_pos hxk, hxk] using hISC.1
                    · simpa only [ys, if_neg hxk, heq k hxk] using hk
                have hRSfeasseq : ∀ y : E m, IsRSDir g x y u →
                    ∀ (xs : ℕ → E n) (ys : ℕ → E m), Tendsto xs atTop (𝓝 x) →
                      Tendsto ys atTop (𝓝 y) →
                      (∀ ε δ : ℝ, 0 < ε → 0 < δ →
                        ∀ᶠ k in atTop, xs k - x ∈ DirKKTBilevel.VP.dirNbhd ε δ u) →
                      ∃ κ : ℝ, 0 < κ ∧ ∃ cs : ℕ → E m, Tendsto cs atTop (𝓝 y) ∧
                        ∀ᶠ k in atTop, cs k ∈ feasLL g (xs k) ∧
                          ‖ys k - cs k‖ ≤ κ * ‖posPart (g (WithLp.toLp 2 (xs k, ys k)))‖ := by
                  intro y hstable xs ys hxs hys hdirs
                  rcases hstable with ⟨hy, κ, ε, δ, hκ, hε, hδ, hbound⟩
                  have hex : ∀ k, ∃ c : E m,
                      (xs k - x ∈ DirKKTBilevel.VP.dirNbhd ε δ u ∧ ys k ∈ Metric.ball y ε) →
                      c ∈ feasLL g (xs k) ∧
                        ‖ys k - c‖ ≤ κ * ‖posPart (g (WithLp.toLp 2 (xs k, ys k)))‖ := by
                    intro k
                    by_cases hk : xs k - x ∈ DirKKTBilevel.VP.dirNbhd ε δ u ∧ ys k ∈ Metric.ball y ε
                    · obtain ⟨c, hc, hd⟩ := hproject (xs k) (ys k)
                        (κ * ‖posPart (g (WithLp.toLp 2 (xs k, ys k)))‖)
                        (mul_nonneg hκ.le (norm_nonneg _)) (hbound (xs k) hk.1 (ys k) hk.2)
                      exact ⟨c, fun _ => ⟨hc, hd⟩⟩
                    · exact ⟨y, fun h => False.elim (hk h)⟩
                  choose cs hcs using hex
                  have hev : ∀ᶠ k in atTop, cs k ∈ feasLL g (xs k) ∧
                      ‖ys k - cs k‖ ≤ κ * ‖posPart (g (WithLp.toLp 2 (xs k, ys k)))‖ := by
                    filter_upwards [hdirs ε δ hε hδ, hys.eventually (Metric.ball_mem_nhds y hε)] with k hk hyk
                    exact hcs k ⟨hk, hyk⟩
                  have hreszero : posPart (g (WithLp.toLp 2 (x, y))) = 0 := by
                    ext i
                    exact max_eq_right (hy i)
                  have hpair : Tendsto (fun k => (WithLp.toLp 2 (xs k, ys k) : Z n m)) atTop
                      (𝓝 (WithLp.toLp 2 (x, y))) :=
                    (WithLp.prod_continuous_toLp 2 _ _).continuousAt.tendsto.comp (hxs.prodMk_nhds hys)
                  have hrlim : Tendsto (fun k => κ * ‖posPart (g (WithLp.toLp 2 (xs k, ys k)))‖)
                      atTop (𝓝 (0 : ℝ)) := by
                    simpa only [Function.comp_def, hreszero, norm_zero, mul_zero] using
                      (hposcont.continuousAt.tendsto.comp (hg.continuous.continuousAt.tendsto.comp hpair)).norm.const_mul κ
                  have herr : Tendsto (fun k => ys k - cs k) atTop (𝓝 (0 : E m)) :=
                    squeeze_zero_norm' (hev.mono fun k hk => hk.2) hrlim
                  refine ⟨κ, hκ, cs, ?_, hev⟩
                  simpa only [sub_sub_cancel, sub_zero] using hys.sub herr
                have hpairnormX : ∀ (a b : E n) (c : E m),
                    ‖(WithLp.toLp 2 (a, c) : Z n m) - WithLp.toLp 2 (b, c)‖ = ‖a - b‖ := by
                  intro a b c
                  rw [← WithLp.toLp_sub]
                  simp
                have hpairnormY : ∀ (a : E n) (b c : E m),
                    ‖(WithLp.toLp 2 (a, b) : Z n m) - WithLp.toLp 2 (a, c)‖ = ‖b - c‖ := by
                  intro a b c
                  rw [← WithLp.toLp_sub]
                  simp
                have hdiffreg : ∀ (H : E n → ℝ) (z : E n), DifferentiableAt ℝ H z →
                    (∀ᶠ w in 𝓝 z, valueFn f g w = (H w : EReal)) →
                    IsRegularSubgrad (valueFn f g) z (gradient H z) := by
                  intro H z hd heq
                  have hz : valueFn f g z = (H z : EReal) := by
                    change z ∈ {w | valueFn f g w = (H w : EReal)}
                    exact mem_of_mem_nhds heq
                  refine ⟨by simp [hz], ?_⟩
                  intro η hη
                  have herr := hd.hasFDerivAt.isLittleO.bound hη
                  filter_upwards [heq, herr] with w hw he
                  rw [hz, hw, ← EReal.coe_add]
                  apply EReal.coe_le_coe_iff.mpr
                  rw [inner_gradient_left]
                  have hn := neg_le_abs (H w - H z - fderiv ℝ H z (w - z))
                  rw [Real.norm_eq_abs] at he
                  linarith
                have hnonempty : DirLipschitzAtEReal (valueFn f g) x u →
                    (dirSubdiff (valueFn f g) x u).Nonempty := by
                  rintro ⟨L, ε, δ, hL, hε, hδ, hfinite, hbound⟩
                  let D : Set (E n) := {z | z - x ∈ DirKKTBilevel.VP.dirNbhd ε δ u}
                  let K : NNReal := ⟨L, hL.le⟩
                  have hLip : LipschitzOnWith K (fun z => (valueFn f g z).toReal) D := by
                    apply LipschitzOnWith.of_dist_le_mul
                    intro a ha b hb
                    exact hbound a b ha hb
                  obtain ⟨H, hH, hEq⟩ := hLip.extend_real
                  have hvalH : ∀ z ∈ D, valueFn f g z = (H z : EReal) := by
                    intro z hz
                    rw [← hEq hz]
                    exact (EReal.coe_toReal (hfinite z hz).2 (hfinite z hz).1).symm
                  have hxD : x ∈ D := by simp [D, DirKKTBilevel.VP.dirNbhd, hε]
                  have hcenter : ∀ t : ℝ, 0 < t → ‖t • u‖ < ε → x + t • u ∈ interior D := by
                    intro t ht hnorm
                    by_cases hu : u = 0
                    · have hball : Metric.ball x ε ⊆ D := by
                        intro z hz
                        simpa [D, DirKKTBilevel.VP.dirNbhd, hu, dist_eq_norm] using hz
                      have hmem : D ∈ 𝓝 x := Filter.mem_of_superset (Metric.ball_mem_nhds x hε) hball
                      simpa [hu] using (mem_interior_iff_mem_nhds.mpr hmem)
                    · let O : Set (E n) := {z | ‖z - x‖ < ε ∧
                        ‖‖u‖ • (z - x) - ‖z - x‖ • u‖ < δ * ‖z - x‖ * ‖u‖}
                      have hO : IsOpen O := by
                        have hca : Continuous (fun z : E n => ‖‖u‖ • (z - x) - ‖z - x‖ • u‖) := by fun_prop
                        have hcb : Continuous (fun z : E n => δ * ‖z - x‖ * ‖u‖) := by fun_prop
                        exact (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const).inter
                          (isOpen_lt hca hcb)
                      have hangle : ‖‖u‖ • ((x + t • u) - x) - ‖(x + t • u) - x‖ • u‖ = 0 := by
                        simp [norm_smul, Real.norm_eq_abs, abs_of_pos ht, smul_smul, mul_comm]
                      have hcen : x + t • u ∈ O := by
                        refine ⟨by simpa using hnorm, ?_⟩
                        rw [hangle]
                        simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
                        exact mul_pos (mul_pos hδ (mul_pos ht (norm_pos_iff.mpr hu))) (norm_pos_iff.mpr hu)
                      have hsub : O ⊆ D := fun z hz => ⟨hz.1, hz.2.le⟩
                      exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hO.mem_nhds hcen) hsub)
                  let a : ℝ := ε / (2 * (‖u‖ + 1))
                  have ha : 0 < a := by dsimp [a]; positivity
                  let ts : ℕ → ℝ := fun k => a * ρ k
                  have htpos : ∀ k, 0 < ts k := fun k => mul_pos ha (hρpos k)
                  have htlim : Tendsto ts atTop (𝓝 (0 : ℝ)) := by simpa [ts] using hρlim.const_mul a
                  have hρle : ∀ k, ρ k ≤ 1 := by
                    intro k
                    dsimp [ρ]
                    apply (div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr
                    linarith [Nat.cast_nonneg (α := ℝ) k]
                  have htnorm : ∀ k, ‖ts k • u‖ < ε := by
                    intro k
                    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (htpos k)]
                    have htle : ts k ≤ a := by dsimp [ts]; nlinarith [hρle k]
                    have hae : a * (2 * (‖u‖ + 1)) = ε := by
                      exact div_mul_cancel₀ _ (by positivity)
                    nlinarith [norm_nonneg u]
                  have hdense : Dense {z : E n | DifferentiableAt ℝ H z} :=
                    MeasureTheory.Measure.dense_of_ae (μ := MeasureTheory.volume)
                      (hH.ae_differentiableAt (μ := MeasureTheory.volume))
                  have hex : ∀ k, ∃ z : E n, z ∈ interior D ∧ DifferentiableAt ℝ H z ∧
                      dist z (x + ts k • u) < ts k * ρ k := by
                    intro k
                    obtain ⟨z, hd, hz⟩ := hdense.exists_mem_open
                      (isOpen_interior.inter Metric.isOpen_ball)
                      ⟨x + ts k • u, hcenter (ts k) (htpos k) (htnorm k),
                        Metric.mem_ball_self (mul_pos (htpos k) (hρpos k))⟩
                    exact ⟨z, hz.1, hd, hz.2⟩
                  choose zs hzs using hex
                  let us : ℕ → E n := fun k => (ts k)⁻¹ • (zs k - x)
                  have husbound : ∀ k, ‖us k - u‖ ≤ ρ k := by
                    intro k
                    have heq : us k - u = (ts k)⁻¹ • (zs k - (x + ts k • u)) := by
                      simp only [us, sub_add_eq_sub_sub, smul_sub, smul_smul, inv_mul_cancel₀ (htpos k).ne', one_smul]
                    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (htpos k))]
                    have hc := (hzs k).2.2
                    rw [dist_eq_norm] at hc
                    have hm := mul_le_mul_of_nonneg_left hc.le (inv_nonneg.mpr (htpos k).le)
                    simpa only [← mul_assoc, inv_mul_cancel₀ (htpos k).ne', one_mul] using hm
                  have huslim : Tendsto us atTop (𝓝 u) := by
                    apply tendsto_iff_norm_sub_tendsto_zero.mpr
                    exact squeeze_zero (fun k => norm_nonneg _) husbound hρlim
                  have hzsEq : ∀ k, x + ts k • us k = zs k := by
                    intro k
                    dsimp [us]
                    rw [smul_smul, mul_inv_cancel₀ (htpos k).ne', one_smul, add_sub_cancel]
                  have hzslim : Tendsto zs atTop (𝓝 x) := by
                    have ht := (tendsto_const_nhds (x := x)).add (htlim.smul huslim)
                    simpa only [zero_smul, add_zero, hzsEq] using ht
                  have hgradbound : ∀ z : E n, ‖gradient H z‖ ≤ K := by
                    intro z
                    simpa only [gradient, LinearIsometryEquiv.norm_map] using
                      (norm_fderiv_le_of_lipschitz ℝ hH (x₀ := z))
                  obtain ⟨ξ, hξ, φ, hφ, hgradlim⟩ := (isCompact_closedBall (0 : E n) (K : ℝ)).tendsto_subseq
                    (fun k => by simpa only [Metric.mem_closedBall, dist_zero_right] using hgradbound (zs k))
                  refine ⟨ξ, (hfinite x hxD).2, (hfinite x hxD).1,
                    ts ∘ φ, us ∘ φ, (fun k => gradient H (zs (φ k))),
                    (fun k => htpos (φ k)), htlim.comp hφ.tendsto_atTop,
                    huslim.comp hφ.tendsto_atTop, hgradlim, ?_, ?_⟩
                  · have hvlim : Tendsto (fun k => (H (zs (φ k)) : EReal)) atTop (𝓝 (valueFn f g x)) := by
                      rw [hvalH x hxD]
                      exact continuous_coe_real_ereal.continuousAt.tendsto.comp
                        (hH.continuous.continuousAt.tendsto.comp (hzslim.comp hφ.tendsto_atTop))
                    apply hvlim.congr'
                    filter_upwards [] with k
                    rw [Function.comp_apply, Function.comp_apply, hzsEq]
                    exact (hvalH _ (interior_subset (hzs (φ k)).1)).symm
                  · intro k
                    rw [Function.comp_apply, Function.comp_apply, hzsEq]
                    apply hdiffreg H (zs (φ k)) (hzs (φ k)).2.1
                    filter_upwards [mem_interior_iff_mem_nhds.mp (hzs (φ k)).1] with w hw
                    exact hvalH w hw
                have hcomparison : ∀ b : E m, IsRSDir g x b u →
                    ∀ (as_ bs : ℕ → E n) (ys : ℕ → E m),
                      Tendsto as_ atTop (𝓝 x) → Tendsto bs atTop (𝓝 x) → Tendsto ys atTop (𝓝 b) →
                      (∀ ε δ : ℝ, 0 < ε → 0 < δ →
                        ∀ᶠ k in atTop, as_ k - x ∈ DirKKTBilevel.VP.dirNbhd ε δ u) →
                      (∀ᶠ k in atTop, ys k ∈ solMap f g (bs k)) →
                      (∀ k, valueFn f g (as_ k) ≠ ⊥) →
                      ∃ C : ℝ, ∀ᶠ k in atTop,
                        (valueFn f g (as_ k)).toReal - (valueFn f g (bs k)).toReal ≤ C * ‖as_ k - bs k‖ := by
                  intro b hstable as_ bs ys haplim hbplim hyslim hapdir hsol hasfin
                  obtain ⟨κ, hκ, cs, hcslim, hrepair⟩ :=
                    hRSfeasseq b hstable as_ ys haplim hyslim hapdir
                  obtain ⟨Kf, U, hU, hfLip⟩ := (hf.contDiffAt (x := WithLp.toLp 2 (x, b))).exists_lipschitzOnWith
                  obtain ⟨Kg, W, hW, hgLip⟩ := (hg.contDiffAt (x := WithLp.toLp 2 (x, b))).exists_lipschitzOnWith
                  have hpairA : Tendsto (fun k => (WithLp.toLp 2 (as_ k, ys k) : Z n m)) atTop
                      (𝓝 (WithLp.toLp 2 (x, b))) :=
                    (WithLp.prod_continuous_toLp 2 _ _).continuousAt.tendsto.comp (haplim.prodMk_nhds hyslim)
                  have hpairB : Tendsto (fun k => (WithLp.toLp 2 (bs k, ys k) : Z n m)) atTop
                      (𝓝 (WithLp.toLp 2 (x, b))) :=
                    (WithLp.prod_continuous_toLp 2 _ _).continuousAt.tendsto.comp (hbplim.prodMk_nhds hyslim)
                  have hpairC : Tendsto (fun k => (WithLp.toLp 2 (as_ k, cs k) : Z n m)) atTop
                      (𝓝 (WithLp.toLp 2 (x, b))) :=
                    (WithLp.prod_continuous_toLp 2 _ _).continuousAt.tendsto.comp (haplim.prodMk_nhds hcslim)
                  have hcompare : ∀ᶠ k in atTop,
                      (valueFn f g (as_ k)).toReal - (valueFn f g (bs k)).toReal ≤
                        (Kf : ℝ) * (1 + κ * (Kg : ℝ)) * ‖as_ k - bs k‖ := by
                    filter_upwards [hrepair, hpairA.eventually hW, hpairB.eventually hW,
                      hpairB.eventually hU, hpairC.eventually hU, hsol] with k hk hAW hBW hBU hCU hsolk
                    have hgdist : ‖g (WithLp.toLp 2 (as_ k, ys k)) -
                        g (WithLp.toLp 2 (bs k, ys k))‖ ≤ (Kg : ℝ) * ‖as_ k - bs k‖ := by
                      simpa only [dist_eq_norm, hpairnormX] using hgLip.dist_le_mul _ hAW _ hBW
                    have hres : ‖posPart (g (WithLp.toLp 2 (as_ k, ys k)))‖ ≤
                        (Kg : ℝ) * ‖as_ k - bs k‖ :=
                      (hposnorm _ _ hsolk.1).trans hgdist
                    have herror : ‖cs k - ys k‖ ≤ κ * (Kg : ℝ) * ‖as_ k - bs k‖ := by
                      rw [norm_sub_rev]
                      have hmul := mul_le_mul_of_nonneg_left hres hκ.le
                      simpa only [Function.comp_apply, mul_assoc] using hk.2.trans hmul
                    have hfnorm : |f (WithLp.toLp 2 (as_ k, cs k)) -
                        f (WithLp.toLp 2 (bs k, ys k))| ≤
                        (Kf : ℝ) * (1 + κ * (Kg : ℝ)) * ‖as_ k - bs k‖ := by
                      have hfbound := hfLip.dist_le_mul _ hCU _ hBU
                      rw [Real.dist_eq, dist_eq_norm] at hfbound
                      have hnorm : ‖(WithLp.toLp 2 (as_ k, cs k) : Z n m) -
                          WithLp.toLp 2 (bs k, ys k)‖ ≤
                          ‖cs k - ys k‖ + ‖as_ k - bs k‖ := by
                        calc
                          _ ≤ ‖(WithLp.toLp 2 (as_ k, cs k) : Z n m) -
                                WithLp.toLp 2 (as_ k, ys k)‖ +
                              ‖(WithLp.toLp 2 (as_ k, ys k) : Z n m) -
                                WithLp.toLp 2 (bs k, ys k)‖ := by
                            simpa only [dist_eq_norm] using dist_triangle
                              (WithLp.toLp 2 (as_ k, cs k) : Z n m)
                              (WithLp.toLp 2 (as_ k, ys k))
                              (WithLp.toLp 2 (bs k, ys k))
                          _ = _ := by rw [hpairnormX, hpairnormY]
                      have hKf : (0 : ℝ) ≤ Kf := Kf.coe_nonneg
                      nlinarith
                    have hval : (valueFn f g (as_ k)).toReal ≤
                        f (WithLp.toLp 2 (as_ k, cs k)) := by
                      simpa only [EReal.toReal_coe, Function.comp_apply] using EReal.toReal_le_toReal
                        (hvalue_le _ _ hk.1) (hasfin k) (EReal.coe_ne_top _)
                    rw [hvalue _ _ hsolk, EReal.toReal_coe]
                    exact (sub_le_sub_right hval _).trans ((le_abs_self _).trans hfnorm)
                  exact ⟨(Kf : ℝ) * (1 + κ * (Kg : ℝ)), hcompare⟩
                have hparamdir : ∀ (ts : ℕ → ℝ) (us : ℕ → E n), (∀ k, 0 < ts k) →
                    Tendsto ts atTop (𝓝 0) → Tendsto us atTop (𝓝 u) →
                    ∀ ε δ : ℝ, 0 < ε → 0 < δ →
                      ∀ᶠ k in atTop, ts k • us k ∈ DirKKTBilevel.VP.dirNbhd ε δ u := by
                  intro ts us htpos htlim hulim ε δ hε hδ
                  have hnorm : ∀ᶠ k in atTop, ‖ts k • us k‖ < ε := by
                    have hl : Tendsto (fun k => ‖ts k • us k‖) atTop (𝓝 (0 : ℝ)) := by
                      simpa using (htlim.smul hulim).norm
                    exact hl.eventually (Iio_mem_nhds hε)
                  by_cases hu : u = 0
                  · filter_upwards [hnorm] with k hk
                    simpa [DirKKTBilevel.VP.dirNbhd, hu] using hk
                  · have hca : Continuous (fun v : E n => ‖‖u‖ • v - ‖v‖ • u‖) := by fun_prop
                    have hcb : Continuous (fun v : E n => δ * ‖v‖ * ‖u‖) := by fun_prop
                    have huangle : u ∈ {v : E n | ‖‖u‖ • v - ‖v‖ • u‖ < δ * ‖v‖ * ‖u‖} := by
                      change ‖‖u‖ • u - ‖u‖ • u‖ < δ * ‖u‖ * ‖u‖
                      simp only [sub_self, norm_zero]
                      exact mul_pos (mul_pos hδ (norm_pos_iff.mpr hu)) (norm_pos_iff.mpr hu)
                    have hangle := hulim.eventually ((isOpen_lt hca hcb).mem_nhds huangle)
                    filter_upwards [hnorm, hangle] with k hk ha
                    refine ⟨hk, ?_⟩
                    have heq : ‖‖u‖ • (ts k • us k) - ‖ts k • us k‖ • u‖ =
                        ts k * ‖‖u‖ • us k - ‖us k‖ • u‖ := by
                      have hv : ‖u‖ • (ts k • us k) - ‖ts k • us k‖ • u =
                          ts k • (‖u‖ • us k - ‖us k‖ • u) := by
                        simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (htpos k), smul_sub, smul_smul]
                        rw [mul_comm ‖u‖ (ts k)]
                      rw [hv, norm_smul, Real.norm_eq_abs, abs_of_pos (htpos k)]
                    rw [heq]
                    have hm := mul_le_mul_of_nonneg_left ha.le (htpos k).le
                    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (htpos k), mul_assoc, mul_left_comm] using hm
                have hISClip : ∀ y : E m, IsDirInnerSemicont f g x y u → IsRSDir g x y u →
                    DirLipschitzAtEReal (valueFn f g) x u := by
                  intro y hISC hstable
                  have hnear : ∃ ε₀ δ₀ : ℝ, 0 < ε₀ ∧ 0 < δ₀ ∧
                      ∀ a : E n, a - x ∈ DirKKTBilevel.VP.dirNbhd ε₀ δ₀ u → (solMap f g a).Nonempty := by
                    by_contra hn
                    push Not at hn
                    have hex : ∀ k, ∃ a : E n, a - x ∈ DirKKTBilevel.VP.dirNbhd (ρ k) (ρ k) u ∧
                        solMap f g a = ∅ := fun k => hn (ρ k) (ρ k) (hρpos k) (hρpos k)
                    choose xs hxs using hex
                    obtain ⟨ys, hys, hsol⟩ := hISCconeseq y hISC xs (fun k => (hxs k).1)
                    obtain ⟨k, hk⟩ := hsol.exists
                    simpa only [(hxs k).2, Set.mem_empty_iff_false] using hk
                  rcases hnear with ⟨ε₀, δ₀, hε₀, hδ₀, hat⟩
                  have hfin : ∀ a : E n, a - x ∈ DirKKTBilevel.VP.dirNbhd ε₀ δ₀ u →
                      valueFn f g a ≠ ⊥ ∧ valueFn f g a ≠ ⊤ := by
                    intro a ha
                    obtain ⟨b, hb⟩ := hat a ha
                    simp [hvalue a b hb]
                  let r : ℕ → ℝ := fun k => min ε₀ (min δ₀ (ρ k))
                  have hrpos : ∀ k, 0 < r k := by intro k; exact lt_min hε₀ (lt_min hδ₀ (hρpos k))
                  have hrε : ∀ k, r k ≤ ε₀ := fun k => min_le_left _ _
                  have hrδ : ∀ k, r k ≤ δ₀ := fun k => (min_le_right _ _).trans (min_le_left _ _)
                  have hrρ : ∀ k, r k ≤ ρ k := fun k => (min_le_right _ _).trans (min_le_right _ _)
                  by_contra hnot
                  have hbad : ∀ k : ℕ, ∃ a b : E n,
                      a - x ∈ DirKKTBilevel.VP.dirNbhd (r k) (r k) u ∧
                      b - x ∈ DirKKTBilevel.VP.dirNbhd (r k) (r k) u ∧
                      ((k : ℝ) + 1) * ‖a - b‖ <
                        (valueFn f g a).toReal - (valueFn f g b).toReal := by
                    intro k
                    by_contra hn
                    push Not at hn
                    apply hnot
                    refine ⟨(k : ℝ) + 1, r k, r k, by positivity, hrpos k, hrpos k, ?_, ?_⟩
                    · intro a ha
                      exact hfin a (hdir_mono (hrε k) (hrδ k) ha)
                    · intro a b ha hb
                      apply abs_le.mpr
                      constructor
                      · have hswap := hn b a hb ha
                        rw [norm_sub_rev] at hswap
                        linarith
                      · exact hn a b ha hb
                  choose as_ bs hbad using hbad
                  have haρ : ∀ k, as_ k - x ∈ DirKKTBilevel.VP.dirNbhd (ρ k) (ρ k) u :=
                    fun k => hdir_mono (hrρ k) (hrρ k) (hbad k).1
                  have hbρ : ∀ k, bs k - x ∈ DirKKTBilevel.VP.dirNbhd (ρ k) (ρ k) u :=
                    fun k => hdir_mono (hrρ k) (hrρ k) (hbad k).2.1
                  have halim := hdirseq as_ haρ
                  have hblim := hdirseq bs hbρ
                  have hasfin : ∀ k, valueFn f g (as_ k) ≠ ⊥ ∧ valueFn f g (as_ k) ≠ ⊤ :=
                    fun k => hfin (as_ k) (hdir_mono (hrε k) (hrδ k) (hbad k).1)
                  obtain ⟨ys, hyslim, hsol⟩ := hISCconeseq y hISC bs hbρ
                  obtain ⟨C, hcompare⟩ := hcomparison y hstable as_ bs ys halim.1 hblim.1 hyslim halim.2
                    hsol (fun k => (hasfin k).1)
                  have hlarge : ∀ᶠ k : ℕ in atTop, C < (k : ℝ) + 1 := by
                    have ht : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
                    filter_upwards [ht.eventually (eventually_gt_atTop C)] with k hk
                    linarith
                  obtain ⟨k, hk, hlarge⟩ := (hcompare.and hlarge).exists
                  have hbadk := (hbad k).2.2
                  have hn : 0 ≤ ‖as_ k - bs k‖ := norm_nonneg _
                  nlinarith
                constructor
                · intro Ω hcompact hRCR hRS
                  rcases hcompact with ⟨hΩ, htop, hbot, ε, δ, hε, hδ, hrestrict⟩
                  have hzero : (0 : E n) ∈ DirKKTBilevel.VP.dirNbhd ε δ u := by
                    simp [DirKKTBilevel.VP.dirNbhd, hε]
                  have hbase : (solMap f g x ∩ Ω).Nonempty := by
                    apply hrestrict x (by simpa using hzero)
                    rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add]
                    exact_mod_cast (lt_add_of_pos_right (valueFn f g x).toReal hε)
                  rcases hbase with ⟨y, hy, hyΩ⟩
                  have hv := hvalue x y hy
                  have hregular := hRCR y hy
                  have hstable := hRS y hy
                  have hupperseq : ∀ xs : ℕ → E n, Tendsto xs atTop (𝓝 x) →
                      (∀ ε δ : ℝ, 0 < ε → 0 < δ →
                        ∀ᶠ k in atTop, xs k - x ∈ DirKKTBilevel.VP.dirNbhd ε δ u) →
                      ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop,
                        valueFn f g (xs k) < valueFn f g x + (η : EReal) := by
                    intro xs hxs hdirs η hη
                    obtain ⟨κ, hκ, cs, hcs, hrepair⟩ := hRSfeasseq y hstable xs (fun _ => y) hxs tendsto_const_nhds hdirs
                    have hfeas := hrepair.mono (fun k hk => hk.1)
                    have hpair : Tendsto (fun k => (WithLp.toLp 2 (xs k, cs k) : Z n m)) atTop
                        (𝓝 (WithLp.toLp 2 (x, y))) :=
                      (WithLp.prod_continuous_toLp 2 _ _).continuousAt.tendsto.comp (hxs.prodMk_nhds hcs)
                    have hflim := hf.continuous.continuousAt.tendsto.comp hpair
                    have hless := hflim.eventually (Iio_mem_nhds (lt_add_of_pos_right (f (WithLp.toLp 2 (x, y))) hη))
                    filter_upwards [hfeas, hless] with k hk hfk
                    apply lt_of_le_of_lt (hvalue_le (xs k) (cs k) hk)
                    rw [hv, ← EReal.coe_add]
                    exact_mod_cast hfk
                  have hcompactseq : ∀ xs : ℕ → E n, Tendsto xs atTop (𝓝 x) →
                      (∀ ε δ : ℝ, 0 < ε → 0 < δ →
                        ∀ᶠ k in atTop, xs k - x ∈ DirKKTBilevel.VP.dirNbhd ε δ u) →
                      ∀ᶠ k in atTop, (solMap f g (xs k) ∩ Ω).Nonempty := by
                    intro xs hxs hdirs
                    filter_upwards [hdirs ε δ hε hδ, hupperseq xs hxs hdirs ε hε] with k hk hvk
                    exact hrestrict (xs k) hk hvk
                  have hcompnear : ∃ ε₀ δ₀ : ℝ, 0 < ε₀ ∧ 0 < δ₀ ∧
                      ∀ a : E n, a - x ∈ DirKKTBilevel.VP.dirNbhd ε₀ δ₀ u →
                        (solMap f g a ∩ Ω).Nonempty := by
                    by_contra hn
                    push_neg at hn
                    have hex : ∀ k, ∃ a : E n, a - x ∈ DirKKTBilevel.VP.dirNbhd (ρ k) (ρ k) u ∧
                        ¬(solMap f g a ∩ Ω).Nonempty := by
                      intro k
                      simpa only [Set.not_nonempty_iff_eq_empty] using hn (ρ k) (ρ k) (hρpos k) (hρpos k)
                    choose xs hxs using hex
                    have hxlim := hdirseq xs (fun k => (hxs k).1)
                    obtain ⟨k, hk⟩ := (hcompactseq xs hxlim.1 hxlim.2).exists
                    exact (hxs k).2 hk
                  have hcluster : ∀ (xs : ℕ → E n) (ys : ℕ → E m) (b : E m),
                      Tendsto xs atTop (𝓝 x) → Tendsto ys atTop (𝓝 b) →
                      (∀ ε δ : ℝ, 0 < ε → 0 < δ →
                        ∀ᶠ k in atTop, xs k - x ∈ DirKKTBilevel.VP.dirNbhd ε δ u) →
                      (∀ᶠ k in atTop, ys k ∈ solMap f g (xs k)) → b ∈ solMap f g x := by
                    intro xs ys b hxs hys hdirs hsol
                    have hpair : Tendsto (fun k => (WithLp.toLp 2 (xs k, ys k) : Z n m)) atTop
                        (𝓝 (WithLp.toLp 2 (x, b))) :=
                      (WithLp.prod_continuous_toLp 2 _ _).continuousAt.tendsto.comp (hxs.prodMk_nhds hys)
                    constructor
                    · intro i
                      have hglim := ((PiLp.continuous_apply 2 (fun _ : Fin p => ℝ) i).comp hg.continuous).continuousAt.tendsto.comp hpair
                      exact le_of_tendsto hglim (hsol.mono fun k hk => hk.1 i)
                    · intro c hc
                      have hflim := hf.continuous.continuousAt.tendsto.comp hpair
                      have hle : f (WithLp.toLp 2 (x, b)) ≤ f (WithLp.toLp 2 (x, y)) := by
                        apply le_of_forall_pos_le_add
                        intro η hη
                        apply le_of_tendsto hflim
                        filter_upwards [hsol, hupperseq xs hxs hdirs η hη] with k hsk hvk
                        rw [hvalue _ _ hsk, hv, ← EReal.coe_add] at hvk
                        exact le_of_lt (EReal.coe_lt_coe_iff.mp hvk)
                      exact hle.trans (hy.2 c hc)
                  have hsolutionSubseq : ∀ (ts : ℕ → ℝ) (us : ℕ → E n), (∀ k, 0 < ts k) →
                      Tendsto ts atTop (𝓝 0) → Tendsto us atTop (𝓝 u) →
                      ∃ b ∈ dirSol f g x u ∩ Ω, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
                        ∃ ys : ℕ → E m, Tendsto ys atTop (𝓝 b) ∧
                          ∀ k, ys k ∈ solMap f g (x + ts (ψ k) • us (ψ k)) := by
                    intro ts us htpos htlim hulim
                    have hxlim : Tendsto (fun k => x + ts k • us k) atTop (𝓝 x) := by
                      simpa using (tendsto_const_nhds (x := x)).add (htlim.smul hulim)
                    have hdirs : ∀ ε δ : ℝ, 0 < ε → 0 < δ →
                        ∀ᶠ k in atTop, (x + ts k • us k) - x ∈ DirKKTBilevel.VP.dirNbhd ε δ u := by
                      intro ε δ hε hδ
                      simpa only [add_sub_cancel_left] using hparamdir ts us htpos htlim hulim ε δ hε hδ
                    obtain ⟨N, hN⟩ := eventually_atTop.mp (hcompactseq _ hxlim hdirs)
                    have hex : ∀ k, ∃ b : E m, b ∈ solMap f g (x + ts (k + N) • us (k + N)) ∧ b ∈ Ω := by
                      intro k
                      exact hN (k + N) (by omega)
                    choose ys hys using hex
                    obtain ⟨b, hbΩ, φ, hφ, hyslim⟩ := hΩ.tendsto_subseq (fun k => (hys k).2)
                    let ψ : ℕ → ℕ := fun k => φ k + N
                    have hψ : StrictMono ψ := by intro k l hkl; exact Nat.add_lt_add_right (hφ hkl) N
                    have hsolall : ∀ k, (ys ∘ φ) k ∈ solMap f g (x + ts (ψ k) • us (ψ k)) :=
                      fun k => (hys (φ k)).1
                    have hxsψ : Tendsto (fun k => x + ts (ψ k) • us (ψ k)) atTop (𝓝 x) :=
                      hxlim.comp hψ.tendsto_atTop
                    have hdirsψ : ∀ ε δ : ℝ, 0 < ε → 0 < δ →
                        ∀ᶠ k in atTop, (x + ts (ψ k) • us (ψ k)) - x ∈ DirKKTBilevel.VP.dirNbhd ε δ u :=
                      fun ε δ hε hδ => hψ.tendsto_atTop.eventually (hdirs ε δ hε hδ)
                    have hbsol : b ∈ solMap f g x := hcluster _ _ b hxsψ hyslim hdirsψ
                      (Eventually.of_forall hsolall)
                    refine ⟨b, ⟨?_, hbΩ⟩, ψ, hψ, ys ∘ φ, hyslim, hsolall⟩
                    refine ⟨hbsol, ts ∘ ψ, us ∘ ψ, ys ∘ φ, (fun k => htpos (ψ k)),
                      htlim.comp hψ.tendsto_atTop, hulim.comp hψ.tendsto_atTop, hyslim, hsolall⟩
                  have hlip : DirLipschitzAtEReal (valueFn f g) x u := by
                    rcases hcompnear with ⟨ε₀, δ₀, hε₀, hδ₀, hat⟩
                    have hfin : ∀ a : E n, a - x ∈ DirKKTBilevel.VP.dirNbhd ε₀ δ₀ u →
                        valueFn f g a ≠ ⊥ ∧ valueFn f g a ≠ ⊤ := by
                      intro a ha
                      obtain ⟨b, hb, hbΩ⟩ := hat a ha
                      simp [hvalue a b hb]
                    let r : ℕ → ℝ := fun k => min ε₀ (min δ₀ (ρ k))
                    have hrpos : ∀ k, 0 < r k := by intro k; exact lt_min hε₀ (lt_min hδ₀ (hρpos k))
                    have hrε : ∀ k, r k ≤ ε₀ := fun k => min_le_left _ _
                    have hrδ : ∀ k, r k ≤ δ₀ := fun k => (min_le_right _ _).trans (min_le_left _ _)
                    have hrρ : ∀ k, r k ≤ ρ k := fun k => (min_le_right _ _).trans (min_le_right _ _)
                    by_contra hnot
                    have hbad : ∀ k : ℕ, ∃ a b : E n,
                        a - x ∈ DirKKTBilevel.VP.dirNbhd (r k) (r k) u ∧
                        b - x ∈ DirKKTBilevel.VP.dirNbhd (r k) (r k) u ∧
                        ((k : ℝ) + 1) * ‖a - b‖ <
                          (valueFn f g a).toReal - (valueFn f g b).toReal := by
                      intro k
                      by_contra hn
                      push Not at hn
                      apply hnot
                      refine ⟨(k : ℝ) + 1, r k, r k, by positivity, hrpos k, hrpos k, ?_, ?_⟩
                      · intro a ha
                        exact hfin a (hdir_mono (hrε k) (hrδ k) ha)
                      · intro a b ha hb
                        apply abs_le.mpr
                        constructor
                        · have hswap := hn b a hb ha
                          rw [norm_sub_rev] at hswap
                          linarith
                        · exact hn a b ha hb
                    choose as_ bs hbad using hbad
                    have haρ : ∀ k, as_ k - x ∈ DirKKTBilevel.VP.dirNbhd (ρ k) (ρ k) u :=
                      fun k => hdir_mono (hrρ k) (hrρ k) (hbad k).1
                    have hbρ : ∀ k, bs k - x ∈ DirKKTBilevel.VP.dirNbhd (ρ k) (ρ k) u :=
                      fun k => hdir_mono (hrρ k) (hrρ k) (hbad k).2.1
                    have halim := hdirseq as_ haρ
                    have hblim := hdirseq bs hbρ
                    have hasfin : ∀ k, valueFn f g (as_ k) ≠ ⊥ ∧ valueFn f g (as_ k) ≠ ⊤ :=
                      fun k => hfin (as_ k) (hdir_mono (hrε k) (hrδ k) (hbad k).1)
                    have hys : ∀ k, ∃ b : E m, b ∈ solMap f g (bs k) ∧ b ∈ Ω := by
                      intro k
                      exact hat (bs k) (hdir_mono (hrε k) (hrδ k) (hbad k).2.1)
                    choose ys hys using hys
                    obtain ⟨b, hbΩ, φ, hφ, hyslim⟩ := hΩ.tendsto_subseq (fun k => (hys k).2)
                    have haplim : Tendsto (as_ ∘ φ) atTop (𝓝 x) := halim.1.comp hφ.tendsto_atTop
                    have hbplim : Tendsto (bs ∘ φ) atTop (𝓝 x) := hblim.1.comp hφ.tendsto_atTop
                    have hapdir : ∀ ε δ : ℝ, 0 < ε → 0 < δ →
                        ∀ᶠ k in atTop, (as_ ∘ φ) k - x ∈ DirKKTBilevel.VP.dirNbhd ε δ u :=
                      fun ε δ hε hδ => hφ.tendsto_atTop.eventually (halim.2 ε δ hε hδ)
                    have hbpdir : ∀ ε δ : ℝ, 0 < ε → 0 < δ →
                        ∀ᶠ k in atTop, (bs ∘ φ) k - x ∈ DirKKTBilevel.VP.dirNbhd ε δ u :=
                      fun ε δ hε hδ => hφ.tendsto_atTop.eventually (hblim.2 ε δ hε hδ)
                    have hbsol : b ∈ solMap f g x := hcluster (bs ∘ φ) (ys ∘ φ) b hbplim hyslim hbpdir
                      (Eventually.of_forall (fun k => (hys (φ k)).1))
                    obtain ⟨C, hcompare⟩ := hcomparison b (hRS b hbsol) (as_ ∘ φ) (bs ∘ φ) (ys ∘ φ)
                      haplim hbplim hyslim hapdir (Eventually.of_forall (fun k => (hys (φ k)).1))
                      (fun k => (hasfin (φ k)).1)
                    have hφlarge : ∀ᶠ k in atTop, C < (φ k : ℝ) + 1 := by
                      have ht : Tendsto (fun k => (φ k : ℝ)) atTop atTop :=
                        tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
                      filter_upwards [ht.eventually (eventually_gt_atTop (C))] with k hk
                      linarith
                    obtain ⟨k, hk, hlarge⟩ := (hcompare.and hφlarge).exists
                    simp only [Function.comp_apply] at hk
                    have hbadk := (hbad (φ k)).2.2
                    have hn : 0 ≤ ‖as_ (φ k) - bs (φ k)‖ := norm_nonneg _
                    nlinarith
                  obtain ⟨dV, hdV, hsub⟩ := CORE f g hf hg x u (dirSol f g x u ∩ Ω)
                    (by
                      intro b hb
                      exact ⟨hb.1.1, hRCR b hb.1.1, RSc g x u b (hRS b hb.1.1)⟩)
                    (by
                      intro ts us htpos htlim hulim
                      obtain ⟨b, hb, ψ, hψ, ys, hys, hsol⟩ := hsolutionSubseq ts us htpos htlim hulim
                      exact ⟨b, hb, ψ, ys, hψ, hys, hsol⟩)
                  refine ⟨hlip, dV, hdV, hnonempty hlip, ?_⟩
                  intro ξ hξ
                  obtain ⟨b, hb, ⟨v, hv⟩, hW⟩ := hsub ξ hξ
                  exact Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hb,
                    Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨hv, hW v hv⟩⟩⟩⟩
                · intro y hISC hRCR
                  obtain ⟨κ, ε, δ, hκ, hε, hδ, hrepair⟩ := RSr f g hg x u y hISC hRCR
                  have hstable : IsRSDir g x y u := by
                    refine ⟨hISC.1.1, κ * ((p : ℝ) + 1), ε, δ, mul_pos hκ (by positivity), hε, hδ, ?_⟩
                    intro a ha b hb
                    obtain ⟨c, hc, hdist⟩ := hrepair a ha b hb
                    have hsum : ∑ i, max (g (WithLp.toLp 2 (a, b)) i) 0 ≤
                        (p : ℝ) * ‖posPart (g (WithLp.toLp 2 (a, b)))‖ := by
                      calc
                        _ ≤ ∑ _ : Fin p, ‖posPart (g (WithLp.toLp 2 (a, b)))‖ := by
                          apply Finset.sum_le_sum
                          intro i hi
                          have hpi := PiLp.norm_apply_le (posPart (g (WithLp.toLp 2 (a, b)))) i
                          rw [Real.norm_eq_abs] at hpi
                          exact (le_abs_self _).trans hpi
                        _ = _ := by simp
                    have hbound : ‖b - c‖ ≤ κ * ((p : ℝ) + 1) * ‖posPart (g (WithLp.toLp 2 (a, b)))‖ := by
                      rw [norm_sub_rev]
                      have hh := mul_le_mul_of_nonneg_left hsum hκ.le
                      nlinarith [norm_nonneg (posPart (g (WithLp.toLp 2 (a, b))))]
                    calc
                      Metric.infEDist b (feasLL g a) ≤ edist b c := Metric.infEDist_le_edist_of_mem hc
                      _ = ENNReal.ofReal ‖b - c‖ := by rw [edist_dist, dist_eq_norm]
                      _ ≤ _ := ENNReal.ofReal_le_ofReal hbound
                  have hlip := hISClip y hISC hstable
                  obtain ⟨dV, hdV, hsub⟩ := CORE f g hf hg x u {y}
                    (by
                      intro b hb
                      have heq : b = y := hb
                      subst b
                      exact ⟨hISC.1, hRCR, κ, ε, δ, hκ, hε, hδ, hrepair⟩)
                    (by
                      intro ts us htpos htlim hulim
                      obtain ⟨ys, hys, hsol⟩ := hISC.2 ts us htpos htlim hulim
                      obtain ⟨N, hN⟩ := eventually_atTop.mp hsol
                      have hφ : StrictMono (fun k : ℕ => k + N) := fun k j hkj => Nat.add_lt_add_right hkj N
                      exact ⟨y, rfl, fun k => k + N, fun k => ys (k + N), hφ,
                        hys.comp hφ.tendsto_atTop, fun k => hN _ (Nat.le_add_left N k)⟩)
                  refine ⟨hlip, dV, hdV, hnonempty hlip, ?_⟩
                  intro ξ hξ
                  obtain ⟨b, hb, ⟨v, hv⟩, hW⟩ := hsub ξ hξ
                  have heq : b = y := hb
                  subst b
                  exact Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨hv, hW v hv⟩⟩)
