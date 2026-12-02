-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.proposition_4_1_ii_drift_inclusion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:13:28.280171+00:00
-- url     : https://prove2.me/submissions/1a754ba0-6a88-4dff-a951-9f16c9a40767

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_00.hex_66.Def_RankBasedSDI_LoadBalancing_Rank
open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open BellWilliams2001.ThresholdPolicy

namespace Aux_RankBasedSDI_driftlim
open RankBasedSDI.LoadBalancing

theorem rc_union {N : ℕ} (x : Fin N → ℝ) (k : Fin N) :
    rankCount x k = ((Finset.univ.filter (fun l => x l < x k)) ∪
      (Finset.univ.filter (fun l => l ≤ k ∧ x l = x k))).card := by
  unfold rankCount
  rw [Finset.card_union_of_disjoint]
  rw [Finset.disjoint_filter]
  intro l _ h1 h2
  exact absurd h2.2 (ne_of_lt h1)

theorem rc_lt {N : ℕ} (x : Fin N → ℝ) (i j : Fin N)
    (h : x i < x j ∨ (x i = x j ∧ i < j)) : rankCount x i < rankCount x j := by
  rw [rc_union, rc_union]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨j, ?_, ?_⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, rfl⟩)
    · intro hj
      rcases Finset.mem_union.mp hj with hj | hj
      · have := (Finset.mem_filter.mp hj).2
        rcases h with h | h
        · linarith
        · linarith [h.1]
      · obtain ⟨hji, hxe⟩ := (Finset.mem_filter.mp hj).2
        rcases h with h | h
        · linarith
        · exact absurd h.2 (not_lt.mpr hji)
  · intro l hl
    rcases Finset.mem_union.mp hl with hl | hl
    · have := (Finset.mem_filter.mp hl).2
      refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      rcases h with h | h
      · linarith
      · linarith [h.1]
    · obtain ⟨hli, hxe⟩ := (Finset.mem_filter.mp hl).2
      rcases h with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hli h.2.le, by rw [hxe, h.1]⟩)

theorem rank_val {N : ℕ} (x : Fin N → ℝ) (i : Fin N) : (rank x i).val = rankCount x i - 1 := rfl

theorem rank_lt {N : ℕ} (x : Fin N → ℝ) (i j : Fin N)
    (h : x i < x j ∨ (x i = x j ∧ i < j)) : rank x i < rank x j := by
  rw [Fin.lt_iff_val_lt_val, rank_val, rank_val]
  have h1 := rc_lt x i j h
  have h2 := (rankCount_mem x i).1
  omega

theorem rank_inj {N : ℕ} (x : Fin N → ℝ) : Function.Injective (rank x) := by
  intro i j hij
  by_contra hne
  rcases lt_trichotomy (x i) (x j) with h | h | h
  · exact absurd hij (ne_of_lt (rank_lt x i j (Or.inl h)))
  · rcases lt_or_gt_of_ne hne with h' | h'
    · exact absurd hij (ne_of_lt (rank_lt x i j (Or.inr ⟨h, h'⟩)))
    · exact absurd hij.symm (ne_of_lt (rank_lt x j i (Or.inr ⟨h.symm, h'⟩)))
  · exact absurd hij.symm (ne_of_lt (rank_lt x j i (Or.inl h)))


theorem rankDrift_mem {N : ℕ} (b : Fin N → ℝ) (y z : Fin N → ℝ)
    (h : ∀ i j, z i < z j → y i < y j) :
    rankDrift b y ∈ (fun π : Equiv.Perm (Fin N) => b ∘ π) '' permSet z := by
  refine ⟨Equiv.ofBijective (rank y) (Finite.injective_iff_bijective.1 (rank_inj y)), ?_, rfl⟩
  intro i j hij
  exact rank_lt y i j (Or.inl (h i j hij))

end Aux_RankBasedSDI_driftlim

open Aux_RankBasedSDI_driftlim RankBasedSDI.LoadBalancing in
theorem solution {N : ℕ} (b : Fin N → ℝ) (xn : ℕ → ℝ → Fin N → ℝ) (x : ℝ → Fin N → ℝ)
    (Pn : ℕ → ℝ → Fin N → ℝ) (Pl : ℝ → Fin N → ℝ)
    (hx : ∀ i : Fin N, ContinuousOn (fun t => x t i) (Set.Ici 0))
    (hxn : ∀ t : ℝ, 0 ≤ t → Tendsto (fun n => supDist (xn n) x t) atTop (𝓝 0))
    (hint : ∀ n (i : Fin N) (a c : ℝ),
      IntervalIntegrable (fun u => rankDrift b (xn n u) i) volume a c)
    (hPn : ∀ n (a c : ℝ), 0 ≤ a → a ≤ c → ∀ i : Fin N,
      Pn n c i - Pn n a i = ∫ u in a..c, rankDrift b (xn n u) i)
    (hP : ∀ t : ℝ, 0 ≤ t → Tendsto (fun n => Pn n t) atTop (𝓝 (Pl t)))
    {s : ℝ} (hs : 0 ≤ s) {β : Fin N → ℝ}
    (hβ : ∀ i : Fin N, HasDerivWithinAt (fun t => Pl t i) (β i) (Set.Ioi s) s) :
    β ∈ driftSet b (x s) := by
  -- a gap `ε` below which order relations of `x s` are separated by `4ε`
  obtain ⟨ε, hgap, hε⟩ : ∃ ε : ℝ, (∀ i j, x s i < x s j → x s i + 4 * ε < x s j) ∧ 0 < ε := by
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i j, x s i < x s j → x s i + 4 * ε < x s j := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      by_cases h : x s i < x s j
      · have ht : Tendsto (fun ε : ℝ => x s i + 4 * ε) (𝓝 0) (𝓝 (x s i + 4 * 0)) :=
          (continuous_const.add (continuous_const.mul continuous_id)).tendsto 0
        rw [mul_zero, add_zero] at ht
        exact (ht.eventually (gt_mem_nhds h)).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' h
    have hev' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, x s i < x s j → x s i + 4 * ε < x s j :=
      nhdsWithin_le_nhds hev
    exact (hev'.and self_mem_nhdsWithin).exists
  -- continuity of `x` to the right of `s`
  obtain ⟨δ0, hδ0, hδ01, hcont⟩ : ∃ δ0 : ℝ, 0 < δ0 ∧ δ0 ≤ 1 ∧
      ∀ θ ∈ Set.Icc s (s + δ0), ∀ i, |x θ i - x s i| < ε := by
    have hev : ∀ᶠ θ in 𝓝[≥] s, ∀ i, |x θ i - x s i| < ε := by
      refine eventually_all.2 fun i => ?_
      have hc : ContinuousWithinAt (fun t => x t i) (Set.Ici s) s :=
        ((hx i).continuousWithinAt (Set.mem_Ici.2 hs)).mono (Set.Ici_subset_Ici.2 hs)
      have h2 := (hc.tendsto.sub_const (x s i)).abs
      simp only [sub_self, abs_zero] at h2
      exact h2.eventually (gt_mem_nhds hε)
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
    refine ⟨min ((u - s) / 2) 1, lt_min (by linarith [Set.mem_Ioi.1 hu]) one_pos,
      min_le_right _ _, fun θ hθ => hsub ⟨hθ.1, ?_⟩⟩
    have := hθ.2.trans (add_le_add_right (min_le_left _ _) s)
    linarith [Set.mem_Ioi.1 hu]
  set K := (fun π : Equiv.Perm (Fin N) => b ∘ π) '' permSet (x s) with hK
  have hKfin : K.Finite := (Set.toFinite _).image _
  have hC : IsClosed (driftSet b (x s)) := (hKfin.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hCc : Convex ℝ (driftSet b (x s)) := convex_convexHull ℝ _
  -- uniform closeness of `xn n` to `x` on `[0, s + 1]`
  have hclose : ∀ᶠ n in atTop, ∀ θ ∈ Set.Icc 0 (s + 1), ∀ i, |xn n θ i - x θ i| < ε := by
    have := (hxn (s + 1) (by linarith)).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))
    filter_upwards [this] with n hn θ hθ i
    have h1 : ENNReal.ofReal (∑ j, |xn n θ j - x θ j|) < ENNReal.ofReal ε := by
      refine lt_of_le_of_lt ?_ hn
      unfold supDist
      exact le_iSup₂_of_le (f := fun r (_ : r ∈ Set.Icc 0 (s + 1)) =>
        ENNReal.ofReal (∑ j, |xn n r j - x r j|)) θ hθ le_rfl
    rw [ENNReal.ofReal_lt_ofReal_iff hε] at h1
    exact lt_of_le_of_lt (Finset.single_le_sum (f := fun j => |xn n θ j - x θ j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)) h1
  -- difference quotients lie in the drift set
  have hquot : ∀ δ : ℝ, 0 < δ → δ ≤ δ0 → slope Pl s (s + δ) ∈ driftSet b (x s) := by
    intro δ hδ hδle
    have hn : ∀ᶠ n in atTop, δ⁻¹ • (Pn n (s + δ) - Pn n s) ∈ driftSet b (x s) := by
      filter_upwards [hclose] with n hn
      have hmemK : ∀ θ ∈ Set.Ioc s (s + δ), rankDrift b (xn n θ) ∈ driftSet b (x s) := by
        intro θ hθ
        refine subset_convexHull ℝ _ (rankDrift_mem b _ _ fun i j hij => ?_)
        have hθ1 : θ ∈ Set.Icc 0 (s + 1) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        have hθ2 : θ ∈ Set.Icc s (s + δ0) := ⟨hθ.1.le, by linarith [hθ.2]⟩
        have a1 := hn θ hθ1 i
        have a2 := hn θ hθ1 j
        have b1 := hcont θ hθ2 i
        have b2 := hcont θ hθ2 j
        have g := hgap i j hij
        rw [abs_lt] at a1 a2 b1 b2
        linarith [a1.1, a1.2, a2.1, a2.2, b1.1, b1.2, b2.1, b2.2]
      have hInt : ∀ i, IntegrableOn (fun u => rankDrift b (xn n u) i) (Set.Ioc s (s + δ)) :=
        fun i => (hint n i s (s + δ)).1
      have hInt' : IntegrableOn (fun u => rankDrift b (xn n u)) (Set.Ioc s (s + δ)) :=
        Integrable.of_eval hInt
      have hav := hCc.set_average_mem hC (μ := volume) (t := Set.Ioc s (s + δ))
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.2 (by linarith) |>.ne')
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
        ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hmemK)) hInt'
      convert hav using 1
      ext i
      rw [setAverage_eq, Real.volume_real_Ioc_of_le (by linarith), Pi.smul_apply,
        Pi.smul_apply, eval_integral hInt, Pi.sub_apply, hPn n s (s + δ) hs (by linarith) i,
        intervalIntegral.integral_of_le (by linarith)]
      congr 1
      ring
    have hlim : Tendsto (fun n => δ⁻¹ • (Pn n (s + δ) - Pn n s)) atTop
        (𝓝 (δ⁻¹ • (Pl (s + δ) - Pl s))) :=
      ((hP (s + δ) (by linarith)).sub (hP s hs)).const_smul δ⁻¹
    have := hC.mem_of_tendsto hlim hn
    rw [slope_def_module]
    convert this using 2
    ring
  have hβ' : Tendsto (slope Pl s) (𝓝[>] s) (𝓝 β) :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl s)).1 (hasDerivWithinAt_pi.2 hβ)
  refine hC.mem_of_tendsto hβ' ?_
  have hmem : Set.Ioc s (s + δ0) ∈ 𝓝[>] s := Ioc_mem_nhdsGT (by linarith)
  filter_upwards [hmem] with t ht
  have := hquot (t - s) (by linarith [ht.1]) (by linarith [ht.2])
  simpa using this
