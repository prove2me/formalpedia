-- Prove2me | Definitions.hex_92.hex_a2.Def_SparseIncidenceHom_Lanzinger_Rounding5
-- name    : SparseIncidenceHom_Lanzinger_Rounding5
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T00:17:14.107778+00:00
-- url     : https://prove2.me/theorems/92a29831-e40d-404f-9659-5eeec0773db0
-- title:
--   Lanzinger formalization: balanced rounding, degeneracy bound and Theorem 1.1
-- statement:
--   Files BalancedRounding, RoundingDegeneracy and RoundingComplete of the external formalization. It reduces balanced rounding to two-terminal rounding, proves the incidence-degeneracy branch of the rounding cost bound (factor $6\mu(J)$), the rounding proposition `BalancedRounding` (Korchemna et al. 2024, Theorem 5.6, existence part) without hypotheses, Proposition 3.5 in the form `manuscript_balanced_separator_rounding`, and `main_width_comparison : MainWidthComparison`: there is $C>0$ such that every nonempty hypergraph satisfies $\operatorname{fhw}(H)\le C\lambda(H)\operatorname{adw}(H)\log_2\operatorname{adw}(H)$ when $\operatorname{adw}(H)\ge2$ and $\operatorname{fhw}(H)\le C\lambda(H)$ otherwise, where $\lambda(H)=\min\{\mu(H),\max\{1,\log_2\alpha(H)\}\}$.
--
--   **Formalization Note** Supporting library module (definitions together with proofs).
-- source:
--   M. Lanzinger, Lean formalization accompanying *FPT iff PTIME for Homomorphism Problems on Sparse-Incidence and Bounded-Independence Patterns* (STOC 2027 submission #662), CC0 repository https://github.com/lnz/sparse-incidence-homomorphisms (commit eaaead47), file(s) Paper/{BalancedRounding, RoundingDegeneracy, RoundingComplete}.lean; ported to Mathlib 0df444a. Paper: Section 3 (pp. 9-14), Theorem 1.1; rounding follows Korchemna-Lokshtanov-Saurabh-Surianarayanan-Xue 2024, arXiv:2409.20172, Theorem 5.6.

import Definitions.hex_f9.hex_5d.Def_SparseIncidenceHom_Lanzinger_Rounding3
import Definitions.hex_63.hex_66.Def_SparseIncidenceHom_Lanzinger_Rounding4

-- ===== from Paper/BalancedRounding.lean =====
section

/-!
# Balanced rounding from two-terminal rounding

This module discharges the geometric and recursive steps of Theorem 5.6.
Theorem 4.1 remains an explicit hypothesis until its analytic rounding
estimates are formalized.
-/

noncomputable section
open scoped BigOperators
open Finset
attribute [local instance] Classical.propDecidable

namespace Paper.Hypergraph

theorem rounding_volume_factor_le {φ : ℝ} (hφ : 0 < φ ∧ φ < 1) :
    φ / (1 - (1 - φ) / 2) ≤ (1 + 3 * φ) / (2 + 2 * φ) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith [mul_nonneg (show 0 ≤ 1 - φ by linarith) (show 0 ≤ 1 + φ by linarith)]

/-- The nontrivial branch has enough cover cost for the logarithmic layer budget. -/
theorem nontrivial_rounding_cover_lower_bound (H : Hypergraph) {γ x : ℕ → ℝ} {φ : ℝ}
    (hφ : 0 < φ ∧ φ < 1) (hγ : ∀ e ∈ H.edges, 0 ≤ γ e)
    (hx : H.FractionalBalanced γ φ x)
    (hnontrivial : ¬ H.IntegralBalanced γ ((1 + 3 * φ) / (2 + 2 * φ)) ∅) :
    (1 - φ) / 4 ≤ H.coverCost x := by
  by_contra h
  have hsmall : H.coverCost x < (1 - φ) / 4 := lt_of_not_ge h
  apply hnontrivial
  refine ⟨empty_subset _, ?_⟩
  intro K hK
  simp only [sdiff_empty] at hK
  have hKV := mem_powerset.mp (mem_filter.mp hK).1
  obtain ⟨c, hcK, _⟩ := (mem_filter.mp hK).2
  have hc := hKV hcK
  have hKB : K ⊆ H.roundingBall x H.vertices c ((1 - φ) / 2) := by
    intro v hv
    apply mem_filter.mpr ⟨hKV hv, ?_⟩
    have hcv := ((H.induce H.vertices).component_mem_iff_reachable hK hcK (hKV hv)).mp hv
    have hd := H.induced_vertexDistance_le_two_coverCost (fun z hz => (hx.1 z hz).1)
      H.vertices hc hcv
    linarith
  have hb := H.roundingBall_volume_le hγ hx H.vertices hc
    (show (1 - φ) / 2 < 1 by linarith)
  change H.edgeVolume γ K ≤ _
  exact ((H.edgeVolume_mono hγ hKB).trans hb).trans
    (mul_le_mul_of_nonneg_right (rounding_volume_factor_le hφ) (sum_nonneg hγ))

theorem rounding_coefficient_identity {K φ : ℝ} (hK : 0 < K) (hφ : φ < 1) :
    (18 + 4 * Real.logb 2 (K / ((1 - φ) / 2))) / ((1 - φ) / 2) =
      (44 + 8 * (Real.log (K / (1 - φ)) / Real.log 2)) / (1 - φ) := by
  have hden : 1 - φ ≠ 0 := ne_of_gt (sub_pos.mpr hφ)
  have harg : K / ((1 - φ) / 2) = 2 * (K / (1 - φ)) := by field_simp
  rw [harg, Real.logb_mul (by norm_num) (div_ne_zero hK.ne' hden),
    Real.logb_self_eq_one (by norm_num)]
  simp only [Real.logb]
  field_simp
  ring

/-- The repaired proof of Theorem 5.6, with Theorem 4.1 as its sole
remaining mathematical input. This does not assert an unconditional theorem. -/
theorem balancedRounding_of_twoTerminalRounding (round : TwoTerminalRounding) : BalancedRounding := by
  intro H γ x φ hφ hγ hx hnontrivial
  have hγ0 : ∀ e ∈ H.edges, 0 ≤ γ e := fun e he => (hγ e he).1
  have hn : ∀ v ∈ H.vertices, 0 ≤ x v := fun v hv => (hx.1 v hv).1
  let r := (1 - φ) / 2
  let L := Real.logb 2 (H.coverCost x / r)
  let t := (18 + 4 * L) / r
  let a := t⁻¹
  let R := H.vertices.filter (fun v => x v ≠ 0)
  let C := H.twoTerminalFactor R
  let S₀ := H.roundingThreshold x a
  let Q := H.vertices \ S₀
  have hr : 0 < r ∧ r < 1 := by dsimp [r]; constructor <;> linarith
  have hK : r / 2 ≤ H.coverCost x := by
    have h := H.nontrivial_rounding_cover_lower_bound hφ hγ0 hx hnontrivial
    dsimp [r]
    linarith
  have hKpos : 0 < H.coverCost x := by linarith [hr.1]
  have hL : -1 ≤ L := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (div_pos hKpos hr.1)).2
    norm_num
    exact (le_div_iff₀ hr.1).2 (by linarith)
  have ht : 0 < t := div_pos (by linarith) hr.1
  have ha : 0 < a := inv_pos.mpr ht
  have hC : 0 ≤ C := H.twoTerminalFactor_nonneg R
  have hthreshold : a = (r / (9 + 2 * L)) / 2 := by
    dsimp [a, t]
    rw [inv_div, show 18 + 4 * L = (9 + 2 * L) * 2 by ring]
    exact (div_div r (9 + 2 * L) 2).symm
  have hcut : ∀ U ⊆ Q, U.Nonempty → Nonempty
      (H.CutoffPiece γ x U (φ / (1 - r) * ∑ e ∈ H.edges, γ e) (C * t)) := by
    intro U hU hne
    apply H.cutoff_from_rounding hγ0 hx hr hC hK (hU.trans sdiff_subset) hne
    · intro v hv
      have h := H.demand_lt_threshold_of_mem_compl x a (hU hv)
      rwa [hthreshold] at h
    · exact fun A B z hA hB hz hsupp => twoTerminalRounding_induced round H U x A B z hA hB hz hsupp
  obtain ⟨S, hSQ, hSR, hbal, hcost⟩ := H.cutoff_recursion hγ0 hn (mul_nonneg hC ht.le)
    Q sdiff_subset hcut
  refine ⟨S₀ ∪ S, union_subset (H.roundingThreshold_subset_support x ha) hSR, ?_, ?_⟩
  · refine ⟨union_subset (filter_subset _ _) (hSQ.trans sdiff_subset), ?_⟩
    intro K hKcomp
    have hset : H.vertices \ (S₀ ∪ S) = Q \ S := by
      ext v
      simp [Q]
      tauto
    rw [hset] at hKcomp
    change H.edgeVolume γ K ≤ _
    exact (hbal K hKcomp).trans
      (mul_le_mul_of_nonneg_right (rounding_volume_factor_le hφ) (sum_nonneg hγ0))
  · have hcost' : H.setCoverCost S ≤ C * t * H.coverCost x :=
      hcost.trans (mul_le_mul_of_nonneg_left (H.restrictDemand_cost_le hn Q) (mul_nonneg hC ht.le))
    have hcost₀ : H.setCoverCost S₀ ≤ t * H.coverCost x := by
      simpa [a] using H.roundingThreshold_cost_le hn ha
    have hfinal : H.setCoverCost (S₀ ∪ S) ≤ (C + 1) * t * H.coverCost x := by
      calc
        _ ≤ H.setCoverCost S₀ + H.setCoverCost S := H.setCoverCost_union_le _ _
        _ ≤ t * H.coverCost x + C * t * H.coverCost x := add_le_add hcost₀ hcost'
        _ = _ := by ring
    have ht_eq := rounding_coefficient_identity hKpos hφ.2
    change t = _ at ht_eq
    simpa only [ht_eq, C, R, twoTerminalFactor] using hfinal

end Paper.Hypergraph
end

-- ===== from Paper/RoundingDegeneracy.lean =====
section

noncomputable section
open scoped BigOperators
open Finset MeasureTheory
attribute [local instance] Classical.propDecidable

namespace Paper.Hypergraph

/-- An elimination order of the incidence graph with at most μ later neighbors. -/
theorem incidence_elimination_order (H : Hypergraph) :
    ∃ rank : ℕ ⊕ ℕ → ℕ, Set.InjOn rank (↑H.incidenceVertices : Set (ℕ ⊕ ℕ)) ∧
      ∀ v ∈ H.incidenceVertices,
        (H.incidenceVertices.filter (fun w => H.incidence.Adj v w ∧ rank v < rank w)).card ≤ H.degeneracy := by
  have hdeg : ∀ S ⊆ H.incidenceVertices, S.Nonempty →
      ∃ v ∈ S, (S.filter (H.incidence.Adj v)).card ≤ H.degeneracy := by
    refine csInf_mem (s := {d : ℕ | ∀ S ⊆ H.incidenceVertices, S.Nonempty →
      ∃ v ∈ S, (S.filter (H.incidence.Adj v)).card ≤ d}) ?_
    refine ⟨H.incidenceVertices.card, ?_⟩
    intro S hS hne
    obtain ⟨v, hv⟩ := hne
    exact ⟨v, hv, (card_filter_le _ _).trans (card_le_card hS)⟩
  suffices h : ∀ S ⊆ H.incidenceVertices, ∃ rank : ℕ ⊕ ℕ → ℕ,
      Set.InjOn rank (↑S : Set (ℕ ⊕ ℕ)) ∧ ∀ v ∈ S,
        (S.filter (fun w => H.incidence.Adj v w ∧ rank v < rank w)).card ≤ H.degeneracy from
    h H.incidenceVertices (Subset.refl _)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hS
    by_cases hne : S.Nonempty
    swap
    · have h0 := Finset.not_nonempty_iff_eq_empty.mp hne
      subst S
      exact ⟨fun _ => 0, by simp, by simp⟩
    obtain ⟨v, hv, hlow⟩ := hdeg S hS hne
    obtain ⟨old, hinj, hlater⟩ := ih (S.erase v) (erase_ssubset hv)
      ((erase_subset _ _).trans hS)
    let rank : ℕ ⊕ ℕ → ℕ := fun w => if w = v then 0 else old w + 1
    refine ⟨rank, ?_, ?_⟩
    · intro a ha b hb heq
      by_cases hav : a = v
      · by_cases hbv : b = v
        · exact hav.trans hbv.symm
        · simp [rank, hav, hbv] at heq
      · by_cases hbv : b = v
        · simp [rank, hav, hbv] at heq
        · apply hinj (mem_erase.mpr ⟨hav, ha⟩) (mem_erase.mpr ⟨hbv, hb⟩)
          simpa [rank, hav, hbv] using heq
    · intro a ha
      by_cases hav : a = v
      · subst a
        apply le_trans (card_le_card ?_) hlow
        intro w hw
        exact mem_filter.mpr ⟨(mem_filter.mp hw).1, (mem_filter.mp hw).2.1⟩
      · apply le_trans _ (hlater a (mem_erase.mpr ⟨hav, ha⟩))
        apply card_le_card
        intro b hb
        obtain ⟨hbS, hab, hrank⟩ := mem_filter.mp hb
        have hbv : b ≠ v := by intro h; simp [rank, h, hav] at hrank
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨hbv, hbS⟩, hab, by simpa [rank, hav, hbv] using hrank⟩

theorem incidence_order_left_card (H : Hypergraph) {rank : ℕ ⊕ ℕ → ℕ}
    (hlater : ∀ v ∈ H.incidenceVertices,
      (H.incidenceVertices.filter (fun w => H.incidence.Adj v w ∧ rank v < rank w)).card ≤ H.degeneracy)
    {e : ℕ} (he : e ∈ H.edges) :
    ((H.edge e).filter (fun v => rank (.inr e) < rank (.inl v))).card ≤ H.degeneracy := by
  have heI : Sum.inr e ∈ H.incidenceVertices := by simp [incidenceVertices, he]
  apply le_trans _ (hlater (.inr e) heI)
  rw [← card_map Function.Embedding.inl]
  apply card_le_card
  intro w hw
  obtain ⟨v, hv, rfl⟩ := mem_map.mp hw
  obtain ⟨hve, hrank⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨by simp [incidenceVertices, H.edge_subset e he hve], ⟨he, hve⟩, hrank⟩

theorem incidence_order_right_card (H : Hypergraph) {rank : ℕ ⊕ ℕ → ℕ}
    (hlater : ∀ v ∈ H.incidenceVertices,
      (H.incidenceVertices.filter (fun w => H.incidence.Adj v w ∧ rank v < rank w)).card ≤ H.degeneracy)
    {v : ℕ} (hv : v ∈ H.vertices) :
    (H.edges.filter (fun e => v ∈ H.edge e ∧ rank (.inl v) < rank (.inr e))).card ≤ H.degeneracy := by
  have hvI : Sum.inl v ∈ H.incidenceVertices := by simp [incidenceVertices, hv]
  apply le_trans _ (hlater (.inl v) hvI)
  rw [← card_map Function.Embedding.inr]
  apply card_le_card
  intro w hw
  obtain ⟨e, he, rfl⟩ := mem_map.mp hw
  obtain ⟨he, hve, hrank⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨by simp [incidenceVertices, he], ⟨he, hve⟩, hrank⟩

theorem vertexMultiplier_integrable (x d : ℕ → ℝ) (v : ℕ) :
    Integrable (vertexMultiplier x d v) levelMeasure :=
  (integrable_const _).indicator measurableSet_Icc

theorem vertexMultiplier_integral_le_one {x d : ℕ → ℝ} {v : ℕ} (hx : 0 ≤ x v) :
    ∫ r, vertexMultiplier x d v r ∂levelMeasure ≤ 1 := by
  by_cases h0 : x v = 0
  · simp [vertexMultiplier, h0]
  have hp : 0 < x v := lt_of_le_of_ne hx (Ne.symm h0)
  rw [vertexMultiplier, integral_indicator_const _ measurableSet_Icc]
  change levelMeasure.real (Set.Icc (d v - x v) (d v)) * (1 / x v) ≤ 1
  have h := levelMeasure_Icc_le (d v - x v) (d v)
  have heq : max (d v - (d v - x v)) 0 = x v := by rw [sub_sub_cancel, max_eq_left hx]
  rw [heq] at h
  calc
    _ ≤ x v * (1 / x v) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = 1 := by field_simp

def degeneracyLevelCover (H : Hypergraph) (rank : ℕ ⊕ ℕ → ℕ) (x d y q : ℕ → ℝ)
    (e : ℕ) (r : ℝ) : ℝ :=
  (∑ v ∈ (H.edge e).filter (fun v => rank (.inr e) < rank (.inl v)),
    2 * y e * vertexMultiplier x d v r) +
  (Set.Icc (q e - 2 * H.degeneracy * y e) (q e + 2 * H.degeneracy * y e)).indicator (fun _ => 1) r

theorem degeneracyLevelCover_nonneg (H : Hypergraph) (rank : ℕ ⊕ ℕ → ℕ) {x d y q : ℕ → ℝ}
    (hx : ∀ v ∈ H.vertices, 0 ≤ x v) (hy : ∀ e ∈ H.edges, 0 ≤ y e)
    {e : ℕ} (he : e ∈ H.edges) (r : ℝ) : 0 ≤ H.degeneracyLevelCover rank x d y q e r := by
  have hye := hy e he
  apply add_nonneg
  · apply sum_nonneg
    intro v hv
    exact mul_nonneg (by positivity) (vertexMultiplier_nonneg (hx v (H.edge_subset e he (mem_filter.mp hv).1)) r)
  · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem degeneracyLevelCover_integrable (H : Hypergraph) (rank : ℕ ⊕ ℕ → ℕ) (x d y q : ℕ → ℝ)
    (e : ℕ) : Integrable (H.degeneracyLevelCover rank x d y q e) levelMeasure := by
  apply Integrable.add
  · exact integrable_finsetSum _ (fun v _ => (vertexMultiplier_integrable x d v).const_mul _)
  · exact (integrable_const _).indicator measurableSet_Icc

theorem degeneracyLevelCover_integral_le (H : Hypergraph) {rank : ℕ ⊕ ℕ → ℕ} {x d y q : ℕ → ℝ}
    (hx : ∀ v ∈ H.vertices, 0 ≤ x v) (hy : ∀ e ∈ H.edges, 0 ≤ y e)
    (hlater : ∀ v ∈ H.incidenceVertices,
      (H.incidenceVertices.filter (fun w => H.incidence.Adj v w ∧ rank v < rank w)).card ≤ H.degeneracy)
    {e : ℕ} (he : e ∈ H.edges) :
    ∫ r, H.degeneracyLevelCover rank x d y q e r ∂levelMeasure ≤ 6 * H.degeneracy * y e := by
  have hye := hy e he
  let L := (H.edge e).filter (fun v => rank (.inr e) < rank (.inl v))
  have hleft : (∫ r, ∑ v ∈ L, 2 * y e * vertexMultiplier x d v r ∂levelMeasure) ≤ 2 * H.degeneracy * y e := by
    rw [integral_finsetSum _ (fun v _ => (vertexMultiplier_integrable x d v).const_mul _)]
    have hcard : (L.card : ℝ) ≤ H.degeneracy := by exact_mod_cast H.incidence_order_left_card hlater he
    calc
      _ ≤ ∑ _v ∈ L, 2 * y e := sum_le_sum (fun v hv => by
        rw [integral_const_mul]
        exact (mul_le_mul_of_nonneg_left (vertexMultiplier_integral_le_one
          (hx v (H.edge_subset e he (mem_filter.mp hv).1))) (by positivity)).trans_eq (mul_one _))
      _ = (L.card : ℝ) * (2 * y e) := by simp
      _ ≤ _ := by nlinarith
  have hright : (∫ r, (Set.Icc (q e - 2 * H.degeneracy * y e) (q e + 2 * H.degeneracy * y e)).indicator
      (fun _ => (1 : ℝ)) r ∂levelMeasure) ≤ 4 * H.degeneracy * y e := by
    rw [integral_indicator_const _ measurableSet_Icc]
    simp only [smul_eq_mul, mul_one]
    apply (levelMeasure_Icc_le _ _).trans
    have hnonneg : (0 : ℝ) ≤ H.degeneracy * y e := mul_nonneg (Nat.cast_nonneg _) hye
    rw [max_eq_left (by nlinarith)]
    nlinarith
  simp only [degeneracyLevelCover]
  rw [integral_add
    (integrable_finsetSum _ (fun v _ => (vertexMultiplier_integrable x d v).const_mul _))
    ((integrable_const _).indicator measurableSet_Icc)]
  change (∫ r, ∑ v ∈ L, 2 * y e * vertexMultiplier x d v r ∂levelMeasure) + _ ≤ _
  linarith

theorem degeneracyLevelCover_covers (H : Hypergraph) {rank : ℕ ⊕ ℕ → ℕ} {x d y q : ℕ → ℝ}
    (hx : ∀ v ∈ H.vertices, 0 ≤ x v) (hy : H.Cover x y)
    (hinj : Set.InjOn rank (↑H.incidenceVertices : Set (ℕ ⊕ ℕ)))
    (hlater : ∀ v ∈ H.incidenceVertices,
      (H.incidenceVertices.filter (fun w => H.incidence.Adj v w ∧ rank v < rank w)).card ≤ H.degeneracy)
    (hq : ∀ e ∈ H.edges, ∀ v ∈ H.edge e, d v - x v ≤ q e ∧ q e ≤ d v) (r : ℝ) :
    H.Cover (indicator (H.levelSeparator x d r)) (fun e => H.degeneracyLevelCover rank x d y q e r) := by
  let m := fun e => H.degeneracyLevelCover rank x d y q e r
  have hm : ∀ e ∈ H.edges, 0 ≤ m e := fun e he => H.degeneracyLevelCover_nonneg rank hx hy.1 he r
  refine ⟨hm, ?_⟩
  intro v hv
  let I := H.edges.filter (fun e => v ∈ H.edge e)
  by_cases hvS : v ∈ H.levelSeparator x d r
  swap
  · simp only [indicator, if_neg hvS]
    exact sum_nonneg (fun e he => hm e (mem_filter.mp he).1)
  have hvsel := (mem_filter.mp hvS).2
  have hxv : 0 < x v := lt_of_le_of_ne (hx v hv) hvsel.1.symm
  have hvm : vertexMultiplier x d v r = 1 / x v :=
    Set.indicator_of_mem (show r ∈ Set.Icc (d v - x v) (d v) from hvsel.2) _
  let L := I.filter (fun e => rank (.inr e) < rank (.inl v))
  let U := I.filter (fun e => ¬rank (.inr e) < rank (.inl v))
  have hLI : L ⊆ I := filter_subset _ _
  have hUI : U ⊆ I := filter_subset _ _
  have hI : I ⊆ H.edges := filter_subset _ _
  have hsum : (∑ e ∈ L, y e) + (∑ e ∈ U, y e) = ∑ e ∈ I, y e := sum_filter_add_sum_filter_not _ _ _
  simp only [indicator, if_pos hvS]
  change 1 ≤ ∑ e ∈ I, m e
  by_cases hleft : x v / 2 ≤ ∑ e ∈ L, y e
  · have hscale : 1 ≤ (2 / x v) * ∑ e ∈ L, y e := by
      have hh := mul_le_mul_of_nonneg_left hleft (by positivity : 0 ≤ 2 / x v)
      have heq : (2 / x v) * (x v / 2) = 1 := by field_simp
      rwa [heq] at hh
    calc
      1 ≤ (2 / x v) * ∑ e ∈ L, y e := hscale
      _ = ∑ e ∈ L, (2 / x v) * y e := mul_sum _ _ _
      _ ≤ ∑ e ∈ L, m e := by
        apply sum_le_sum
        intro e he
        have heE := hI (hLI he)
        have hye := hy.1 e heE
        have hve := (mem_filter.mp (hLI he)).2
        have hrank := (mem_filter.mp he).2
        have hs : 2 * y e * vertexMultiplier x d v r ≤
            ∑ w ∈ (H.edge e).filter (fun w => rank (.inr e) < rank (.inl w)), 2 * y e * vertexMultiplier x d w r := by
          apply single_le_sum (f := fun w => 2 * y e * vertexMultiplier x d w r) (a := v)
          · intro w hw
            exact mul_nonneg (by positivity)
              (vertexMultiplier_nonneg (hx w (H.edge_subset e heE (mem_filter.mp hw).1)) r)
          · exact mem_filter.mpr ⟨hve, hrank⟩
        have hright : 0 ≤ (Set.Icc (q e - 2 * H.degeneracy * y e) (q e + 2 * H.degeneracy * y e)).indicator
            (fun _ => (1 : ℝ)) r := Set.indicator_nonneg (fun _ _ => zero_le_one) _
        change _ ≤ _ + _
        rw [hvm] at hs
        have heq : (2 / x v) * y e = 2 * y e * (1 / x v) := by ring
        rw [heq]
        linarith
      _ ≤ ∑ e ∈ I, m e := sum_le_sum_of_subset_of_nonneg hLI (fun e he _ => hm e (hI he))
  · have hright : x v / 2 < ∑ e ∈ U, y e := by
      have h := hy.2 v hv
      change x v ≤ ∑ e ∈ I, y e at h
      linarith
    have hU : U.Nonempty := by
      by_contra h
      have h0 := Finset.not_nonempty_iff_eq_empty.mp h
      rw [h0, sum_empty] at hright
      linarith
    obtain ⟨e, heU, hemax⟩ := U.exists_max_image y hU
    have heE := hI (hUI heU)
    have hye := hy.1 e heE
    have hUsub : U ⊆ H.edges.filter (fun f => v ∈ H.edge f ∧ rank (.inl v) < rank (.inr f)) := by
      intro f hf
      obtain ⟨hfI, hnot⟩ := mem_filter.mp hf
      obtain ⟨hfE, hvf⟩ := mem_filter.mp hfI
      have hvI : Sum.inl v ∈ H.incidenceVertices := by simp [incidenceVertices, hv]
      have hfI' : Sum.inr f ∈ H.incidenceVertices := by simp [incidenceVertices, hfE]
      have hne : rank (.inl v) ≠ rank (.inr f) := by
        intro h
        have hh := hinj hvI hfI' h
        cases hh
      exact mem_filter.mpr ⟨hfE, hvf, by omega⟩
    have hcard : (U.card : ℝ) ≤ H.degeneracy := by
      exact_mod_cast (card_le_card hUsub).trans (H.incidence_order_right_card hlater hv)
    have hys : (∑ f ∈ U, y f) ≤ (U.card : ℝ) * y e := by
      calc
        _ ≤ ∑ _f ∈ U, y e := sum_le_sum hemax
        _ = _ := by simp
    have hsmall : x v ≤ 2 * H.degeneracy * y e := by
      have hh := mul_le_mul_of_nonneg_right hcard hye
      nlinarith
    have hve := (mem_filter.mp (hUI heU)).2
    have hqv := hq e heE v hve
    have hrwin : r ∈ Set.Icc (q e - 2 * H.degeneracy * y e) (q e + 2 * H.degeneracy * y e) :=
      ⟨by linarith [hvsel.2.1, hvsel.2.2], by linarith [hvsel.2.1, hvsel.2.2]⟩
    have hme : 1 ≤ m e := by
      dsimp [m, degeneracyLevelCover]
      rw [Set.indicator_of_mem hrwin]
      have hn : 0 ≤ ∑ w ∈ (H.edge e).filter (fun w => rank (.inr e) < rank (.inl w)),
          2 * y e * vertexMultiplier x d w r := sum_nonneg (fun w hw =>
        mul_nonneg (by positivity) (vertexMultiplier_nonneg (hx w (H.edge_subset e heE (mem_filter.mp hw).1)) r))
      linarith
    exact hme.trans (single_le_sum (fun f hf => hm f (hI hf)) (hUI heU))

/-- The degeneracy branch of Theorem 4.1. -/
theorem twoTerminal_degeneracy_rounding (H : Hypergraph) {A B : Finset ℕ} {x : ℕ → ℝ}
    (hA : A ⊆ H.vertices) (hB : B ⊆ H.vertices) (hx : H.FractionalSeparator A B x) :
    ∃ S ⊆ H.vertices.filter (fun v => x v ≠ 0), H.IntegralSeparator A B S ∧
      H.setCoverCost S ≤ (6 * H.degeneracy : ℝ) * H.coverCost x := by
  obtain ⟨d, hd, ha, hb, hstep⟩ := H.twoTerminal_distance_labels hA hx
  obtain ⟨y, hy, _, hcost⟩ := H.coverCost_attained hx.1
  obtain ⟨rank, hinj, hlater⟩ := H.incidence_elimination_order
  have hn : ∀ v ∈ H.vertices, 0 ≤ x v := fun v hv => (hx.1 v hv).1
  let q := fun e => if he : e ∈ H.edges then (H.edge_intervals_common_point hstep hn he).choose else 0
  have hq : ∀ e ∈ H.edges, ∀ v ∈ H.edge e, d v - x v ≤ q e ∧ q e ≤ d v := by
    intro e he
    simp only [q, dif_pos he]
    exact (H.edge_intervals_common_point hstep hn he).choose_spec
  obtain ⟨S, hS, hsep, hbound⟩ := H.rounding_by_average hA hB ha hb hstep
    (H.degeneracyLevelCover rank x d y q)
    (fun e _ => H.degeneracyLevelCover_integrable rank x d y q e)
    (fun r _ => H.degeneracyLevelCover_covers hn hy hinj hlater hq r)
  refine ⟨S, hS, hsep, hbound.trans ?_⟩
  rw [hcost, mul_sum]
  exact sum_le_sum (fun e he => H.degeneracyLevelCover_integral_le hn hy.1 hlater he)

end Paper.Hypergraph
end

-- ===== from Paper/RoundingComplete.lean =====
section

noncomputable section
open Finset
attribute [local instance] Classical.propDecidable

namespace Paper.Hypergraph

/-- The existence part of Korchemna et al., Theorem 4.1. -/
theorem twoTerminal_rounding : TwoTerminalRounding := by
  intro H A B x hA hB hx
  let R := H.vertices.filter (fun v => x v ≠ 0)
  by_cases h : 8 + 4 * Real.log ((H.induce R).independenceNumber : ℝ) ≤ (6 * H.degeneracy : ℝ)
  · dsimp only [R] at h
    obtain ⟨S, hS, hsep, hcost⟩ := H.twoTerminal_independence_rounding hA hB hx
    refine ⟨S, hS, hsep, ?_⟩
    simpa only [twoTerminalFactor, min_eq_left h] using hcost
  · dsimp only [R] at h
    obtain ⟨S, hS, hsep, hcost⟩ := H.twoTerminal_degeneracy_rounding hA hB hx
    refine ⟨S, hS, hsep, ?_⟩
    simpa only [twoTerminalFactor, min_eq_right (le_of_not_ge h)] using hcost

/-- The nontrivial existence branch of Theorem 5.6 with the repaired cut-off
argument and the original constants. -/
theorem balanced_rounding : BalancedRounding :=
  balancedRounding_of_twoTerminalRounding twoTerminal_rounding

/-- The sharp cost factor in the manuscript's half-balanced specialization. -/
theorem manuscript_rounding_cost_bound {q : ℝ} (hq : 0 ≤ q) :
    ((44 + 8 * (Real.log (q / (1 - (1 / 2 : ℝ))) / Real.log 2)) /
      (1 - (1 / 2 : ℝ))) * q ≤
      120 * q * (Real.log (max 2 q) / Real.log 2) := by
  by_cases hq0 : q = 0
  · simp [hq0]
  have hqp : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let L := Real.log (max 2 q) / Real.log 2
  have hL : 1 ≤ L := by
    apply (le_div_iff₀ h2).mpr
    simpa using Real.log_le_log (by norm_num : (0 : ℝ) < 2) (le_max_left 2 q)
  have hlog : Real.log (q / (1 - (1 / 2 : ℝ))) ≤
      Real.log 2 + Real.log (max 2 q) := by
    calc
      _ ≤ Real.log (2 * max 2 q) := by
        apply Real.log_le_log (by positivity)
        have := le_max_right (2 : ℝ) q
        norm_num
        linarith
      _ = _ := Real.log_mul (by norm_num) (ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left 2 q)))
  have hratio : Real.log (q / (1 - (1 / 2 : ℝ))) / Real.log 2 ≤ 1 + L := by
    apply (div_le_iff₀ h2).mpr
    calc
      _ ≤ Real.log 2 + Real.log (max 2 q) := hlog
      _ = (1 + L) * Real.log 2 := by dsimp [L]; field_simp
  have hfactor : (44 + 8 * (Real.log (q / (1 - (1 / 2 : ℝ))) / Real.log 2)) /
      (1 - (1 / 2 : ℝ)) ≤ 120 * L := by
    norm_num at hratio ⊢
    linarith
  calc
    _ ≤ (120 * L) * q := mul_le_mul_of_nonneg_right hfactor hq
    _ = _ := by dsimp [L]; ring

/-- Both manuscript structural factors bound the same rounding estimate. -/
theorem manuscript_rounding_structural_bounds (H : Hypergraph)
    (hne : H.vertices.Nonempty) (T : Finset ℕ) :
    (min (8 + 4 * Real.log ((H.induce T).independenceNumber : ℝ))
      (6 * (H.degeneracy : ℝ)) + 1 ≤ 7 * (H.degeneracy : ℝ)) ∧
    (min (8 + 4 * Real.log ((H.induce T).independenceNumber : ℝ))
      (6 * (H.degeneracy : ℝ)) + 1 ≤
      13 * max 1 (Real.log (H.independenceNumber : ℝ) / Real.log 2)) := by
  have hd : (1 : ℝ) ≤ H.degeneracy := by exact_mod_cast H.degeneracy_ge_one hne
  have hm := log_nat_mono (H.structure_hereditary T).2
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  let L := max 1 (Real.log (H.independenceNumber : ℝ) / Real.log 2)
  have hL : 1 ≤ L := le_max_left _ _
  have hlog : Real.log (H.independenceNumber : ℝ) ≤ L := by
    have hh : Real.log (H.independenceNumber : ℝ) ≤ L * Real.log 2 :=
      (div_le_iff₀ h2).mp (le_max_right _ _)
    have := mul_le_mul_of_nonneg_left h2le (by linarith : 0 ≤ L)
    linarith
  constructor
  · linarith [min_le_right (8 + 4 * Real.log ((H.induce T).independenceNumber : ℝ))
      (6 * (H.degeneracy : ℝ))]
  · change _ ≤ 13 * L
    linarith [min_le_left (8 + 4 * Real.log ((H.induce T).independenceNumber : ℝ))
      (6 * (H.degeneracy : ℝ))]

/-- The manuscript's rounding proposition, with one separator satisfying both
bounds and one universal constant. This is Proposition 6.2 in the blueprint. -/
theorem manuscript_balanced_separator_rounding : ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ (H : Hypergraph) (γ x : ℕ → ℝ), H.EdgeWeight γ →
    H.FractionalBalanced γ (1 / 2) x →
    ∃ S ⊆ H.vertices, H.IntegralBalanced γ (5 / 6) S ∧
      H.setCoverCost S ≤ C₀ * (H.degeneracy : ℝ) * H.coverCost x *
        (Real.log (max 2 (H.coverCost x)) / Real.log 2) ∧
      H.setCoverCost S ≤ C₀ *
        max 1 (Real.log (H.independenceNumber : ℝ) / Real.log 2) * H.coverCost x *
        (Real.log (max 2 (H.coverCost x)) / Real.log 2) := by
  refine ⟨1560, by norm_num, ?_⟩
  intro H γ x hγ hx
  let q := H.coverCost x
  let L := Real.log (max 2 q) / Real.log 2
  have hq : 0 ≤ q := H.coverCost_nonneg x
  have hL : 0 ≤ L := by
    apply div_nonneg
    · exact Real.log_nonneg (by linarith [le_max_left (2 : ℝ) q])
    · exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  by_cases hempty : H.IntegralBalanced γ (5 / 6) ∅
  · refine ⟨∅, empty_subset _, hempty, ?_, ?_⟩ <;>
      rw [show H.setCoverCost ∅ = 0 from H.coverCost_eq_zero_of_nonpos (by simp [indicator])]
    · change 0 ≤ 1560 * (H.degeneracy : ℝ) * q * L
      positivity
    · change 0 ≤ 1560 * max 1 _ * q * L
      positivity
  · have hne : H.vertices.Nonempty := by
      have he : H.edges.Nonempty := by
        by_contra h
        have hz := not_nonempty_iff_eq_empty.mp h
        have := hγ.2
        simp [hz] at this
      obtain ⟨e, he⟩ := he
      obtain ⟨v, hv⟩ := H.edge_nonempty e he
      exact ⟨v, H.edge_subset e he hv⟩
    have hn : ¬ H.IntegralBalanced γ
        ((1 + 3 * (1 / 2 : ℝ)) / (2 + 2 * (1 / 2 : ℝ))) ∅ := by
      norm_num
      exact hempty
    obtain ⟨S, hS, hbal, hcost⟩ := balanced_rounding H γ x (1 / 2)
      (by norm_num) hγ.1 hx hn
    let T := H.vertices.filter (fun v => x v ≠ 0)
    let A := min (8 + 4 * Real.log ((H.induce T).independenceNumber : ℝ))
      (6 * (H.degeneracy : ℝ)) + 1
    have hA : 0 ≤ A := by
      have := log_nat_nonneg (H.induce T).independenceNumber
      dsimp [A]
      positivity
    have hsharp : H.setCoverCost S ≤ A * (120 * q * L) := by
      calc
        _ ≤ _ := hcost
        _ = A * (((44 + 8 * (Real.log (q / (1 - (1 / 2 : ℝ))) / Real.log 2)) /
            (1 - (1 / 2 : ℝ))) * q) := by dsimp [A, T, q]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (manuscript_rounding_cost_bound hq) hA
    obtain ⟨hd, ha⟩ := H.manuscript_rounding_structural_bounds hne T
    have hd' : A ≤ 13 * (H.degeneracy : ℝ) := by
      dsimp [A]
      linarith [Nat.cast_nonneg (α := ℝ) H.degeneracy]
    refine ⟨S, hS.trans (filter_subset _ _), by norm_num at hbal; exact hbal, ?_, ?_⟩
    · calc
        _ ≤ A * (120 * q * L) := hsharp
        _ ≤ (13 * (H.degeneracy : ℝ)) * (120 * q * L) :=
          mul_le_mul_of_nonneg_right hd' (by positivity)
        _ = _ := by dsimp [q, L]; ring
    · calc
        _ ≤ A * (120 * q * L) := hsharp
        _ ≤ (13 * max 1 (Real.log (H.independenceNumber : ℝ) / Real.log 2)) *
            (120 * q * L) := mul_le_mul_of_nonneg_right ha (by positivity)
        _ = _ := by dsimp [q, L]; ring

/-- The manuscript's main width comparison, with no external theorem hypothesis. -/
theorem main_width_comparison : MainWidthComparison :=
  main_width_comparison_of_rounding balanced_rounding

end Paper.Hypergraph
end


