-- Prove2me | solution 1 for NieYangPareto.dual_nonneg_cone_eq_closure_momentCone
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-12T17:19:50.544304+00:00
-- url     : https://prove2.me/submissions/a2526495-7a06-436c-8474-249cf0e6d871

import Mathlib
import Definitions.hex_7c.hex_48.Def_NieYangPareto_MOP
import Definitions.hex_e2.hex_1c.Def_NieYangPareto_Tms
import Definitions.hex_cf.hex_e9.Def_NieYangPareto_momentCone
import Definitions.hex_b7.hex_b9.Def_NieYangPareto_nonnegCone

open NieYangPareto MeasureTheory MvPolynomial

namespace NieYangParetoM6

private lemma eval_eq_sum_pair {n d : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ d) (x : Fin n → ℝ) :
    eval x p = ∑ α : TmsIndex n d, p.coeff α.1 * monomialValue x α.1 := by
  rw [MvPolynomial.eval_eq']
  have hsub : p.support ⊆ Finset.univ.image (Subtype.val : TmsIndex n d → Fin n →₀ ℕ) := by
    intro α hα
    refine Finset.mem_image.mpr ⟨⟨α, ?_⟩, Finset.mem_univ _, rfl⟩
    exact le_trans (Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hα) hp
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
    rfl
  · intro α _ hα
    rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul]

private lemma pair_monomialVector {n d : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ d) (x : Fin n → ℝ) :
    pair p (monomialVector d x) = eval x p := by
  rw [eval_eq_sum_pair p hp x]
  rfl

private lemma zero_mem_momentCone {n : ℕ} (K : Set (Fin n → ℝ)) (d : ℕ) :
    (0 : Tms n d) ∈ momentCone K d := by
  refine ⟨0, ?_, fun α => ⟨integrable_zero_measure, by simp⟩⟩
  simp

private lemma add_mem_momentCone {n : ℕ} {K : Set (Fin n → ℝ)} {d : ℕ}
    {y₁ y₂ : Tms n d} (h₁ : y₁ ∈ momentCone K d) (h₂ : y₂ ∈ momentCone K d) :
    y₁ + y₂ ∈ momentCone K d := by
  rcases h₁ with ⟨μ₁, hsupp₁, hint₁⟩
  rcases h₂ with ⟨μ₂, hsupp₂, hint₂⟩
  refine ⟨μ₁ + μ₂, ?_, fun α => ?_⟩
  · rw [Measure.support_add]
    exact Set.union_subset hsupp₁ hsupp₂
  · refine ⟨(hint₁ α).1.add_measure (hint₂ α).1, ?_⟩
    rw [Pi.add_apply, (hint₁ α).2, (hint₂ α).2, integral_add_measure (hint₁ α).1 (hint₂ α).1]

private lemma smul_mem_momentCone {n : ℕ} {K : Set (Fin n → ℝ)} {d : ℕ}
    {c : ℝ} (hc : 0 ≤ c) {y : Tms n d} (hy : y ∈ momentCone K d) :
    c • y ∈ momentCone K d := by
  rcases hy with ⟨μ, hsupp, hint⟩
  refine ⟨ENNReal.ofReal c • μ, ?_, fun α => ?_⟩
  · intro x hx
    apply hsupp
    rw [Measure.mem_support_iff_forall] at hx ⊢
    intro U hU
    have hpos := hx U hU
    rw [Measure.smul_apply, smul_eq_mul] at hpos
    exact pos_iff_ne_zero.mpr (right_ne_zero_of_mul (ne_of_gt hpos))
  · refine ⟨(hint α).1.smul_measure ENNReal.ofReal_ne_top, ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, (hint α).2, integral_smul_measure]
    simp [ENNReal.toReal_ofReal hc]

private lemma convex_momentCone {n : ℕ} (K : Set (Fin n → ℝ)) (d : ℕ) :
    Convex ℝ (momentCone K d) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb _
  exact add_mem_momentCone (smul_mem_momentCone ha hy₁) (smul_mem_momentCone hb hy₂)

private lemma smul_mem_closure_momentCone {n : ℕ} {K : Set (Fin n → ℝ)} {d : ℕ}
    {c : ℝ} (hc : 0 ≤ c) {y : Tms n d} (hy : y ∈ closure (momentCone K d)) :
    c • y ∈ closure (momentCone K d) := by
  have hcont : Continuous (fun z : Tms n d => c • z) := continuous_const_smul c
  have himg : c • y ∈ (fun z : Tms n d => c • z) '' closure (momentCone K d) := ⟨y, hy, rfl⟩
  have hsub : (fun z : Tms n d => c • z) '' closure (momentCone K d) ⊆
      closure ((fun z : Tms n d => c • z) '' momentCone K d) :=
    image_closure_subset_closure_image hcont
  refine closure_mono ?_ (hsub himg)
  rintro _ ⟨z, hz, rfl⟩
  exact smul_mem_momentCone hc hz

private lemma monomialVector_mem_momentCone {n : ℕ} {K : Set (Fin n → ℝ)} {d : ℕ}
    {x : Fin n → ℝ} (hx : x ∈ K) :
    monomialVector d x ∈ momentCone K d := by
  refine ⟨Measure.dirac x, ?_, fun α => ?_⟩
  · have hsub : (Measure.dirac x).support ⊆ {x} :=
      Measure.support_subset_of_isClosed isClosed_singleton (by
        rw [mem_ae_iff, Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet]
        simp)
    exact hsub.trans (Set.singleton_subset_iff.mpr hx)
  · have hmeas : Measurable (fun z : Fin n → ℝ => monomialValue z α.1) := by
      unfold monomialValue
      exact Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).pow_const _
    refine ⟨integrable_dirac (by simp), ?_⟩
    rw [integral_dirac' _ _ hmeas.stronglyMeasurable]
    rfl

private lemma pair_continuous {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Continuous (fun y : Tms n d => pair p y) := by
  unfold pair
  exact continuous_finsetSum _ fun α _ => continuous_const.mul (continuous_apply α)

private lemma poly_of_clm_totalDegree {n d : ℕ} (c : TmsIndex n d → ℝ) :
    (∑ α : TmsIndex n d, MvPolynomial.monomial α.1 (c α)).totalDegree ≤ d := by
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  refine Finset.sup_le fun α _ => ?_
  exact le_trans (MvPolynomial.totalDegree_monomial_le α.1 (c α)) α.2

private lemma coeff_poly_of_clm {n d : ℕ} (c : TmsIndex n d → ℝ) (α : TmsIndex n d) :
    (∑ β : TmsIndex n d, MvPolynomial.monomial β.1 (c β)).coeff α.1 = c α := by
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hβα
    rw [if_neg]
    exact fun h => hβα (Subtype.ext h)
  · intro h; exact absurd (Finset.mem_univ α) h

end NieYangParetoM6

open NieYangParetoM6 in
theorem solution {n m : ℕ} {E I : Type*} [Finite E] [Finite I]
    (P : MOP n m E I) (d : ℕ) :
    closure (momentCone P.K d) = {y : Tms n d | ∀ p ∈ nonnegCone P.K d, 0 ≤ pair p y} := by
  apply Set.Subset.antisymm
  · have hD_closed : IsClosed {y : Tms n d | ∀ p ∈ nonnegCone P.K d, 0 ≤ pair p y} := by
      have : {y : Tms n d | ∀ p ∈ nonnegCone P.K d, 0 ≤ pair p y} =
          ⋂ p ∈ nonnegCone P.K d, {y : Tms n d | 0 ≤ pair p y} := by
        ext y; simp
      rw [this]
      exact isClosed_biInter fun p _ => isClosed_le continuous_const (pair_continuous p)
    refine closure_minimal ?_ hD_closed
    intro y hy p hp
    rcases hy with ⟨μ, hsupp, hint⟩
    have hpair : pair p y = ∫ x, eval x p ∂μ := by
      unfold pair
      simp_rw [fun α => (hint α).2]
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum _ (fun α _ => (hint α).1.const_mul _)]
      congr 1
      funext x
      exact (eval_eq_sum_pair p hp.1 x).symm
    rw [hpair]
    refine integral_nonneg_of_ae ?_
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    exact hp.2 x (hsupp hx)
  · intro y₀ hy₀
    by_contra hnot
    have hconv : Convex ℝ (closure (momentCone P.K d)) := (convex_momentCone P.K d).closure
    obtain ⟨f, u, hfu, huf⟩ := geometric_hahn_banach_closed_point hconv isClosed_closure hnot
    have h0_mem : (0 : Tms n d) ∈ closure (momentCone P.K d) :=
      subset_closure (zero_mem_momentCone P.K d)
    have hu_pos : 0 < u := by simpa using hfu 0 h0_mem
    have hf_nonpos : ∀ y ∈ closure (momentCone P.K d), f y ≤ 0 := by
      intro y hy
      by_contra hpos
      push Not at hpos
      let c : ℝ := u / f y + 1
      have hc_nonneg : 0 ≤ c := by positivity
      have hcy : c • y ∈ closure (momentCone P.K d) := smul_mem_closure_momentCone hc_nonneg hy
      have hlt := hfu (c • y) hcy
      rw [map_smul, smul_eq_mul] at hlt
      have heq : c * f y = u + f y := by
        dsimp [c]
        field_simp [ne_of_gt hpos]
      linarith
    let c : TmsIndex n d → ℝ := fun α => - f (Pi.single α 1)
    let p : MvPolynomial (Fin n) ℝ := ∑ α : TmsIndex n d, MvPolynomial.monomial α.1 (c α)
    have hpair_eq : ∀ y : Tms n d, pair p y = - f y := by
      intro y
      have hy_decomp : y = ∑ α : TmsIndex n d, y α • Pi.single α (1 : ℝ) := by
        ext β
        simp [Finset.sum_apply, Pi.single_apply]
      calc pair p y
          = ∑ α : TmsIndex n d, (- f (Pi.single α 1)) * y α := by
              unfold pair
              refine Finset.sum_congr rfl fun α _ => ?_
              rw [coeff_poly_of_clm c α]
        _ = - ∑ α : TmsIndex n d, y α * f (Pi.single α 1) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun α _ => by ring
        _ = - f (∑ α : TmsIndex n d, y α • Pi.single α 1) := by
              rw [map_sum]
              congr 1
              refine Finset.sum_congr rfl fun α _ => by
                rw [map_smul, smul_eq_mul]
        _ = - f y := by rw [← hy_decomp]
    have hp_mem : p ∈ nonnegCone P.K d := by
      refine ⟨poly_of_clm_totalDegree c, fun x hx => ?_⟩
      rw [← pair_monomialVector p (poly_of_clm_totalDegree c) x, hpair_eq]
      have hmv : monomialVector d x ∈ closure (momentCone P.K d) :=
        subset_closure (monomialVector_mem_momentCone hx)
      linarith [hf_nonpos _ hmv]
    have h0le : 0 ≤ pair p y₀ := hy₀ p hp_mem
    rw [hpair_eq] at h0le
    linarith
