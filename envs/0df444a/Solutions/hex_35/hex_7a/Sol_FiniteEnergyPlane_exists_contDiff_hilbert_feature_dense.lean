-- Prove2me | solution 1 for FiniteEnergyPlane.exists_contDiff_hilbert_feature_dense
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-12T11:13:53.734644+00:00
-- url     : https://prove2.me/submissions/a385944f-0ed5-4e0b-b483-24a878a4d847

import Mathlib
import Theorems.hex_b1.hex_48.Thm_FiniteEnergyPlane_separableSpace_lp_two

open TopologicalSpace Set Metric Filter
open scoped ContDiff

/-! Parameter-family infrastructure: separability of `ℓ²` and a smooth Hilbert-valued feature map
whose linear functionals are `C⁰`-dense on compact sets. -/


namespace FiniteEnergyPlane

section Dense

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma pfa_le_inf (k : ℕ) : ((k : ℕ∞) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top

noncomputable def pfaMono (α : ι →₀ ℕ) (y : ι → ℝ) : ℝ := ∏ j, y j ^ α j

lemma pfaMono_contDiff (α : ι →₀ ℕ) : ContDiff ℝ ∞ (pfaMono α) := by
  unfold pfaMono
  exact contDiff_prod fun j _ => (contDiff_apply ℝ ℝ j).pow _

noncomputable def pfaBump (R : ℕ) : ContDiffBump (0 : ι → ℝ) :=
  ⟨R + 1, R + 2, by positivity, by linarith⟩

noncomputable def pfaRaw (i : ℕ × (ι →₀ ℕ)) (y : ι → ℝ) : ℝ := (pfaBump (ι := ι) i.1) y * pfaMono i.2 y

lemma pfaRaw_contDiff (i : ℕ × (ι →₀ ℕ)) : ContDiff ℝ ∞ (pfaRaw (ι := ι) i) :=
  (pfaBump i.1).contDiff.mul (pfaMono_contDiff i.2)

lemma pfaRaw_bound (i : ℕ × (ι →₀ ℕ)) (k : ℕ) :
    ∃ C, ∀ y, ‖iteratedFDeriv ℝ k (pfaRaw (ι := ι) i) y‖ ≤ C := by
  have hc : HasCompactSupport (pfaRaw (ι := ι) i) := (pfaBump i.1).hasCompactSupport.mul_right
  exact ((pfaRaw_contDiff i).continuous_iteratedFDeriv (pfa_le_inf k)).bounded_above_of_compact_support
    (hc.iteratedFDeriv k)

noncomputable def pfaM (i : ℕ × (ι →₀ ℕ)) (k : ℕ) : ℝ := max 0 (Classical.choose (pfaRaw_bound i k))

lemma pfaM_spec (i : ℕ × (ι →₀ ℕ)) (k : ℕ) (y : ι → ℝ) :
    ‖iteratedFDeriv ℝ k (pfaRaw (ι := ι) i) y‖ ≤ pfaM i k :=
  (Classical.choose_spec (pfaRaw_bound i k) y).trans (le_max_right _ _)

lemma pfaM_nonneg (i : ℕ × (ι →₀ ℕ)) (k : ℕ) : 0 ≤ pfaM (ι := ι) i k := le_max_left _ _

noncomputable def pfaEnc : ℕ × (ι →₀ ℕ) → ℕ :=
  Classical.choose (Countable.exists_injective_nat (ℕ × (ι →₀ ℕ)))

lemma pfaEnc_inj : Function.Injective (pfaEnc (ι := ι)) :=
  Classical.choose_spec (Countable.exists_injective_nat (ℕ × (ι →₀ ℕ)))

noncomputable def pfaW (i : ℕ × (ι →₀ ℕ)) : ℝ :=
  2 ^ pfaEnc i * (1 + ∑ k ∈ Finset.range (pfaEnc i + 1), pfaM i k)

lemma pfaW_pos (i : ℕ × (ι →₀ ℕ)) : 0 < pfaW (ι := ι) i := by
  unfold pfaW
  have : 0 ≤ ∑ k ∈ Finset.range (pfaEnc i + 1), pfaM (ι := ι) i k :=
    Finset.sum_nonneg fun k _ => pfaM_nonneg i k
  positivity

/-- `c i * M i k ≤ (1/2)^(enc i)` for `k ≤ enc i`. -/
lemma pfa_weight_le (i : ℕ × (ι →₀ ℕ)) (k : ℕ) (hk : k ≤ pfaEnc i) :
    (pfaW (ι := ι) i)⁻¹ * pfaM i k ≤ (1 / 2 : ℝ) ^ pfaEnc i := by
  have hW := pfaW_pos (ι := ι) i
  rw [inv_mul_le_iff₀ hW]
  have hS : pfaM (ι := ι) i k ≤ ∑ k ∈ Finset.range (pfaEnc i + 1), pfaM i k :=
    Finset.single_le_sum (f := fun k => pfaM (ι := ι) i k) (fun k _ => pfaM_nonneg i k)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  unfold pfaW
  rw [show (2 : ℝ) ^ pfaEnc i * (1 + ∑ k ∈ Finset.range (pfaEnc i + 1), pfaM i k) *
      (1 / 2) ^ pfaEnc i = 1 + ∑ k ∈ Finset.range (pfaEnc i + 1), pfaM (ι := ι) i k by
    rw [mul_comm, ← mul_assoc, ← mul_pow]; norm_num]
  linarith

abbrev PfaL (ι : Type) := lp (fun _ : ℕ × (ι →₀ ℕ) => ℝ) 2

noncomputable def pfaTerm (i : ℕ × (ι →₀ ℕ)) (y : ι → ℝ) : PfaL ι :=
  pfaRaw i y • ((pfaW i)⁻¹ • lp.single 2 i (1 : ℝ))

noncomputable def pfaF (y : ι → ℝ) : PfaL ι := ∑' i, pfaTerm i y

lemma pfa_norm_single (i : ℕ × (ι →₀ ℕ)) : ‖(lp.single 2 i (1 : ℝ) : PfaL ι)‖ = 1 := by
  rw [lp.norm_single (by norm_num)]; simp

lemma pfaTerm_eq (i : ℕ × (ι →₀ ℕ)) :
    pfaTerm (ι := ι) i = ((ContinuousLinearMap.id ℝ ℝ).smulRight
      ((pfaW i)⁻¹ • lp.single 2 i (1 : ℝ) : PfaL ι)) ∘ pfaRaw i := by
  funext y; simp [pfaTerm]

lemma pfaTerm_bound (i : ℕ × (ι →₀ ℕ)) (k : ℕ) (y : ι → ℝ) :
    ‖iteratedFDeriv ℝ k (pfaTerm (ι := ι) i) y‖ ≤ (pfaW i)⁻¹ * pfaM i k := by
  rw [pfaTerm_eq]
  refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left _
    ((pfaRaw_contDiff i).contDiffAt) (pfa_le_inf k)).trans ?_
  have hL : ‖(ContinuousLinearMap.id ℝ ℝ).smulRight
      ((pfaW i)⁻¹ • lp.single 2 i (1 : ℝ) : PfaL ι)‖ ≤ (pfaW i)⁻¹ := by
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, pfa_norm_single]
    have := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℝ)
    have hW := (pfaW_pos (ι := ι) i)
    rw [Real.norm_of_nonneg (inv_nonneg.2 hW.le), mul_one]
    nlinarith [inv_nonneg.2 hW.le, norm_nonneg (ContinuousLinearMap.id ℝ ℝ)]
  exact mul_le_mul hL (pfaM_spec i k y) (norm_nonneg _) (inv_nonneg.2 (pfaW_pos i).le)

lemma pfa_summable (k : ℕ) : Summable fun i : ℕ × (ι →₀ ℕ) => (pfaW i)⁻¹ * pfaM i k := by
  have hg : Summable fun i : ℕ × (ι →₀ ℕ) => (1 / 2 : ℝ) ^ pfaEnc i :=
    summable_geometric_two.comp_injective pfaEnc_inj
  refine Summable.of_norm_bounded_eventually hg ?_
  have hfin : Set.Finite {i : ℕ × (ι →₀ ℕ) | pfaEnc i < k} :=
    (Set.finite_lt_nat k).preimage pfaEnc_inj.injOn
  refine hfin.eventually_cofinite_notMem.mono ?_
  intro i hi
  simp only [Set.mem_setOf_eq, not_lt] at hi
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (pfaW_pos i).le) (pfaM_nonneg i k))]
  exact pfa_weight_le i k hi

lemma pfaF_contDiff : ContDiff ℝ ∞ (pfaF (ι := ι)) := by
  refine contDiff_tsum (v := fun k i => (pfaW i)⁻¹ * pfaM i k) (fun i => ?_)
    (fun k _ => pfa_summable k) (fun k i y _ => pfaTerm_bound i k y)
  rw [pfaTerm_eq]
  exact ContinuousLinearMap.contDiff _ |>.comp (pfaRaw_contDiff i)

lemma pfaTerm_summable (y : ι → ℝ) : Summable fun i => pfaTerm (ι := ι) i y := by
  refine Summable.of_norm_bounded (pfa_summable 0) fun i => ?_
  have := pfaTerm_bound (ι := ι) i 0 y
  rwa [norm_iteratedFDeriv_zero] at this

lemma pfa_inner_single (i : ℕ × (ι →₀ ℕ)) (y : ι → ℝ) :
    inner ℝ (lp.single 2 i (1 : ℝ) : PfaL ι) (pfaF y) = (pfaW i)⁻¹ * pfaRaw i y := by
  unfold pfaF
  rw [← innerSL_apply_apply (𝕜 := ℝ), ContinuousLinearMap.map_tsum _ (pfaTerm_summable y)]
  have : ∀ j, (innerSL ℝ (lp.single 2 i (1 : ℝ) : PfaL ι)) (pfaTerm j y) =
      if j = i then (pfaW i)⁻¹ * pfaRaw i y else 0 := by
    intro j
    rw [innerSL_apply_apply, pfaTerm, lp.inner_single_left]
    by_cases h : j = i
    · subst h; simp [lp.single_apply_self]; ring
    · simp [lp.coeFn_smul, Pi.single_apply, Ne.symm h, h]
  exact (tsum_congr this).trans (tsum_ite_eq i _)

theorem pfa_dense (K : Set (ι → ℝ)) (hK : IsCompact K) (f : (ι → ℝ) → ℝ) (hf : ContinuousOn f K)
    (ε : ℝ) (hε : 0 < ε) : ∃ q : PfaL ι, ∀ y ∈ K, |inner ℝ q (pfaF y) - f y| ≤ ε := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨R, hR⟩ := exists_nat_ge r
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let cj : ι → C(K, ℝ) := fun j => ⟨fun y => (y : ι → ℝ) j, (continuous_apply j).comp continuous_subtype_val⟩
  let A : Subalgebra ℝ C(K, ℝ) := Algebra.adjoin ℝ (Set.range cj)
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have : ∃ j, (x : ι → ℝ) j ≠ (y : ι → ℝ) j := by
      by_contra h; push_neg at h; exact hxy (Subtype.ext (funext h))
    obtain ⟨j, hj⟩ := this
    exact ⟨⇑(cj j), ⟨cj j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩, hj⟩
  let fK : C(K, ℝ) := ⟨K.restrict f, hf.restrict⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    A hsep fK ε hε
  have hgA : (g : C(K, ℝ)) ∈ (MvPolynomial.aeval (R := ℝ) cj).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact g.2
  obtain ⟨P, hP⟩ := hgA
  refine ⟨∑ α ∈ P.support, (MvPolynomial.coeff α P / (pfaW (R, α))⁻¹) •
    (lp.single 2 (R, α) (1 : ℝ) : PfaL ι), fun y hy => ?_⟩
  have hbump : ∀ α : ι →₀ ℕ, pfaRaw (R, α) y = pfaMono α y := by
    intro α
    have : pfaBump (ι := ι) R y = 1 := by
      refine (pfaBump R).one_of_mem_closedBall ?_
      have := hr hy
      simp only [Metric.mem_closedBall, dist_zero_right] at this ⊢
      simp only [pfaBump]; push_cast; linarith
    simp [pfaRaw, this]
  have hval : inner ℝ (∑ α ∈ P.support, (MvPolynomial.coeff α P / (pfaW (R, α))⁻¹) •
      (lp.single 2 (R, α) (1 : ℝ) : PfaL ι)) (pfaF y) = MvPolynomial.eval y P := by
    rw [sum_inner, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [real_inner_smul_left, pfa_inner_single, hbump, pfaMono]
    have := (pfaW_pos (ι := ι) (R, α)).ne'
    field_simp
  have key : ∀ P' : MvPolynomial ι ℝ, (MvPolynomial.aeval cj P') ⟨y, hy⟩ = MvPolynomial.eval y P' := by
    intro P'
    induction P' using MvPolynomial.induction_on with
    | C a => simp [MvPolynomial.aeval_C]
    | add p q hp hq => simp only [map_add, ContinuousMap.add_apply, hp, hq]
    | mul_X p j hp =>
      simp only [map_mul, ContinuousMap.mul_apply, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]
      rfl
  have hgy : (g : C(K, ℝ)) ⟨y, hy⟩ = MvPolynomial.eval y P := by
    rw [← hP]; exact key P
  have hlt := (ContinuousMap.norm_coe_le_norm ((g : C(K, ℝ)) - fK) ⟨y, hy⟩).trans_lt hg
  rw [hval, ← hgy]
  simp only [ContinuousMap.sub_apply, Real.norm_eq_abs] at hlt
  exact hlt.le

end Dense

/-- A separable Hilbert space with a smooth feature map whose linear functionals approximate every
continuous function uniformly on every compact set. -/
theorem pfa_feature_dense (ι : Type) [Fintype ι] :
    ∃ (Λ : Type) (_ : NormedAddCommGroup Λ) (_ : InnerProductSpace ℝ Λ) (_ : CompleteSpace Λ)
      (_ : SeparableSpace Λ) (F : (ι → ℝ) → Λ), ContDiff ℝ ∞ F ∧
      ∀ K : Set (ι → ℝ), IsCompact K → ∀ f : (ι → ℝ) → ℝ, ContinuousOn f K → ∀ ε : ℝ, 0 < ε →
        ∃ q : Λ, ∀ y ∈ K, |inner ℝ q (F y) - f y| ≤ ε := by
  classical
  exact ⟨PfaL ι, inferInstance, inferInstance, inferInstance, separableSpace_lp_two _, pfaF,
    pfaF_contDiff, fun K hK f hf ε hε => pfa_dense K hK f hf ε hε⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped ContDiff

theorem solution (ι : Type) [Fintype ι] :
    ∃ (Λ : Type) (_ : NormedAddCommGroup Λ) (_ : InnerProductSpace ℝ Λ) (_ : CompleteSpace Λ)
      (_ : TopologicalSpace.SeparableSpace Λ) (F : (ι → ℝ) → Λ), ContDiff ℝ ∞ F ∧
      ∀ K : Set (ι → ℝ), IsCompact K → ∀ f : (ι → ℝ) → ℝ, ContinuousOn f K → ∀ ε : ℝ, 0 < ε →
        ∃ q : Λ, ∀ y ∈ K, |inner ℝ q (F y) - f y| ≤ ε :=
  pfa_feature_dense ι
