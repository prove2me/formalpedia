-- Prove2me | solution 1 for RiskBasedADL.factor_waterfilling_multi_asset
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:40:40.355094+00:00
-- url     : https://prove2.me/submissions/a5a6c6c6-d48e-40c1-bb01-8f961a3a0764

import Mathlib
import Definitions.hex_e7.hex_71.Def_RiskBasedADL_MultiAsset
import Definitions.hex_92.hex_89.Def_RiskBasedADL_SingleFactor

open MeasureTheory

namespace RBADL_FACTOR
open RiskBasedADL

variable {n d : ℕ}

lemma lo_le_zero (M : MultiAssetModel n d) (i : Fin n) (k : Fin d) : M.lo i k ≤ 0 := by
  unfold MultiAssetModel.lo; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma zero_le_up (M : MultiAssetModel n d) (i : Fin n) (k : Fin d) : 0 ≤ M.up i k := by
  unfold MultiAssetModel.up; split_ifs
  · exact le_max_left _ _
  · exact le_rfl

lemma lo_eq_zero (M : MultiAssetModel n d) (i : Fin n) (k : Fin d) (h : M.Q k = 0) :
    M.lo i k = 0 := by simp [MultiAssetModel.lo, h]

lemma up_eq_zero (M : MultiAssetModel n d) (i : Fin n) (k : Fin d) (h : M.Q k = 0) :
    M.up i k = 0 := by simp [MultiAssetModel.up, h]

/-- the off-`k₀` part of the factor exposure -/
noncomputable def S (M : MultiAssetModel n d) (v : Fin d → ℝ) (k₀ : Fin d) (i : Fin n) : ℝ :=
  ∑ k ∈ Finset.univ.erase k₀, v k * M.q i k

lemma factorLev_eq (M : MultiAssetModel n d) (v : Fin d → ℝ) (k₀ : Fin d) (i : Fin n)
    (xi : Fin d → ℝ) (h : ∀ k, k ≠ k₀ → xi k = 0) :
    M.factorLev v i xi = 1 / M.E i * S M v k₀ i + v k₀ / M.E i * (M.q i k₀ - xi k₀) := by
  unfold MultiAssetModel.factorLev S
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
  have : ∑ k ∈ Finset.univ.erase k₀, v k * (M.q i k - xi k) =
      ∑ k ∈ Finset.univ.erase k₀, v k * M.q i k := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [h k (Finset.ne_of_mem_erase hk), sub_zero]
  rw [this]; ring

lemma single_off (k₀ : Fin d) (t : ℝ) : ∀ k, k ≠ k₀ → (Pi.single k₀ t : Fin d → ℝ) k = 0 := by
  intro k hk; simp [hk]

lemma mem_Y_off (M : MultiAssetModel n d) (k₀ : Fin d) (hQ : ∀ k, k ≠ k₀ → M.Q k = 0)
    (i : Fin n) (xi : Fin d → ℝ) (hxi : xi ∈ M.Y i) : ∀ k, k ≠ k₀ → xi k = 0 := by
  intro k hk
  have h := hxi k
  rw [lo_eq_zero M i k (hQ k hk), up_eq_zero M i k (hQ k hk)] at h
  exact le_antisymm h.2 h.1

lemma single_mem_Y (M : MultiAssetModel n d) (k₀ : Fin d) (hQ : ∀ k, k ≠ k₀ → M.Q k = 0)
    (i : Fin n) (t : ℝ) (ht : t ∈ Set.Icc (M.lo i k₀) (M.up i k₀)) :
    (Pi.single k₀ t : Fin d → ℝ) ∈ M.Y i := by
  intro k
  by_cases hk : k = k₀
  · subst hk; simpa using ht
  · rw [single_off k₀ t k hk, lo_eq_zero M i k (hQ k hk), up_eq_zero M i k (hQ k hk)]
    exact ⟨le_rfl, le_rfl⟩

lemma affine_image (α β lo up : ℝ) (hβ : β ≠ 0) (hlu : lo ≤ up) :
    (fun t => α + β * t) '' Set.Icc lo up =
      Set.Icc (min (α + β * lo) (α + β * up)) (max (α + β * lo) (α + β * up)) := by
  ext ℓ; constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    rcases lt_or_gt_of_ne hβ with h | h
    · have e1 : α + β * up ≤ α + β * t := by nlinarith
      have e2 : α + β * t ≤ α + β * lo := by nlinarith
      exact ⟨le_trans (min_le_right _ _) e1, le_trans e2 (le_max_left _ _)⟩
    · have e1 : α + β * lo ≤ α + β * t := by nlinarith
      have e2 : α + β * t ≤ α + β * up := by nlinarith
      exact ⟨le_trans (min_le_left _ _) e1, le_trans e2 (le_max_right _ _)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(ℓ - α) / β, ?_, by simp only; field_simp; ring⟩
    rcases lt_or_gt_of_ne hβ with h | h
    · have hle : α + β * up ≤ α + β * lo := by nlinarith
      rw [min_eq_right hle] at h1; rw [max_eq_left hle] at h2
      constructor
      · rw [le_div_iff_of_neg h]; linarith
      · rw [div_le_iff_of_neg h]; linarith
    · have hle : α + β * lo ≤ α + β * up := by nlinarith
      rw [min_eq_left hle] at h1; rw [max_eq_right hle] at h2
      constructor
      · rw [le_div_iff₀ h]; linarith
      · rw [div_le_iff₀ h]; linarith

section single
variable (M : MultiAssetModel n d) (v : Fin d → ℝ) (k₀ : Fin d) (i : Fin n)

noncomputable def α : ℝ := 1 / M.E i * S M v k₀ i + v k₀ / M.E i * M.q i k₀
noncomputable def β : ℝ := -(v k₀ / M.E i)

lemma lo_le_up : M.lo i k₀ ≤ M.up i k₀ := le_trans (lo_le_zero M i k₀) (zero_le_up M i k₀)

lemma factorLev_affine (xi : Fin d → ℝ) (h : ∀ k, k ≠ k₀ → xi k = 0) :
    M.factorLev v i xi = α M v k₀ i + β M v k₀ i * xi k₀ := by
  rw [factorLev_eq M v k₀ i xi h]; unfold α β; ring

lemma image_eq (hQ : ∀ k, k ≠ k₀ → M.Q k = 0) :
    M.factorLev v i '' M.Y i = (fun t => α M v k₀ i + β M v k₀ i * t) '' Set.Icc (M.lo i k₀) (M.up i k₀) := by
  ext ℓ; constructor
  · rintro ⟨xi, hxi, rfl⟩
    refine ⟨xi k₀, hxi k₀, ?_⟩
    simp only
    rw [factorLev_affine M v k₀ i xi (mem_Y_off M k₀ hQ i xi hxi)]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨Pi.single k₀ t, single_mem_Y M k₀ hQ i t ht, ?_⟩
    rw [factorLev_affine M v k₀ i _ (single_off k₀ t)]
    simp

lemma beta_ne (h32 : M.Assumption32) (hv : v k₀ ≠ 0) : β M v k₀ i ≠ 0 := by
  unfold β; have := h32 i; exact neg_ne_zero.2 (div_ne_zero hv this.ne')

lemma image_Icc (h32 : M.Assumption32) (hQ : ∀ k, k ≠ k₀ → M.Q k = 0) (hv : v k₀ ≠ 0) :
    M.factorLev v i '' M.Y i = Set.Icc (M.levLo v i) (M.levHi v i) ∧
      M.levLo v i ≤ M.levHi v i := by
  have hA := affine_image (α M v k₀ i) (β M v k₀ i) _ _ (beta_ne M v k₀ i h32 hv) (lo_le_up M k₀ i)
  rw [← image_eq M v k₀ i hQ] at hA
  have hmm : min (α M v k₀ i + β M v k₀ i * M.lo i k₀) (α M v k₀ i + β M v k₀ i * M.up i k₀) ≤
      max (α M v k₀ i + β M v k₀ i * M.lo i k₀) (α M v k₀ i + β M v k₀ i * M.up i k₀) :=
    min_le_max
  have hlo : M.levLo v i = min (α M v k₀ i + β M v k₀ i * M.lo i k₀) (α M v k₀ i + β M v k₀ i * M.up i k₀) := by
    unfold MultiAssetModel.levLo; rw [hA, csInf_Icc hmm]
  have hhi : M.levHi v i = max (α M v k₀ i + β M v k₀ i * M.lo i k₀) (α M v k₀ i + β M v k₀ i * M.up i k₀) := by
    unfold MultiAssetModel.levHi; rw [hA, csSup_Icc hmm]
  rw [hA, hlo, hhi]; exact ⟨rfl, hmm⟩

/-- the explicit inverse `x^{k₀}_i(ℓ)` -/
noncomputable def g (ℓ : ℝ) : ℝ := M.q i k₀ - (M.E i * ℓ - S M v k₀ i) / v k₀

lemma g_spec (h32 : M.Assumption32) (hQ : ∀ k, k ≠ k₀ → M.Q k = 0) (hv : v k₀ ≠ 0)
    (ℓ : ℝ) (hℓ : ℓ ∈ Set.Icc (M.levLo v i) (M.levHi v i)) :
    g M v k₀ i ℓ ∈ Set.Icc (M.lo i k₀) (M.up i k₀) ∧
      M.factorLev v i (Pi.single k₀ (g M v k₀ i ℓ)) = ℓ := by
  have hE : M.E i ≠ 0 := (h32 i).ne'
  have hg : g M v k₀ i ℓ = (ℓ - α M v k₀ i) / β M v k₀ i := by
    unfold g α β; field_simp; ring
  have hβ := beta_ne M v k₀ i h32 hv
  rw [← (image_Icc M v k₀ i h32 hQ hv).1, image_eq M v k₀ i hQ] at hℓ
  obtain ⟨t, ht, hteq⟩ := hℓ
  simp only at hteq
  have htg : t = g M v k₀ i ℓ := by
    rw [hg, ← hteq]; field_simp; ring
  rw [← htg]
  refine ⟨ht, ?_⟩
  rw [factorLev_affine M v k₀ i _ (single_off k₀ t)]
  simpa using hteq

end single

/-! ### `ψ` -/

section psi
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ϵ : Ω → ℝ)

lemma integrable_part (hm : Measurable ϵ) (hi : Integrable ϵ P) (z : ℝ) :
    Integrable (fun ω => max (ϵ ω * z - 1) 0) P := by
  refine Integrable.mono' ((hi.norm.mul_const |z|).add (integrable_const (1 : ℝ))) ?_ ?_
  · exact ((hm.mul_const z).sub_const 1).max measurable_const |>.aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun ω => ?_)
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (le_max_right _ _)]
    show max _ _ ≤ |ϵ ω| * |z| + 1
    apply max_le
    · have : ϵ ω * z ≤ |ϵ ω| * |z| := by rw [← abs_mul]; exact le_abs_self _
      linarith
    · positivity

lemma psi_dist (hm : Measurable ϵ) (hi : Integrable ϵ P) (z z' : ℝ) :
    |psi P ϵ z - psi P ϵ z'| ≤ (∫ ω, |ϵ ω| ∂P) * |z - z'| := by
  unfold psi
  rw [← integral_sub (integrable_part P ϵ hm hi z) (integrable_part P ϵ hm hi z'),
    ← integral_mul_const]
  refine le_trans (abs_integral_le_integral_abs) (integral_mono_of_nonneg ?_ (hi.abs.mul_const _) ?_)
  · exact Filter.Eventually.of_forall (fun _ => abs_nonneg _)
  · refine Filter.Eventually.of_forall (fun ω => ?_)
    simp only
    refine le_trans (abs_max_sub_max_le_abs _ _ _) (le_of_eq ?_)
    rw [show ϵ ω * z - 1 - (ϵ ω * z' - 1) = ϵ ω * (z - z') by ring, abs_mul]

lemma psi_continuous (hm : Measurable ϵ) (hi : Integrable ϵ P) : Continuous (psi P ϵ) := by
  have hK : 0 ≤ ∫ ω, |ϵ ω| ∂P := integral_nonneg (fun _ => abs_nonneg _)
  refine (LipschitzWith.of_dist_le_mul (K := ⟨_, hK⟩) (fun z z' => ?_)).continuous
  simp only [Real.dist_eq]
  exact psi_dist P ϵ hm hi z z'

end psi

section target
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ϵ : Ω → ℝ)
  (M : MultiAssetModel n d) (v : Fin d → ℝ)

lemma ellStar_mem (hm : Measurable ϵ) (hi : Integrable ϵ P) (i : Fin n) (η : ℝ)
    (hle : M.levLo v i ≤ M.levHi v i) :
    M.ellStar P ϵ v i η ∈ M.targetSet P ϵ v i η := by
  have hc : Continuous (fun z => psi P ϵ z - η * z) :=
    (psi_continuous P ϵ hm hi).sub (continuous_const.mul continuous_id)
  obtain ⟨z0, hz0, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hle) hc.continuousOn
  have hne : (M.targetSet P ϵ v i η).Nonempty := ⟨z0, hz0, fun w hw => hmin hw⟩
  have hcl : IsClosed (M.targetSet P ϵ v i η) := by
    have : M.targetSet P ϵ v i η = Set.Icc (M.levLo v i) (M.levHi v i) ∩
        ⋂ w ∈ Set.Icc (M.levLo v i) (M.levHi v i), {z | psi P ϵ z - η * z ≤ psi P ϵ w - η * w} := by
      ext z; simp [MultiAssetModel.targetSet]
    rw [this]
    exact isClosed_Icc.inter (isClosed_biInter fun w _ => isClosed_le hc continuous_const)
  exact hcl.csInf_mem hne ⟨M.levLo v i, fun z hz => hz.1.1⟩

end target

/-! ### objective -/

section objective
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (M : MultiAssetModel n d) (pT : Ω → Fin d → ℝ) (v : Fin d → ℝ) (ϵ : Ω → ℝ)

lemma shortfall_eq (h32 : M.Assumption32) (h36 : Assumption36 P M.pτ v ϵ pT) (i : Fin n)
    (xi : Fin d → ℝ) (ω : Ω) :
    M.shortfall i xi (pT ω) = M.E i * max (ϵ ω * M.factorLev v i xi - 1) 0 := by
  have hE : 0 < M.E i := h32 i
  have key : M.equity i xi (pT ω) = M.E i - ϵ ω * ∑ k, v k * (M.q i k - xi k) := by
    rw [h36.2.2.2 ω]
    simp only [MultiAssetModel.equity, MultiAssetModel.E, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : ∑ k, M.q i k * (M.pe i k - (M.pτ k + ϵ ω * v k)) -
        ∑ k, xi k * (M.pτ k - (M.pτ k + ϵ ω * v k)) =
        ∑ k, M.q i k * (M.pe i k - M.pτ k) - ∑ k, ϵ ω * (v k * (M.q i k - xi k)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [Finset.mul_sum]; linarith
  unfold MultiAssetModel.shortfall
  rw [key, mul_max_of_nonneg _ _ hE.le, mul_zero]
  congr 1
  unfold MultiAssetModel.factorLev
  field_simp
  ring

lemma objective_eq (h32 : M.Assumption32) (h36 : Assumption36 P M.pτ v ϵ pT)
    (y : Fin n → Fin d → ℝ) :
    M.objective P pT y = ∑ i, M.E i * psi P ϵ (M.factorLev v i (y i)) := by
  unfold MultiAssetModel.objective MultiAssetModel.loss
  simp_rw [shortfall_eq P M pT v ϵ h32 h36]
  rw [integral_finsetSum _ (fun i _ =>
    (integrable_part P ϵ h36.1 h36.2.1 _).const_mul _)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_const_mul]; rfl

lemma sum_E_lev (h32 : M.Assumption32) (y : Fin n → Fin d → ℝ) (hy : ∑ i, y i = M.Q) :
    ∑ i, M.E i * M.factorLev v i (y i) = ∑ k, v k * (∑ i, M.q i k - M.Q k) := by
  have h1 : ∀ i, M.E i * M.factorLev v i (y i) = ∑ k, v k * (M.q i k - y i k) := by
    intro i; unfold MultiAssetModel.factorLev; field_simp [(h32 i).ne']
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  congr 2
  rw [← hy, Finset.sum_apply]

/-- Lagrangian verification: any feasible allocation realizing the targets `ℓ⋆(η)` of a
budget solution `η` is optimal. -/
lemma optimal_of_targets (h32 : M.Assumption32) (h36 : Assumption36 P M.pτ v ϵ pT) (η : ℝ)
    (hη : M.BudgetEq P ϵ v η) (xs : Fin n → Fin d → ℝ) (hxs : xs ∈ M.feasible)
    (hlev : ∀ i, M.factorLev v i (xs i) = M.ellStar P ϵ v i η)
    (hmem : ∀ i, M.ellStar P ϵ v i η ∈ M.targetSet P ϵ v i η)
    (hrange : ∀ i, ∀ yi ∈ M.Y i, M.factorLev v i yi ∈ Set.Icc (M.levLo v i) (M.levHi v i)) :
    M.IsOptimal P pT xs := by
  refine ⟨hxs, fun y hy => ?_⟩
  rw [objective_eq P M pT v ϵ h32 h36, objective_eq P M pT v ϵ h32 h36]
  have hloc : ∀ i, M.E i * (psi P ϵ (M.ellStar P ϵ v i η) - η * M.ellStar P ϵ v i η) ≤
      M.E i * (psi P ϵ (M.factorLev v i (y i)) - η * M.factorLev v i (y i)) := fun i =>
    mul_le_mul_of_nonneg_left ((hmem i).2 _ (hrange i (y i) (hy.2 i))) (h32 i).le
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hloc i)
  simp only [mul_sub, Finset.sum_sub_distrib] at hs
  have hb1 : ∑ i, M.E i * (η * M.ellStar P ϵ v i η) = η * ∑ k, v k * (∑ i, M.q i k - M.Q k) := by
    rw [← hη, Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
  have hb2 : ∑ i, M.E i * (η * M.factorLev v i (y i)) = η * ∑ k, v k * (∑ i, M.q i k - M.Q k) := by
    rw [← sum_E_lev M v h32 y hy.1, Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
  simp_rw [hlev]
  linarith

end objective

/-! ### the explicit single-asset allocation (Corollary B.10) -/

section explicit
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (M : MultiAssetModel n d) (pT : Ω → Fin d → ℝ) (v : Fin d → ℝ) (ϵ : Ω → ℝ)

lemma explicit_main (h32 : M.Assumption32) (h36 : Assumption36 P M.pτ v ϵ pT)
    (k₀ : Fin d) (hQ : ∀ k, k ≠ k₀ → M.Q k = 0) (hv : v k₀ ≠ 0) (η : ℝ)
    (hη : M.BudgetEq P ϵ v η) :
    (fun i => Pi.single k₀ (M.q i k₀ - (M.E i * M.ellStar P ϵ v i η -
        ∑ k ∈ Finset.univ.erase k₀, v k * M.q i k) / v k₀)) ∈ M.feasible ∧
      M.IsOptimal P pT (fun i => Pi.single k₀ (M.q i k₀ - (M.E i * M.ellStar P ϵ v i η -
        ∑ k ∈ Finset.univ.erase k₀, v k * M.q i k) / v k₀)) := by
  set xs : Fin n → Fin d → ℝ := fun i => Pi.single k₀ (M.q i k₀ - (M.E i * M.ellStar P ϵ v i η -
        ∑ k ∈ Finset.univ.erase k₀, v k * M.q i k) / v k₀) with hxs_def
  have hrng : ∀ i, M.factorLev v i '' M.Y i = Set.Icc (M.levLo v i) (M.levHi v i) ∧
      M.levLo v i ≤ M.levHi v i := fun i => image_Icc M v k₀ i h32 hQ hv
  have hmem : ∀ i, M.ellStar P ϵ v i η ∈ M.targetSet P ϵ v i η := fun i =>
    ellStar_mem P ϵ M v h36.1 h36.2.1 i η (hrng i).2
  have hspec : ∀ i, g M v k₀ i (M.ellStar P ϵ v i η) ∈ Set.Icc (M.lo i k₀) (M.up i k₀) ∧
      M.factorLev v i (Pi.single k₀ (g M v k₀ i (M.ellStar P ϵ v i η))) = M.ellStar P ϵ v i η :=
    fun i => g_spec M v k₀ i h32 hQ hv _ (hmem i).1
  have hxs_i : ∀ i, xs i = Pi.single k₀ (g M v k₀ i (M.ellStar P ϵ v i η)) := fun i => rfl
  have hY : ∀ i, xs i ∈ M.Y i := fun i => by
    rw [hxs_i]; exact single_mem_Y M k₀ hQ i _ (hspec i).1
  have hlev : ∀ i, M.factorLev v i (xs i) = M.ellStar P ϵ v i η := fun i => by
    rw [hxs_i]; exact (hspec i).2
  -- clearing
  have hsum : ∑ i, xs i = M.Q := by
    funext k
    rw [Finset.sum_apply]
    by_cases hk : k = k₀
    · rw [hk]
      have hx : ∀ i, xs i k₀ = M.q i k₀ - (M.E i * M.ellStar P ϵ v i η - S M v k₀ i) / v k₀ := by
        intro i; simp [hxs_def, S]
      simp_rw [hx]
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_sub_distrib]
      have hη' : ∑ i, M.E i * M.ellStar P ϵ v i η = ∑ k, v k * (∑ i, M.q i k - M.Q k) := hη
      have e1 : ∑ k, v k * (∑ i, M.q i k - M.Q k) =
          ∑ i, ∑ k, v k * M.q i k - ∑ k, v k * M.Q k := by
        rw [← Finset.sum_comm, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [mul_sub, Finset.mul_sum]
      have e2 : ∑ k, v k * M.Q k = v k₀ * M.Q k₀ :=
        Finset.sum_eq_single k₀ (fun k _ hk => by rw [hQ k hk, mul_zero]) (by simp)
      have e3 : ∑ i, ∑ k, v k * M.q i k = v k₀ * ∑ i, M.q i k₀ + ∑ i, S M v k₀ i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact (Finset.add_sum_erase _ _ (Finset.mem_univ k₀)).symm
      rw [hη', e1, e2, e3]
      field_simp
      ring
    · rw [hQ k hk]
      exact Finset.sum_eq_zero (fun i _ => single_off k₀ _ k hk)
  have hfeas : xs ∈ M.feasible := ⟨hsum, hY⟩
  refine ⟨hfeas, optimal_of_targets P M pT v ϵ h32 h36 η hη xs hfeas hlev hmem ?_⟩
  intro i yi hyi
  rw [← (hrng i).1]; exact ⟨yi, hyi, rfl⟩

end explicit

end RBADL_FACTOR

namespace RBADL_PSI
open RiskBasedADL Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ϵ : Ω → ℝ)

lemma prob_pos_Ioo (hm : Measurable ϵ) (f : ℝ → ENNReal) (hf : Measurable f) (hpos : ∀ x, 0 < f x)
    (hmap : P.map ϵ = volume.withDensity f) (a b : ℝ) (hab : a < b) :
    0 < P (ϵ ⁻¹' Set.Ioo a b) := by
  rw [← Measure.map_apply hm measurableSet_Ioo, hmap, withDensity_apply _ measurableSet_Ioo,
    setLIntegral_pos_iff hf]
  have : Function.support f = Set.univ := by
    ext x; simp [(hpos x).ne']
  rw [this, Set.univ_inter, Real.volume_Ioo]
  simpa using hab

lemma prob_singleton (hm : Measurable ϵ) (f : ℝ → ENNReal)
    (hmap : P.map ϵ = volume.withDensity f) (c : ℝ) : P (ϵ ⁻¹' {c}) = 0 := by
  rw [← Measure.map_apply hm (measurableSet_singleton c), hmap]
  exact withDensity_absolutelyContinuous _ _ (Real.volume_singleton)

lemma ae_ne_one (hm : Measurable ϵ) (f : ℝ → ENNReal)
    (hmap : P.map ϵ = volume.withDensity f) (z : ℝ) : ∀ᵐ ω ∂P, ϵ ω * z ≠ 1 := by
  rw [ae_iff]
  by_cases hz : z = 0
  · simp [hz]
  · refine measure_mono_null (fun ω hω => ?_) (prob_singleton P ϵ hm f hmap (1 / z))
    simp only [Set.mem_setOf_eq, not_not] at hω
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    field_simp; linarith

lemma hasDerivAt_part (e z : ℝ) (h : e * z ≠ 1) :
    HasDerivAt (fun x => max (e * x - 1) 0) (if 1 < e * z then e else 0) z := by
  have hc : Continuous (fun x : ℝ => e * x) := continuous_const.mul continuous_id
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [if_neg (not_lt.2 h'.le)]
    have hev : ∀ᶠ x in 𝓝 z, e * x < 1 := hc.continuousAt.eventually (gt_mem_nhds h')
    refine (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with x hx
    exact max_eq_right (by linarith)
  · rw [if_pos h']
    have hev : ∀ᶠ x in 𝓝 z, 1 < e * x := hc.continuousAt.eventually (lt_mem_nhds h')
    have hd : HasDerivAt (fun x => e * x - 1) e z := by
      simpa using ((hasDerivAt_id z).const_mul e).sub_const 1
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hev] with x hx
    exact max_eq_left (by linarith)

lemma ind_eq (z : ℝ) (ω : Ω) :
    Set.indicator {ω | 1 < ϵ ω * z} ϵ ω = if 1 < ϵ ω * z then ϵ ω else 0 := by
  simp [Set.indicator_apply]

lemma ind_meas (hm : Measurable ϵ) (z : ℝ) : Measurable (Set.indicator {ω | 1 < ϵ ω * z} ϵ) :=
  hm.indicator (measurableSet_lt measurable_const (hm.mul_const z))

lemma ind_integrable (hm : Measurable ϵ) (hi : Integrable ϵ P) (z : ℝ) :
    Integrable (Set.indicator {ω | 1 < ϵ ω * z} ϵ) P :=
  hi.indicator (measurableSet_lt measurable_const (hm.mul_const z))

lemma psi_hasDerivAt (hm : Measurable ϵ) (hi : Integrable ϵ P) (f : ℝ → ENNReal)
    (hmap : P.map ϵ = volume.withDensity f) (z : ℝ) :
    HasDerivAt (psi P ϵ) (∫ ω, Set.indicator {ω | 1 < ϵ ω * z} ϵ ω ∂P) z := by
  have := hasDerivAt_integral_of_dominated_loc_of_lip (μ := P)
    (F := fun x ω => max (ϵ ω * x - 1) 0) (F' := Set.indicator {ω | 1 < ϵ ω * z} ϵ)
    (x₀ := z) (bound := fun ω => |ϵ ω|) (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall (fun x =>
      (((hm.mul_const x).sub_const 1).max measurable_const).aestronglyMeasurable))
    (RBADL_FACTOR.integrable_part P ϵ hm hi z) (ind_meas ϵ hm z).aestronglyMeasurable
    (Eventually.of_forall (fun ω => by
      refine (LipschitzWith.of_dist_le_mul (fun x y => ?_)).lipschitzOnWith
      simp only [Real.dist_eq, Real.coe_nnabs, abs_abs]
      refine le_trans (abs_max_sub_max_le_abs _ _ _) (le_of_eq ?_)
      rw [show ϵ ω * x - 1 - (ϵ ω * y - 1) = ϵ ω * (x - y) by ring, abs_mul]))
    hi.abs
    ((ae_ne_one P ϵ hm f hmap z).mono (fun ω hω => by
      rw [ind_eq]; exact hasDerivAt_part (ϵ ω) z hω))
  exact this.2

lemma deriv_psi (hm : Measurable ϵ) (hi : Integrable ϵ P) (f : ℝ → ENNReal)
    (hmap : P.map ϵ = volume.withDensity f) :
    deriv (psi P ϵ) = fun z => ∫ ω, Set.indicator {ω | 1 < ϵ ω * z} ϵ ω ∂P :=
  funext fun z => (psi_hasDerivAt P ϵ hm hi f hmap z).deriv

lemma deriv_continuous (hm : Measurable ϵ) (hi : Integrable ϵ P) (f : ℝ → ENNReal)
    (hmap : P.map ϵ = volume.withDensity f) :
    Continuous (fun z => ∫ ω, Set.indicator {ω | 1 < ϵ ω * z} ϵ ω ∂P) := by
  rw [continuous_iff_continuousAt]
  intro z0
  refine continuousAt_of_dominated (bound := fun ω => |ϵ ω|)
    (Eventually.of_forall (fun x => (ind_meas ϵ hm x).aestronglyMeasurable))
    (Eventually.of_forall (fun x => Eventually.of_forall (fun ω => ?_))) hi.abs ?_
  · simpa [Real.norm_eq_abs] using norm_indicator_le_norm_self ϵ ω
  · refine (ae_ne_one P ϵ hm f hmap z0).mono (fun ω hω => ?_)
    have hc : Continuous (fun x : ℝ => ϵ ω * x) := continuous_const.mul continuous_id
    rcases lt_or_gt_of_ne hω with h' | h'
    · have hev : ∀ᶠ x in 𝓝 z0, ϵ ω * x < 1 := hc.continuousAt.eventually (gt_mem_nhds h')
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hev] with x hx
      rw [ind_eq, if_neg (not_lt.2 hx.le)]
    · have hev : ∀ᶠ x in 𝓝 z0, 1 < ϵ ω * x := hc.continuousAt.eventually (lt_mem_nhds h')
      refine (continuousAt_const (y := ϵ ω)).congr ?_
      filter_upwards [hev] with x hx
      rw [ind_eq, if_pos hx]

lemma psi_convex (hm : Measurable ϵ) (hi : Integrable ϵ P) : ConvexOn ℝ Set.univ (psi P ϵ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  unfold psi
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((RBADL_FACTOR.integrable_part P ϵ hm hi x).const_mul a)
      ((RBADL_FACTOR.integrable_part P ϵ hm hi y).const_mul b)]
  refine integral_mono (RBADL_FACTOR.integrable_part P ϵ hm hi _)
    (((RBADL_FACTOR.integrable_part P ϵ hm hi x).const_mul a).add
      ((RBADL_FACTOR.integrable_part P ϵ hm hi y).const_mul b)) (fun ω => ?_)
  simp only
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (ϵ ω * x - 1) 0) ha
  have h2 := mul_le_mul_of_nonneg_left (le_max_left (ϵ ω * y - 1) 0) hb
  have h3 := mul_nonneg ha (le_max_right (ϵ ω * x - 1) 0)
  have h4 := mul_nonneg hb (le_max_right (ϵ ω * y - 1) 0)
  apply max_le
  · have : ϵ ω * (a * x + b * y) - 1 = a * (ϵ ω * x - 1) + b * (ϵ ω * y - 1) := by
      obtain rfl : b = 1 - a := by linarith
      ring
    rw [this]; linarith
  · linarith

lemma deriv_strictMono (hm : Measurable ϵ) (hi : Integrable ϵ P) (f : ℝ → ENNReal)
    (hf : Measurable f) (hpos : ∀ x, 0 < f x) (hmap : P.map ϵ = volume.withDensity f) :
    StrictMono (fun z => ∫ ω, Set.indicator {ω | 1 < ϵ ω * z} ϵ ω ∂P) := by
  intro z z' hzz
  simp only
  rw [← sub_pos, ← integral_sub (ind_integrable P ϵ hm hi z') (ind_integrable P ϵ hm hi z)]
  have hnn : ∀ ω, 0 ≤ Set.indicator {ω | 1 < ϵ ω * z'} ϵ ω - Set.indicator {ω | 1 < ϵ ω * z} ϵ ω := by
    intro ω
    rw [ind_eq, ind_eq]
    split_ifs with h1 h2 h2
    · simp
    · nlinarith
    · nlinarith
    · simp
  rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hnn)
    ((ind_integrable P ϵ hm hi z').sub (ind_integrable P ϵ hm hi z))]
  -- an interval of values of ϵ on which the integrand is nonzero
  obtain ⟨a, b, hab, hI⟩ : ∃ a b : ℝ, a < b ∧ ∀ e ∈ Set.Ioo a b,
      (if 1 < e * z' then e else 0) - (if 1 < e * z then e else 0) ≠ 0 := by
    by_cases hz' : 0 < z'
    · by_cases hz : z ≤ 0
      · refine ⟨1 / z', 1 / z' + 1, by linarith, fun e ⟨h1, _⟩ => ?_⟩
        have he : 0 < e := lt_trans (by positivity) h1
        have k1 : 1 < e * z' := (div_lt_iff₀ hz').1 h1
        have k2 : ¬ 1 < e * z := by nlinarith
        rw [if_pos k1, if_neg k2]; linarith
      · push Not at hz
        refine ⟨1 / z', 1 / z, one_div_lt_one_div_of_lt hz hzz, fun e ⟨h1, h2⟩ => ?_⟩
        have he : 0 < e := lt_trans (by positivity) h1
        have k1 : 1 < e * z' := (div_lt_iff₀ hz').1 h1
        have k2 : ¬ 1 < e * z := not_lt.2 ((lt_div_iff₀ hz).1 h2).le
        rw [if_pos k1, if_neg k2]; linarith
    · push Not at hz'
      have hz : z < 0 := lt_of_lt_of_le hzz hz'
      rcases eq_or_lt_of_le hz' with h0 | h0
      · refine ⟨1 / z - 1, 1 / z, by linarith, fun e ⟨_, h2⟩ => ?_⟩
        have he : e < 0 := lt_trans h2 (by rw [one_div]; exact inv_lt_zero.2 hz)
        have k1 : ¬ 1 < e * z' := by rw [h0]; simp
        have k2 : 1 < e * z := (lt_div_iff_of_neg hz).1 h2
        rw [if_neg k1, if_pos k2]; linarith
      · refine ⟨1 / z', 1 / z, one_div_lt_one_div_of_neg_of_lt h0 hzz, fun e ⟨h1, h2⟩ => ?_⟩
        have he : e < 0 := lt_trans h2 (by rw [one_div]; exact inv_lt_zero.2 hz)
        have k1 : ¬ 1 < e * z' := not_lt.2 ((div_lt_iff_of_neg h0).1 h1).le
        have k2 : 1 < e * z := (lt_div_iff_of_neg hz).1 h2
        rw [if_neg k1, if_pos k2]; linarith
  refine lt_of_lt_of_le (prob_pos_Ioo P ϵ hm f hf hpos hmap a b hab) (measure_mono (fun ω hω => ?_))
  simp only [Function.mem_support]
  rw [ind_eq, ind_eq]
  exact hI _ hω

end RBADL_PSI


namespace RBADL_FV
open RiskBasedADL Filter Topology

/-! ### one-dimensional argmin over an interval -/
section abstract
variable (ψ D : ℝ → ℝ)

def tset (a b η : ℝ) : Set ℝ :=
  {z | z ∈ Set.Icc a b ∧ ∀ w ∈ Set.Icc a b, ψ z - η * z ≤ ψ w - η * w}

noncomputable def fstar (a b η : ℝ) : ℝ := sInf (tset ψ a b η)

variable {ψ D}

lemma cont_of (hd : ∀ z, HasDerivAt ψ (D z) z) : Continuous ψ :=
  continuous_iff_continuousAt.2 fun x => (hd x).continuousAt

lemma tangent (hd : ∀ z, HasDerivAt ψ (D z) z) (hD : StrictMono D) (z w : ℝ) :
    ψ z + D z * (w - z) ≤ ψ w := by
  have hcon := (cont_of hd).continuousOn (s := Set.univ)
  rcases lt_trichotomy z w with h | h | h
  · obtain ⟨c, hc', hcd⟩ := exists_hasDerivAt_eq_slope ψ D h
      ((cont_of hd).continuousOn) (fun x _ => hd x)
    have h1 : D z < D c := hD hc'.1
    rw [eq_div_iff (by linarith)] at hcd
    nlinarith [mul_le_mul_of_nonneg_right h1.le (sub_nonneg.2 h.le)]
  · subst h; simp
  · obtain ⟨c, hc', hcd⟩ := exists_hasDerivAt_eq_slope ψ D h
      ((cont_of hd).continuousOn) (fun x _ => hd x)
    have h1 : D c < D z := hD hc'.2
    rw [eq_div_iff (by linarith)] at hcd
    nlinarith [mul_le_mul_of_nonneg_right h1.le (sub_nonneg.2 h.le)]

lemma mem_tset_of (hd : ∀ z, HasDerivAt ψ (D z) z) (hD : StrictMono D) (a b η z : ℝ)
    (hz : z ∈ Set.Icc a b) (h1 : a < z → D z ≤ η) (h2 : z < b → η ≤ D z) :
    z ∈ tset ψ a b η := by
  refine ⟨hz, fun w hw => ?_⟩
  have ht := tangent hd hD z w
  rcases lt_trichotomy w z with h | h | h
  · have := h1 (lt_of_le_of_lt hw.1 h)
    nlinarith [mul_le_mul_of_nonneg_right this (sub_nonneg.2 h.le)]
  · subst h; exact le_rfl
  · have := h2 (lt_of_lt_of_le h hw.2)
    nlinarith [mul_le_mul_of_nonneg_right this (sub_nonneg.2 h.le)]

lemma deriv_le_of_mem (hd : ∀ z, HasDerivAt ψ (D z) z) (hc : Continuous D) (a b η z : ℝ)
    (hz : z ∈ tset ψ a b η) (haz : a < z) : D z ≤ η := by
  by_contra hlt
  push Not at hlt
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hc.continuousAt.eventually (lt_mem_nhds hlt))
  have hwz : max a (z - ε / 2) < z := max_lt haz (by linarith)
  have hw : max a (z - ε / 2) ∈ Set.Icc a b := ⟨le_max_left _ _, hwz.le.trans hz.1.2⟩
  obtain ⟨c, hc', hcd⟩ := exists_hasDerivAt_eq_slope ψ D hwz
    ((cont_of hd).continuousOn) (fun x _ => hd x)
  have hcz : dist c z < ε := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [le_max_right a (z - ε / 2), hc'.1, hc'.2]
  have hDc : η < D c := hball hcz
  rw [eq_div_iff (by linarith)] at hcd
  have hmin := hz.2 _ hw
  nlinarith [mul_lt_mul_of_pos_right hDc (sub_pos.2 hwz)]

lemma le_deriv_of_mem (hd : ∀ z, HasDerivAt ψ (D z) z) (hc : Continuous D) (a b η z : ℝ)
    (hz : z ∈ tset ψ a b η) (hzb : z < b) : η ≤ D z := by
  by_contra hlt
  push Not at hlt
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hc.continuousAt.eventually (gt_mem_nhds hlt))
  have hwz : z < min b (z + ε / 2) := lt_min hzb (by linarith)
  have hw : min b (z + ε / 2) ∈ Set.Icc a b := ⟨hz.1.1.trans hwz.le, min_le_left _ _⟩
  obtain ⟨c, hc', hcd⟩ := exists_hasDerivAt_eq_slope ψ D hwz
    ((cont_of hd).continuousOn) (fun x _ => hd x)
  have hcz : dist c z < ε := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [min_le_right b (z + ε / 2), hc'.1, hc'.2]
  have hDc : D c < η := hball hcz
  rw [eq_div_iff (by linarith)] at hcd
  have hmin := hz.2 _ hw
  nlinarith [mul_lt_mul_of_pos_right hDc (sub_pos.2 hwz)]

lemma tset_unique (hd : ∀ z, HasDerivAt ψ (D z) z) (hD : StrictMono D) (hc : Continuous D)
    (a b η z₁ z₂ : ℝ) (h₁ : z₁ ∈ tset ψ a b η) (h₂ : z₂ ∈ tset ψ a b η) : z₁ = z₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have e1 := le_deriv_of_mem hd hc a b η z₁ h₁ (lt_of_lt_of_le h h₂.1.2)
    have e2 := deriv_le_of_mem hd hc a b η z₂ h₂ (lt_of_le_of_lt h₁.1.1 h)
    have := hD h; linarith
  · have e1 := le_deriv_of_mem hd hc a b η z₂ h₂ (lt_of_lt_of_le h h₁.1.2)
    have e2 := deriv_le_of_mem hd hc a b η z₁ h₁ (lt_of_le_of_lt h₂.1.1 h)
    have := hD h; linarith

lemma fstar_mem (hd : ∀ z, HasDerivAt ψ (D z) z) (a b η : ℝ) (hab : a ≤ b) :
    fstar ψ a b η ∈ tset ψ a b η := by
  have hcf : Continuous (fun z => ψ z - η * z) :=
    (cont_of hd).sub (continuous_const.mul continuous_id)
  obtain ⟨z0, hz0, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hab) hcf.continuousOn
  have hne : (tset ψ a b η).Nonempty := ⟨z0, hz0, fun w hw => hmin hw⟩
  have hcl : IsClosed (tset ψ a b η) := by
    have : tset ψ a b η = Set.Icc a b ∩
        ⋂ w ∈ Set.Icc a b, {z | ψ z - η * z ≤ ψ w - η * w} := by
      ext z; simp [tset]
    rw [this]
    exact isClosed_Icc.inter (isClosed_biInter fun w _ => isClosed_le hcf continuous_const)
  exact hcl.csInf_mem hne ⟨a, fun z hz => hz.1.1⟩

lemma fstar_mono (hd : ∀ z, HasDerivAt ψ (D z) z) (a b : ℝ) (hab : a ≤ b) :
    Monotone (fstar ψ a b) := by
  intro η₁ η₂ h
  rcases eq_or_lt_of_le h with h | h
  · rw [h]
  have m1 := fstar_mem hd a b η₁ hab
  have m2 := fstar_mem hd a b η₂ hab
  by_contra hlt
  push Not at hlt
  have e1 := m1.2 _ m2.1
  have e2 := m2.2 _ m1.1
  nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 hlt)]

lemma fstar_right (hd : ∀ z, HasDerivAt ψ (D z) z) (hD : StrictMono D) (hc : Continuous D)
    (a b : ℝ) (hab : a ≤ b) (η₀ ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ η, η < η₀ + δ → fstar ψ a b η < fstar ψ a b η₀ + ε := by
  have m0 := fstar_mem hd a b η₀ hab
  by_cases hb : fstar ψ a b η₀ < b
  · set z₀ := fstar ψ a b η₀
    have hz01 : z₀ < min (z₀ + ε / 2) b := lt_min (by linarith) hb
    have hη0 : η₀ ≤ D z₀ := le_deriv_of_mem hd hc a b η₀ z₀ m0 hb
    have hDD := hD hz01
    refine ⟨D (min (z₀ + ε / 2) b) - η₀, by linarith, fun η hη => ?_⟩
    have m := fstar_mem hd a b η hab
    by_contra hge
    push Not at hge
    have hgt : min (z₀ + ε / 2) b < fstar ψ a b η :=
      lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hDle := deriv_le_of_mem hd hc a b η _ m (lt_of_le_of_lt m0.1.1 (hz01.trans hgt))
    have := hD hgt
    linarith
  · refine ⟨1, one_pos, fun η _ => ?_⟩
    have m := fstar_mem hd a b η hab
    push Not at hb
    linarith [m.1.2]

lemma fstar_left (hd : ∀ z, HasDerivAt ψ (D z) z) (hD : StrictMono D) (hc : Continuous D)
    (a b : ℝ) (hab : a ≤ b) (η₀ ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ η, η₀ - δ < η → fstar ψ a b η₀ - ε < fstar ψ a b η := by
  have m0 := fstar_mem hd a b η₀ hab
  by_cases ha : a < fstar ψ a b η₀
  · set z₀ := fstar ψ a b η₀
    have hz01 : max (z₀ - ε / 2) a < z₀ := max_lt (by linarith) ha
    have hη0 : D z₀ ≤ η₀ := deriv_le_of_mem hd hc a b η₀ z₀ m0 ha
    have hDD := hD hz01
    refine ⟨η₀ - D (max (z₀ - ε / 2) a), by linarith, fun η hη => ?_⟩
    have m := fstar_mem hd a b η hab
    by_contra hge
    push Not at hge
    have hgt : fstar ψ a b η < max (z₀ - ε / 2) a :=
      lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hDle := le_deriv_of_mem hd hc a b η _ m (lt_of_lt_of_le (hgt.trans hz01) m0.1.2)
    have := hD hgt
    linarith
  · refine ⟨1, one_pos, fun η _ => ?_⟩
    have m := fstar_mem hd a b η hab
    push Not at ha
    linarith [m.1.1]

lemma fstar_continuous (hd : ∀ z, HasDerivAt ψ (D z) z) (hD : StrictMono D) (hc : Continuous D)
    (a b : ℝ) (hab : a ≤ b) : Continuous (fstar ψ a b) := by
  rw [Metric.continuous_iff]
  intro η₀ ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := fstar_right hd hD hc a b hab η₀ ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := fstar_left hd hD hc a b hab η₀ ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun η hη => ?_⟩
  rw [Real.dist_eq] at hη ⊢
  rw [abs_sub_lt_iff] at hη ⊢
  have e1 := h₁ η (by linarith [min_le_left δ₁ δ₂])
  have e2 := h₂ η (by linarith [min_le_right δ₁ δ₂])
  constructor <;> linarith

lemma fstar_eq_a (hd : ∀ z, HasDerivAt ψ (D z) z) (hD : StrictMono D) (hc : Continuous D)
    (a b η : ℝ) (hab : a ≤ b) (h : η ≤ D a) : fstar ψ a b η = a :=
  tset_unique hd hD hc a b η _ _ (fstar_mem hd a b η hab)
    (mem_tset_of hd hD a b η a ⟨le_rfl, hab⟩ (fun h' => absurd h' (lt_irrefl a)) (fun _ => h))

lemma fstar_eq_b (hd : ∀ z, HasDerivAt ψ (D z) z) (hD : StrictMono D) (hc : Continuous D)
    (a b η : ℝ) (hab : a ≤ b) (h : D b ≤ η) : fstar ψ a b η = b :=
  tset_unique hd hD hc a b η _ _ (fstar_mem hd a b η hab)
    (mem_tset_of hd hD a b η b ⟨hab, le_rfl⟩ (fun _ => h) (fun h' => absurd h' (lt_irrefl b)))

lemma fstar_deriv (hd : ∀ z, HasDerivAt ψ (D z) z) (hD : StrictMono D) (hc : Continuous D)
    (a b η : ℝ) (hab : a ≤ b) (h₁ : D a < η) (h₂ : η < D b) : D (fstar ψ a b η) = η := by
  obtain ⟨z, hz, hDz⟩ := intermediate_value_Ioo hab hc.continuousOn ⟨h₁, h₂⟩
  have hm := mem_tset_of hd hD a b η z ⟨hz.1.le, hz.2.le⟩ (fun _ => hDz.le) (fun _ => hDz.ge)
  rw [tset_unique hd hD hc a b η _ _ (fstar_mem hd a b η hab) hm]
  exact hDz

end abstract

/-! ### the multi-asset model -/
section model
variable {n d : ℕ} (M : MultiAssetModel n d)

lemma Y_eq (i : Fin n) : M.Y i = Set.univ.pi (fun k => Set.Icc (M.lo i k) (M.up i k)) := by
  ext xi; simp only [MultiAssetModel.Y, Set.mem_setOf_eq, Set.mem_univ_pi, Set.mem_Icc]

lemma zero_mem_Y (i : Fin n) : (0 : Fin d → ℝ) ∈ M.Y i := fun k =>
  ⟨RBADL_FACTOR.lo_le_zero M i k, RBADL_FACTOR.zero_le_up M i k⟩

lemma factorLev_cont (v : Fin d → ℝ) (i : Fin n) : Continuous (M.factorLev v i) := by
  unfold MultiAssetModel.factorLev
  fun_prop

lemma image_bdd (v : Fin d → ℝ) (i : Fin n) :
    BddBelow (M.factorLev v i '' M.Y i) ∧ BddAbove (M.factorLev v i '' M.Y i) := by
  have hK : IsCompact (M.Y i) := by
    rw [Y_eq]; exact isCompact_univ_pi (fun k => isCompact_Icc)
  have := hK.image (factorLev_cont M v i)
  exact ⟨this.bddBelow, this.bddAbove⟩

lemma lev_mem (v : Fin d → ℝ) (i : Fin n) (yi : Fin d → ℝ) (hyi : yi ∈ M.Y i) :
    M.factorLev v i yi ∈ Set.Icc (M.levLo v i) (M.levHi v i) :=
  ⟨csInf_le (image_bdd M v i).1 ⟨yi, hyi, rfl⟩, le_csSup (image_bdd M v i).2 ⟨yi, hyi, rfl⟩⟩

lemma levLo_le_levHi (v : Fin d → ℝ) (i : Fin n) : M.levLo v i ≤ M.levHi v i :=
  (lev_mem M v i 0 (zero_mem_Y M i)).1.trans (lev_mem M v i 0 (zero_mem_Y M i)).2

lemma exists_feasible (h31 : M.Assumption31) : ∃ x, x ∈ M.feasible := by
  have hLU : ∀ k, ∑ i, M.lo i k ≤ M.Q k ∧ M.Q k ≤ ∑ i, M.up i k := by
    intro k
    have h := h31 k
    by_cases hp : 0 < M.Q k
    · constructor
      · simp only [MultiAssetModel.lo, if_pos hp.le, Finset.sum_const_zero]; exact hp.le
      · simp only [MultiAssetModel.up, if_pos hp]; exact h.2
    · by_cases h0 : 0 ≤ M.Q k
      · have : M.Q k = 0 := le_antisymm (not_lt.1 hp) h0
        simp [MultiAssetModel.lo, MultiAssetModel.up, this]
      · constructor
        · simp only [MultiAssetModel.lo, if_neg h0]; exact h.1
        · simp only [MultiAssetModel.up, if_neg hp, Finset.sum_const_zero]; linarith
  let L : Fin d → ℝ := fun k => ∑ i, M.lo i k
  let U : Fin d → ℝ := fun k => ∑ i, M.up i k
  let θ : Fin d → ℝ := fun k => if U k - L k = 0 then 0 else (M.Q k - L k) / (U k - L k)
  have hθ : ∀ k, 0 ≤ θ k ∧ θ k ≤ 1 := by
    intro k
    simp only [θ]
    split_ifs with h
    · exact ⟨le_rfl, zero_le_one⟩
    · have hpos : 0 < U k - L k := lt_of_le_of_ne (by linarith [hLU k]) (Ne.symm h)
      exact ⟨div_nonneg (by linarith [hLU k]) hpos.le, (div_le_one hpos).2 (by linarith [hLU k])⟩
  have hlu : ∀ i k, M.lo i k ≤ M.up i k := fun i k =>
    (RBADL_FACTOR.lo_le_zero M i k).trans (RBADL_FACTOR.zero_le_up M i k)
  refine ⟨fun i k => M.lo i k + θ k * (M.up i k - M.lo i k), ?_, fun i k => ?_⟩
  · funext k
    rw [Finset.sum_apply]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    show L k + θ k * (U k - L k) = M.Q k
    simp only [θ]
    split_ifs with h
    · have := hLU k; simp only [L, U] at h this ⊢; linarith
    · field_simp; ring
  · have := hθ k; have := hlu i k
    constructor <;> nlinarith

end model

end RBADL_FV


namespace RBADL_B5
open RiskBasedADL Filter Topology

variable {n d : ℕ} (M : MultiAssetModel n d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
  [IsProbabilityMeasure P] (pT : Ω → Fin d → ℝ) (v : Fin d → ℝ) (ϵ : Ω → ℝ)

lemma perAccount_eq (h32 : M.Assumption32) (h36 : Assumption36 P M.pτ v ϵ pT) (i : Fin n)
    (xi : Fin d → ℝ) : M.perAccount P pT i xi = M.E i * psi P ϵ (M.factorLev v i xi) := by
  unfold MultiAssetModel.perAccount
  simp_rw [RBADL_FACTOR.shortfall_eq P M pT v ϵ h32 h36]
  rw [integral_const_mul]; rfl

lemma factorLev_add_single (i : Fin n) (xi : Fin d → ℝ) (k : Fin d) (t : ℝ) :
    M.factorLev v i (xi + Pi.single k t) = M.factorLev v i xi - t * (v k / M.E i) := by
  unfold MultiAssetModel.factorLev
  have : ∑ k', v k' * (M.q i k' - (xi + Pi.single k t : Fin d → ℝ) k') =
      ∑ k', v k' * (M.q i k' - xi k') - v k * t := by
    have h2 : ∑ k', v k' * (Pi.single k t : Fin d → ℝ) k' = v k * t := by
      simp [Pi.single_apply]
    rw [← h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k' _ => ?_)
    simp only [Pi.add_apply]; ring
  rw [this]; ring

/-- the stationarity equation in an interior coordinate -/
lemma lam_eq (h32 : M.Assumption32) (h36 : Assumption36 P M.pτ v ϵ pT)
    (xs : Fin n → Fin d → ℝ) (lam : Fin d → ℝ) (mu nu : Fin n → Fin d → ℝ)
    (hkkt : M.KKT P pT xs lam mu nu) (i : Fin n) (k : Fin d)
    (hk : k ∈ M.interiorCoords v xs i) :
    lam k = deriv (psi P ϵ) (M.factorLev v i (xs i)) * v k := by
  obtain ⟨hm, hi, ⟨f, hf, hpos, hmap⟩, _⟩ := h36
  have hd : ∀ z, HasDerivAt (psi P ϵ) (deriv (psi P ϵ) z) z := fun z =>
    (RBADL_PSI.psi_hasDerivAt P ϵ hm hi f hmap z).differentiableAt.hasDerivAt
  obtain ⟨_, hlo, hup⟩ := hk
  have hmu : mu i k = 0 := by
    rcases mul_eq_zero.1 (hkkt.2.2.2.1 i k).1 with h | h
    · exact h
    · exact absurd h (by linarith)
  have hnu : nu i k = 0 := by
    rcases mul_eq_zero.1 (hkkt.2.2.2.1 i k).2 with h | h
    · exact h
    · exact absurd h (by linarith)
  set ℓ := M.factorLev v i (xs i)
  set c := v k / M.E i
  have hE : 0 < M.E i := h32 i
  -- the one-dimensional function
  set φ : ℝ → ℝ := fun t => M.E i * psi P ϵ (ℓ - t * c) + lam k * t with hφ
  have hmin : ∀ t, φ 0 ≤ φ t := by
    intro t
    have h := hkkt.2.2.2.2 i (xs i + Pi.single k t)
    rw [perAccount_eq M P pT v ϵ h32 ⟨hm, hi, ⟨f, hf, hpos, hmap⟩, ‹_›⟩,
      perAccount_eq M P pT v ϵ h32 ⟨hm, hi, ⟨f, hf, hpos, hmap⟩, ‹_›⟩,
      factorLev_add_single] at h
    have hs : ∑ k', (mu i k' - nu i k' - lam k') * ((xs i + Pi.single k t : Fin d → ℝ) k' - xs i k') =
        (mu i k - nu i k - lam k) * t := by
      simp [Pi.single_apply]
    rw [hs, hmu, hnu] at h
    simp only [hφ, zero_mul, sub_zero, mul_zero, add_zero]
    linarith
  have hg : HasDerivAt (fun t => ℓ - t * c) (-c) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_sub ℓ
  have hcomp := (hd ((fun t => ℓ - t * c) 0)).comp 0 hg
  have h1 := (hcomp.const_mul (M.E i)).add ((hasDerivAt_id (0 : ℝ)).const_mul (lam k))
  have hmin' : IsLocalMin ((fun y => M.E i * (psi P ϵ ∘ fun t => ℓ - t * c) y) +
      fun y => lam k * id y) 0 := by
    refine Filter.Eventually.of_forall (fun t => ?_)
    have := hmin t
    simp only [hφ] at this
    simp only [Pi.add_apply, Function.comp_apply, id]
    linarith
  have h0 := hmin'.hasDerivAt_eq_zero h1
  simp only [zero_mul, sub_zero, mul_one] at h0
  simp only [c] at h0
  field_simp at h0
  linarith

lemma ratio_walk (h32 : M.Assumption32) (h36 : Assumption36 P M.pτ v ϵ pT)
    (xs : Fin n → Fin d → ℝ) (lam : Fin d → ℝ) (mu nu : Fin n → Fin d → ℝ)
    (hkkt : M.KKT P pT xs lam mu nu) (u w : Fin d) (p : (M.coverGraph v xs).Walk u w) :
    lam u / v u = lam w / v w := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    rename_i a b c
    rw [← ih]
    rw [MultiAssetModel.coverGraph, SimpleGraph.fromRel_adj] at h
    obtain ⟨i, ha, hb⟩ : ∃ i, a ∈ M.interiorCoords v xs i ∧ b ∈ M.interiorCoords v xs i := by
      rcases h.2 with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩
      · exact ⟨i, h1, h2⟩
      · exact ⟨i, h2, h1⟩
    rw [lam_eq M P pT v ϵ h32 h36 xs lam mu nu hkkt i a ha,
      lam_eq M P pT v ϵ h32 h36 xs lam mu nu hkkt i b hb,
      mul_div_cancel_right₀ _ ha.1.2, mul_div_cancel_right₀ _ hb.1.2]

end RBADL_B5


namespace RBADL_B8
open RiskBasedADL Filter Topology

variable {n d : ℕ} (M : MultiAssetModel n d)

lemma interval_sub_image (v : Fin d → ℝ) (i : Fin n) :
    Set.Icc (M.levLo v i) (M.levHi v i) ⊆ M.factorLev v i '' M.Y i := by
  have hK : IsCompact (M.Y i) := by
    rw [RBADL_FV.Y_eq]; exact isCompact_univ_pi (fun k => isCompact_Icc)
  have hconv : Convex ℝ (M.Y i) := by
    rw [RBADL_FV.Y_eq]; exact convex_pi (fun k _ => convex_Icc _ _)
  have hcont := RBADL_FV.factorLev_cont M v i
  have himK := hK.image hcont
  have hne : (M.factorLev v i '' M.Y i).Nonempty := ⟨_, 0, RBADL_FV.zero_mem_Y M i, rfl⟩
  have hpc : IsPreconnected (M.factorLev v i '' M.Y i) :=
    hconv.isPreconnected.image _ hcont.continuousOn
  exact hpc.Icc_subset (himK.sInf_mem hne) (himK.sSup_mem hne)

end RBADL_B8


namespace RBADL_T310
open RiskBasedADL Filter Topology

lemma deriv_nonneg_of_right_min {Φ : ℝ → ℝ} {c δ : ℝ} (h : HasDerivAt Φ c 0) (hδ : 0 < δ)
    (hmin : ∀ t, 0 < t → t < δ → Φ 0 ≤ Φ t) : 0 ≤ c := by
  refine ge_of_tendsto h.tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  simp only [zero_add, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 ht.1.le) (sub_nonneg.2 (hmin t ht.1 ht.2))

variable {n d : ℕ} (M : MultiAssetModel n d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
  [IsProbabilityMeasure P] (pT : Ω → Fin d → ℝ) (v : Fin d → ℝ) (ϵ : Ω → ℝ)

/-- first-order condition for exchanging asset `k` from account `i` to account `j` -/
lemma exchange (h32 : M.Assumption32) (h36 : Assumption36 P M.pτ v ϵ pT)
    (x : Fin n → Fin d → ℝ) (hx : M.IsOptimal P pT x) (i j : Fin n) (k : Fin d)
    (hik : M.lo i k < x i k) (hjk : x j k < M.up j k) :
    0 ≤ (deriv (psi P ϵ) (M.factorLev v i (x i)) - deriv (psi P ϵ) (M.factorLev v j (x j))) * v k := by
  by_cases hij : i = j
  · subst hij; simp
  have h36' := h36
  obtain ⟨hm, hi, ⟨f, hf, hpos, hmap⟩, _⟩ := h36'
  have hd : ∀ z, HasDerivAt (psi P ϵ) (deriv (psi P ϵ) z) z := fun z =>
    (RBADL_PSI.psi_hasDerivAt P ϵ hm hi f hmap z).differentiableAt.hasDerivAt
  set w : Fin n → ℝ := fun j' => (if j' = j then 1 else 0) - (if j' = i then 1 else 0) with hw
  set y : ℝ → Fin n → Fin d → ℝ := fun t j' => x j' + Pi.single k (w j' * t) with hy
  set ℓ : Fin n → ℝ := fun j' => M.factorLev v j' (x j')
  set Φ : ℝ → ℝ := fun t => ∑ j', M.E j' * psi P ϵ (ℓ j' - (w j' * t) * (v k / M.E j')) with hΦ
  have hΦy : ∀ t, M.objective P pT (y t) = Φ t := by
    intro t
    rw [RBADL_FACTOR.objective_eq P M pT v ϵ h32 h36]
    refine Finset.sum_congr rfl (fun j' _ => ?_)
    simp only [hy]
    rw [RBADL_B5.factorLev_add_single]
  have hder : HasDerivAt Φ (∑ j', M.E j' * (deriv (psi P ϵ) (ℓ j') * -(w j' * (v k / M.E j')))) 0 := by
    apply HasDerivAt.fun_sum
    intro j' _
    have hg : HasDerivAt (fun t => ℓ j' - (w j' * t) * (v k / M.E j')) (-(w j' * (v k / M.E j'))) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).const_mul (w j')).mul_const (v k / M.E j')).const_sub (ℓ j')
      simpa using this
    have hc := (hd ((fun t => ℓ j' - (w j' * t) * (v k / M.E j')) 0)).comp 0 hg
    simp only [mul_zero, zero_mul, sub_zero] at hc
    exact hc.const_mul (M.E j')
  have hval : (∑ j', M.E j' * (deriv (psi P ϵ) (ℓ j') * -(w j' * (v k / M.E j')))) =
      (deriv (psi P ϵ) (ℓ i) - deriv (psi P ϵ) (ℓ j)) * v k := by
    have h1 : ∀ j', M.E j' * (deriv (psi P ϵ) (ℓ j') * -(w j' * (v k / M.E j'))) =
        -(w j' * (deriv (psi P ϵ) (ℓ j') * v k)) := by
      intro j'; field_simp [(h32 j').ne']
    simp_rw [h1, hw, sub_mul, Finset.sum_neg_distrib, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  rw [hval] at hder
  refine deriv_nonneg_of_right_min hder (δ := min (x i k - M.lo i k) (M.up j k - x j k))
    (lt_min (by linarith) (by linarith)) (fun t ht0 htδ => ?_)
  have hδ1 : t < x i k - M.lo i k := lt_of_lt_of_le htδ (min_le_left _ _)
  have hδ2 : t < M.up j k - x j k := lt_of_lt_of_le htδ (min_le_right _ _)
  have hfeas : y t ∈ M.feasible := by
    refine ⟨?_, fun j' k' => ?_⟩
    · funext k'
      rw [Finset.sum_apply]
      simp only [hy, Pi.add_apply]
      rw [Finset.sum_add_distrib]
      have hx1 : ∑ j', x j' k' = M.Q k' := by rw [← Finset.sum_apply, hx.1.1]
      have hs : ∑ j', (Pi.single k (w j' * t) : Fin d → ℝ) k' = 0 := by
        by_cases hk' : k' = k
        · subst hk'
          simp only [Pi.single_eq_same, hw, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
            zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
        · simp [hk']
      rw [hx1, hs, add_zero]
    · have hb := hx.1.2 j' k'
      simp only [hy, Pi.add_apply]
      by_cases hk' : k' = k
      · subst hk'
        simp only [Pi.single_eq_same, hw]
        by_cases h1 : j' = j
        · subst h1
          rw [if_pos rfl, if_neg (Ne.symm hij)]
          constructor <;> linarith [hb.1, hb.2]
        · by_cases h2 : j' = i
          · subst h2
            rw [if_neg h1, if_pos rfl]
            constructor <;> linarith [hb.1, hb.2]
          · rw [if_neg h1, if_neg h2]; simpa using hb
      · simpa [hk'] using hb
  have h0 : Φ 0 = M.objective P pT x := by
    rw [← hΦy 0]; congr 1; funext j'; simp [hy]
  rw [h0, ← hΦy t]
  exact hx.2 _ hfeas

end RBADL_T310

open RiskBasedADL RBADL_T310 RBADL_B8 RBADL_B5 RBADL_FV RBADL_PSI RBADL_FACTOR in
theorem solution {n d : ℕ} (M : MultiAssetModel n d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (pT : Ω → Fin d → ℝ) (v : Fin d → ℝ) (ϵ : Ω → ℝ)
    (h31 : M.Assumption31) (h32 : M.Assumption32) (h36 : Assumption36 P M.pτ v ϵ pT)
    (hvQ : ∀ k, M.Q k ≠ 0 → v k ≠ 0) (hcpd : ∃ x, M.IsOptimal P pT x ∧ M.CPD v x) :
    ∀ η : ℝ, M.BudgetEq P ϵ v η → ∃ xs ∈ M.feasible,
      (∀ i, M.factorLev v i (xs i) = M.ellStar P ϵ v i η) ∧ M.IsOptimal P pT xs := by
  intro η' hη'
  obtain ⟨x, hx, hcpd⟩ := hcpd
  have h36' := h36
  obtain ⟨hm, hi, ⟨f, hf, hpos, hmap⟩, _⟩ := h36'
  have hd : ∀ z, HasDerivAt (psi P ϵ) (deriv (psi P ϵ) z) z := fun z =>
    (psi_hasDerivAt P ϵ hm hi f hmap z).differentiableAt.hasDerivAt
  have hD : StrictMono (deriv (psi P ϵ)) := by
    rw [deriv_psi P ϵ hm hi f hmap]; exact deriv_strictMono P ϵ hm hi f hf hpos hmap
  have hc : Continuous (deriv (psi P ϵ)) := by
    rw [deriv_psi P ϵ hm hi f hmap]; exact deriv_continuous P ϵ hm hi f hmap
  set D := deriv (psi P ϵ) with hDdef
  set ℓ : Fin n → ℝ := fun i => M.factorLev v i (x i) with hℓ
  have hint : ∀ k i i', k ∈ M.interiorCoords v x i → k ∈ M.interiorCoords v x i' →
      D (ℓ i) = D (ℓ i') := by
    intro k i i' h1 h2
    have e1 := exchange M P pT v ϵ h32 h36 x hx i i' k h1.2.1 h2.2.2
    have e2 := exchange M P pT v ϵ h32 h36 x hx i' i k h2.2.1 h1.2.2
    have : (D (ℓ i) - D (ℓ i')) * v k = 0 := by
      simp only [hℓ, hDdef] at e1 e2 ⊢; nlinarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h h1.1.2
  have hwalk : ∀ u w (p : (M.coverGraph v x).Walk u w), ∀ i i',
      u ∈ M.interiorCoords v x i → w ∈ M.interiorCoords v x i' → D (ℓ i) = D (ℓ i') := by
    intro u w p
    induction p with
    | nil => intro i i' h1 h2; exact hint _ i i' h1 h2
    | cons h p ih =>
      rename_i a b c
      intro i i' h1 h2
      rw [MultiAssetModel.coverGraph, SimpleGraph.fromRel_adj] at h
      obtain ⟨j, ha, hb⟩ : ∃ j, a ∈ M.interiorCoords v x j ∧ b ∈ M.interiorCoords v x j := by
        rcases h.2 with ⟨j, h1, h2⟩ | ⟨j, h1, h2⟩
        · exact ⟨j, h1, h2⟩
        · exact ⟨j, h2, h1⟩
      rw [hint a i j h1 ha]
      exact ih j i' hb h2
  obtain ⟨η, hηK⟩ : ∃ η, ∀ k ∈ M.activeSet v, ∀ i, k ∈ M.interiorCoords v x i → D (ℓ i) = η := by
    by_cases hne : (M.Kint v x).Nonempty
    · obtain ⟨k0, hk0⟩ := hne
      obtain ⟨i0, hi0⟩ := Set.mem_iUnion.1 hk0
      refine ⟨D (ℓ i0), fun k _ i hik => ?_⟩
      have hkK : k ∈ M.Kint v x := Set.mem_iUnion.2 ⟨i, hik⟩
      obtain ⟨p⟩ := hcpd.2 k0 hk0 k hkK
      exact (hwalk _ _ p i0 i hi0 hik).symm
    · exact ⟨0, fun k _ i hik => absurd ⟨k, Set.mem_iUnion.2 ⟨i, hik⟩⟩ hne⟩
  have hcover : ∀ k ∈ M.activeSet v, ∃ i, k ∈ M.interiorCoords v x i := by
    intro k hk
    have : k ∈ M.Kint v x := by rw [hcpd.1]; exact hk
    exact Set.mem_iUnion.1 this
  have hkey : ∀ j, ∀ yj ∈ M.Y j, 0 ≤ (D (ℓ j) - η) * (M.factorLev v j yj - ℓ j) := by
    intro j yj hyj
    have hdiff : M.factorLev v j yj - ℓ j = (∑ k, v k * (x j k - yj k)) / M.E j := by
      simp only [hℓ]
      unfold MultiAssetModel.factorLev
      rw [div_sub_div_same, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [hdiff, mul_div_assoc']
    refine div_nonneg ?_ (h32 j).le
    rw [Finset.mul_sum]
    refine Finset.sum_nonneg (fun k _ => ?_)
    have hb := hyj k
    have hxb := hx.1.2 j k
    by_cases hk : k ∈ M.activeSet v
    · obtain ⟨i, hik⟩ := hcover k hk
      have hηi := hηK k hk i hik
      rcases lt_trichotomy (yj k) (x j k) with h | h | h
      · have e := exchange M P pT v ϵ h32 h36 x hx j i k (lt_of_le_of_lt hb.1 h) hik.2.2
        simp only [hℓ, hDdef] at e hηi ⊢
        rw [← hηi]
        nlinarith [mul_nonneg e (sub_nonneg.2 h.le)]
      · rw [h]; simp
      · have e := exchange M P pT v ϵ h32 h36 x hx i j k hik.2.1 (lt_of_lt_of_le h hb.2)
        simp only [hℓ, hDdef] at e hηi ⊢
        rw [← hηi]
        nlinarith [mul_nonneg e (sub_nonneg.2 h.le)]
    · have hQ : M.Q k = 0 := by
        by_contra hQ
        exact hk ⟨hQ, hvQ k hQ⟩
      rw [RBADL_FACTOR.lo_eq_zero M j k hQ, RBADL_FACTOR.up_eq_zero M j k hQ] at hb hxb
      have e1 : yj k = 0 := le_antisymm hb.2 hb.1
      have e2 : x j k = 0 := le_antisymm hxb.2 hxb.1
      rw [e1, e2]; simp
  have hab := levLo_le_levHi M v
  have hmem : ∀ j, ℓ j ∈ M.targetSet P ϵ v j η := by
    intro j
    refine ⟨lev_mem M v j _ (hx.1.2 j), fun w hw => ?_⟩
    obtain ⟨yj, hyj, rfl⟩ := interval_sub_image M v j hw
    have ht := tangent hd hD (ℓ j) (M.factorLev v j yj)
    have hk := hkey j yj hyj
    nlinarith
  have hEq : ∀ j, ℓ j = M.ellStar P ϵ v j η := fun j =>
    tset_unique hd hD hc _ _ η _ _ (hmem j) (fstar_mem hd _ _ η (hab j))
  -- the targets of η and η' coincide
  have hsum : ∀ η₀, M.BudgetEq P ϵ v η₀ →
      ∑ j, M.E j * M.ellStar P ϵ v j η₀ = ∑ j, M.E j * ℓ j := by
    intro η₀ h
    rw [h]; exact (sum_E_lev M v h32 x hx.1.1).symm
  have hbud : M.BudgetEq P ϵ v η := by
    show ∑ j, M.E j * M.ellStar P ϵ v j η = _
    rw [← sum_E_lev M v h32 x hx.1.1]
    exact Finset.sum_congr rfl (fun j _ => by rw [← hEq j])
  have hsame : ∀ j, M.ellStar P ϵ v j η' = M.ellStar P ϵ v j η := by
    have hmono : ∀ j, Monotone (M.ellStar P ϵ v j) := fun j => fstar_mono hd _ _ (hab j)
    have key : ∀ a b : ℝ, M.BudgetEq P ϵ v a → M.BudgetEq P ϵ v b → a ≤ b →
        ∀ j, M.ellStar P ϵ v j a = M.ellStar P ϵ v j b := by
      intro a b ha hb hle
      have hz : ∑ j, M.E j * (M.ellStar P ϵ v j b - M.ellStar P ϵ v j a) = 0 := by
        simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, hsum a ha, hsum b hb, sub_self]
      have hnn : ∀ j ∈ Finset.univ, 0 ≤ M.E j * (M.ellStar P ϵ v j b - M.ellStar P ϵ v j a) :=
        fun j _ => mul_nonneg (h32 j).le (sub_nonneg.2 (hmono j hle))
      intro j
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hz j (Finset.mem_univ j)
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (h32 j).ne'
      · linarith
    intro j
    rcases le_total η' η with h | h
    · exact key _ _ hη' hbud h j
    · exact (key _ _ hbud hη' h j).symm
  exact ⟨x, hx.1, fun j => by rw [hsame j, ← hEq j], hx⟩
