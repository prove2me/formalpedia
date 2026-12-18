-- Prove2me | solution 1 for RiskBasedADL.kkt_multiplier_alignment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:33:34.564303+00:00
-- url     : https://prove2.me/submissions/9e7ffcb0-81f0-4102-af38-2304f1136caa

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

open RiskBasedADL RBADL_B5 in
theorem solution {n d : ℕ} (M : MultiAssetModel n d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (pT : Ω → Fin d → ℝ) (v : Fin d → ℝ) (ϵ : Ω → ℝ)
    (h31 : M.Assumption31) (h32 : M.Assumption32) (h36 : Assumption36 P M.pτ v ϵ pT)
    (xs : Fin n → Fin d → ℝ) (lam : Fin d → ℝ) (mu nu : Fin n → Fin d → ℝ)
    (hkkt : M.KKT P pT xs lam mu nu) (hne : (M.Kint v xs).Nonempty)
    (hconn : M.CoverConnected v xs) :
    ∃ η : ℝ, (∀ k ∈ M.Kint v xs, lam k = η * v k) ∧
      ∀ i, ∀ k ∈ M.interiorCoords v xs i, η = deriv (psi P ϵ) (M.factorLev v i (xs i)) := by
  obtain ⟨k₀, hk₀⟩ := hne
  have hv : ∀ k ∈ M.Kint v xs, v k ≠ 0 := by
    intro k hk
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hk
    exact hi.1.2
  have hratio : ∀ k ∈ M.Kint v xs, lam k / v k = lam k₀ / v k₀ := by
    intro k hk
    obtain ⟨p⟩ := hconn k₀ hk₀ k hk
    exact (ratio_walk M P pT v ϵ h32 h36 xs lam mu nu hkkt k₀ k p).symm
  refine ⟨lam k₀ / v k₀, fun k hk => ?_, fun i k hk => ?_⟩
  · rw [← hratio k hk, div_mul_cancel₀ _ (hv k hk)]
  · have hkK : k ∈ M.Kint v xs := Set.mem_iUnion.2 ⟨i, hk⟩
    rw [← hratio k hkK, lam_eq M P pT v ϵ h32 h36 xs lam mu nu hkkt i k hk,
      mul_div_cancel_right₀ _ (hv k hkK)]
