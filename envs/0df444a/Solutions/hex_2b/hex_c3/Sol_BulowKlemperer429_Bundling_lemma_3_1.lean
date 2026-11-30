-- Prove2me | solution 1 for BulowKlemperer429.Bundling.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:17:29.002453+00:00
-- url     : https://prove2.me/submissions/8aa9cb40-add8-4bf3-ae7d-72867b3b52ac

import Mathlib
import Definitions.hex_ae.hex_31.Def_BulowKlemperer429_Bundling_Residual
open MeasureTheory
open scoped NNReal ENNReal
set_option autoImplicit false
namespace BK_L31
open BulowKlemperer429.Bundling MultiItemRev.BundlingOpt Set Filter Topology
variable {ι : Type} [Fintype ι]
lemma payoff_ge (M : Mechanism ι) (hIC : IsIC M) (x y : ι → ℝ≥0) :
    buyerPayoff M x + ∑ i, M.q x i * ((y i : ℝ) - x i) ≤ buyerPayoff M y := by
  have h := hIC y x
  unfold buyerPayoff at *
  have : ∑ i, M.q x i * ((y i : ℝ) - x i) = ∑ i, M.q x i * (y i : ℝ) - ∑ i, M.q x i * (x i : ℝ) := by
    rw [← Finset.sum_sub_distrib]; congr 1; funext i; ring
  linarith
lemma slice_eq [DecidableEq ι] (M : Mechanism ι) (v : ι → ℝ≥0) (j : ι) (z : ℝ) :
    residualSlice M v j z = BulowKlemperer429.Bundling.residual M (Function.update v j z.toNNReal) := by
  classical
  unfold residualSlice
  congr!
lemma sum_update_diff (v : ι → ℝ≥0) (j : ι) (a b : ℝ≥0) (f : ι → ℝ) [DecidableEq ι] :
    ∑ i, f i * ((Function.update v j b i : ℝ) - (Function.update v j a i : ℝ)) = f j * ((b:ℝ) - a) := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [Function.update_of_ne hi]
  · simp
lemma sum_update_diff' (v : ι → ℝ≥0) (j : ι) (a b : ℝ≥0) [DecidableEq ι] :
    ∑ i, (Function.update v j b i : ℝ) - ∑ i, (Function.update v j a i : ℝ) = (b:ℝ) - a := by
  have := sum_update_diff v j a b (fun _ => 1)
  simp only [one_mul] at this
  rw [← this, Finset.sum_sub_distrib]
lemma residual_incr (M : Mechanism ι) (hIC : IsIC M) (v : ι → ℝ≥0) (j : ι) (a b : ℝ≥0)
    [DecidableEq ι] :
    ((b:ℝ) - a) * (1 - M.q (Function.update v j b) j) ≤
      BulowKlemperer429.Bundling.residual M (Function.update v j b) - BulowKlemperer429.Bundling.residual M (Function.update v j a) ∧
    BulowKlemperer429.Bundling.residual M (Function.update v j b) - BulowKlemperer429.Bundling.residual M (Function.update v j a) ≤
      ((b:ℝ) - a) * (1 - M.q (Function.update v j a) j) := by
  have h1 := payoff_ge M hIC (Function.update v j a) (Function.update v j b)
  have h2 := payoff_ge M hIC (Function.update v j b) (Function.update v j a)
  rw [sum_update_diff] at h1 h2
  have h3 := sum_update_diff' v j a b
  unfold BulowKlemperer429.Bundling.residual
  constructor <;> nlinarith
lemma residualReal_concave (M : Mechanism ι) (hIC : IsIC M) :
    ConcaveOn ℝ {v : ι → ℝ | ∀ j, 0 ≤ v j} (residualReal M) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb _ j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hx j; have := hy j; positivity
  · intro x hx y hy a b ha hb hab
    set z : ι → ℝ := a • x + b • y with hz
    have hzpos : ∀ j, 0 ≤ z j := fun j => by
      simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := hx j; have := hy j; positivity
    have cx : ∀ j, (((x j).toNNReal : ℝ≥0) : ℝ) = x j := fun j => Real.coe_toNNReal _ (hx j)
    have cy : ∀ j, (((y j).toNNReal : ℝ≥0) : ℝ) = y j := fun j => Real.coe_toNNReal _ (hy j)
    have cz : ∀ j, (((z j).toNNReal : ℝ≥0) : ℝ) = z j := fun j => Real.coe_toNNReal _ (hzpos j)
    have h1 := payoff_ge M hIC (fun j => (z j).toNNReal) (fun j => (x j).toNNReal)
    have h2 := payoff_ge M hIC (fun j => (z j).toNNReal) (fun j => (y j).toNNReal)
    simp only [cx, cy, cz] at h1 h2
    unfold residualReal BulowKlemperer429.Bundling.residual
    simp only [cx, cy, cz, smul_eq_mul]
    have hlin : ∑ i, M.q (fun j => (z j).toNNReal) i * (a * (x i - z i) + b * (y i - z i)) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      have : a * (x i - z i) + b * (y i - z i) = 0 := by
        simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have : a * x i + b * y i - (a + b) * (a * x i + b * y i) = 0 := by rw [hab]; ring
        linarith
      rw [this, mul_zero]
    have hsplit : ∑ i, M.q (fun j => (z j).toNNReal) i * (a * (x i - z i) + b * (y i - z i)) =
        a * ∑ i, M.q (fun j => (z j).toNNReal) i * (x i - z i) +
        b * ∑ i, M.q (fun j => (z j).toNNReal) i * (y i - z i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1; funext i; ring
    have hsum : ∑ i, z i = a * ∑ i, x i + b * ∑ i, y i := by
      simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    rw [hsum]
    have hA := mul_le_mul_of_nonneg_left h1 ha
    have hB := mul_le_mul_of_nonneg_left h2 hb
    have hu : buyerPayoff M (fun j => (z j).toNNReal) ≤
        a * buyerPayoff M (fun j => (x j).toNNReal) + b * buyerPayoff M (fun j => (y j).toNNReal) := by
      have e : buyerPayoff M (fun j => (z j).toNNReal) =
          (a + b) * buyerPayoff M (fun j => (z j).toNNReal) := by rw [hab, one_mul]
      rw [e]; nlinarith
    linarith
theorem main {ι : Type} [Fintype ι]
    (M : MultiItemRev.BundlingOpt.Mechanism ι)
    (hM : MultiItemRev.BundlingOpt.IsAdmissible M)
    (_hNPT : MultiItemRev.BundlingOpt.IsNPT M) :
    ConcaveOn ℝ {v : ι → ℝ | ∀ j, 0 ≤ v j} (residualReal M) ∧
    (∀ v j, MonotoneOn (residualSlice M v j) (Set.Ici 0)) ∧
    (∀ v j, LipschitzOnWith 1 (residualSlice M v j) (Set.Ici 0)) ∧
    (∀ v j, HasDerivWithinAt (residualSlice M v j)
        (rightDeriv (residualSlice M v j) (v j : ℝ)) (Set.Ioi (v j : ℝ)) (v j : ℝ) ∧
      rightDeriv (residualSlice M v j) (v j : ℝ) ≤ 1 - M.q v j) := by
  classical
  obtain ⟨hF, hIC, _, _⟩ := hM
  have hconc := residualReal_concave M hIC
  have incr : ∀ (v : ι → ℝ≥0) (j : ι) (a b : ℝ), 0 ≤ a → 0 ≤ b →
      (b - a) * (1 - M.q (Function.update v j b.toNNReal) j) ≤
        residualSlice M v j b - residualSlice M v j a ∧
      residualSlice M v j b - residualSlice M v j a ≤
        (b - a) * (1 - M.q (Function.update v j a.toNNReal) j) := by
    intro v j a b ha hb
    rw [slice_eq, slice_eq]
    have := residual_incr M hIC v j a.toNNReal b.toNNReal
    rwa [Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb] at this
  have hmono : ∀ v j, MonotoneOn (residualSlice M v j) (Set.Ici 0) := by
    intro v j a ha b hb hab
    have h := (incr v j a b ha hb).1
    have hq := (hF (Function.update v j b.toNNReal) j).2
    have : 0 ≤ (b - a) * (1 - M.q (Function.update v j b.toNNReal) j) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  refine ⟨hconc, hmono, ?_, ?_⟩
  · intro v j
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    rcases le_total a b with hab | hab
    · have h := (incr v j a b ha hb).2
      have hq := (hF (Function.update v j a.toNNReal) j).1
      have hm := hmono v j ha hb hab
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      have : (b - a) * (1 - M.q (Function.update v j a.toNNReal) j) ≤ b - a := by nlinarith
      linarith
    · have h := (incr v j b a hb ha).2
      have hq := (hF (Function.update v j b.toNNReal) j).1
      have hm := hmono v j hb ha hab
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      have : (a - b) * (1 - M.q (Function.update v j b.toNNReal) j) ≤ a - b := by nlinarith
      linarith
  · intro v j
    set f := residualSlice M v j with hf
    set x0 : ℝ := (v j : ℝ) with hx0
    have hx0pos : 0 ≤ x0 := (v j).2
    have hupd : Function.update v j x0.toNNReal = v := by
      rw [hx0, Real.toNNReal_coe]; exact Function.update_eq_self j v
    have hslice_conc : ConcaveOn ℝ (Set.Ici 0) f := by
      refine ⟨convex_Ici 0, ?_⟩
      intro a ha b hb α β hα hβ hαβ
      have hfeq : ∀ z : ℝ, f z = residualReal M (Function.update (fun i => (v i : ℝ)) j z) := by
        intro z
        rw [hf, slice_eq]
        unfold residualReal
        congr 1
        funext i
        by_cases h : i = j
        · subst h; simp
        · simp [Function.update_of_ne h]
      have hmem : ∀ z : ℝ, 0 ≤ z → Function.update (fun i => (v i : ℝ)) j z ∈
          {v : ι → ℝ | ∀ j, 0 ≤ v j} := by
        intro z hz i
        by_cases h : i = j
        · subst h; simpa using hz
        · simp [Function.update_of_ne h]
      have key := hconc.2 (hmem a ha) (hmem b hb) hα hβ hαβ
      rw [hfeq, hfeq, hfeq]
      convert key using 2
      funext i
      by_cases h : i = j
      · subst h; simp
      · simp only [Function.update_of_ne h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [← add_mul, hαβ, one_mul]
    have hslope_le : ∀ y, x0 < y → slope f x0 y ≤ 1 - M.q v j := by
      intro y hy
      have h := (incr v j x0 y hx0pos (by linarith)).2
      rw [hupd] at h
      rw [slope_def_field]
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hanti : AntitoneOn (slope f x0) (Set.Ioo x0 (x0 + 1)) :=
      (hslice_conc.antitoneOn_slope_gt (show x0 ∈ Set.Ici (0:ℝ) from hx0pos)).mono
        (fun y hy => ⟨le_trans hx0pos hy.1.le, hy.1⟩)
    have hbdd : BddAbove (slope f x0 '' Set.Ioo x0 (x0 + 1)) := by
      refine ⟨1 - M.q v j, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact hslope_le y hy.1
    have ht := hanti.tendsto_nhdsWithin_Ioo_right
      (⟨x0 + 1/2, by constructor <;> linarith⟩) hbdd
    have hder : HasDerivWithinAt f (sSup (slope f x0 '' Set.Ioo x0 (x0 + 1))) (Set.Ioi x0) x0 := by
      rw [hasDerivWithinAt_iff_tendsto_slope]
      simpa using ht
    have hder' := hder.differentiableWithinAt.hasDerivWithinAt
    refine ⟨hder', ?_⟩
    have huniq : rightDeriv f x0 = sSup (slope f x0 '' Set.Ioo x0 (x0 + 1)) := by
      unfold rightDeriv
      exact hder.derivWithin (uniqueDiffWithinAt_Ioi x0)
    rw [huniq]
    exact csSup_le ⟨_, ⟨x0 + 1/2, by constructor <;> linarith, rfl⟩⟩
      (by rintro _ ⟨y, hy, rfl⟩; exact hslope_le y hy.1)
end BK_L31
open BulowKlemperer429.Bundling in
theorem solution {ι : Type} [Fintype ι]
    (M : MultiItemRev.BundlingOpt.Mechanism ι)
    (hM : MultiItemRev.BundlingOpt.IsAdmissible M)
    (hNPT : MultiItemRev.BundlingOpt.IsNPT M) :
    ConcaveOn ℝ {v : ι → ℝ | ∀ j, 0 ≤ v j} (residualReal M) ∧
    (∀ v j, MonotoneOn (residualSlice M v j) (Set.Ici 0)) ∧
    (∀ v j, LipschitzOnWith 1 (residualSlice M v j) (Set.Ici 0)) ∧
    (∀ v j, HasDerivWithinAt (residualSlice M v j)
        (rightDeriv (residualSlice M v j) (v j : ℝ)) (Set.Ioi (v j : ℝ)) (v j : ℝ) ∧
      rightDeriv (residualSlice M v j) (v j : ℝ) ≤ 1 - M.q v j) :=
  BK_L31.main M hM hNPT
