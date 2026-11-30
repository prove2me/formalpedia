-- Prove2me | solution 1 for EthierKurtz.ItoV.exists_quadratic_variation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T12:45:36.119204+00:00
-- url     : https://prove2.me/submissions/1e43cc4b-28e8-4355-8e99-450181346f6a

import Mathlib
import Definitions.hex_67.hex_f1.Def_EthierKurtz_IsSourceLocalMartingale


open MeasureTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- A real function is bounded. -/
def Bdd (f : Ω → ℝ) : Prop := ∃ B, ∀ ω, |f ω| ≤ B

lemma Bdd.add {f g : Ω → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (fun ω => f ω + g ω) := by
  obtain ⟨A, hA⟩ := hf; obtain ⟨B, hB⟩ := hg
  exact ⟨A + B, fun ω => (abs_add_le _ _).trans (add_le_add (hA ω) (hB ω))⟩

lemma Bdd.sub {f g : Ω → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (fun ω => f ω - g ω) := by
  obtain ⟨A, hA⟩ := hf; obtain ⟨B, hB⟩ := hg
  exact ⟨A + B, fun ω => (abs_sub _ _).trans (add_le_add (hA ω) (hB ω))⟩

lemma Bdd.mul {f g : Ω → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (fun ω => f ω * g ω) := by
  obtain ⟨A, hA⟩ := hf; obtain ⟨B, hB⟩ := hg
  refine ⟨A * B, fun ω => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hA ω) (hB ω) (abs_nonneg _) ((abs_nonneg _).trans (hA ω))

lemma Bdd.const (c : ℝ) : Bdd (fun _ : Ω => c) := ⟨|c|, fun _ => le_rfl⟩

lemma Bdd.sum {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Bdd (f i)) :
    Bdd (fun ω => ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun ω => by simp⟩
  | insert a s ha ih =>
    have h1 := hf a (mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h1.add h2

lemma Bdd.integrable {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Bdd f)
    (hm : AEStronglyMeasurable f P) : Integrable f P := by
  obtain ⟨B, hB⟩ := hf
  exact Integrable.of_bound hm B (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hB ω)

/-- Orthogonality of increments to bounded past-measurable weights (discrete martingale
property, stated without conditional expectations). -/
def OrthoIncr (P : Measure Ω) (𝒢 : Filtration ℕ m0) (Y : ℕ → Ω → ℝ) : Prop :=
  ∀ l (W : Ω → ℝ), StronglyMeasurable[𝒢 l] W → Bdd W →
    ∫ ω, W ω * (Y (l + 1) ω - Y l ω) ∂P = 0

variable {P : Measure Ω} [IsFiniteMeasure P] {𝒢 : Filtration ℕ m0}

lemma OrthoIncr.integral_mul_sub {Y : ℕ → Ω → ℝ} (hO : OrthoIncr P 𝒢 Y)
    (hY : StronglyAdapted 𝒢 Y) (hYb : ∀ l, Bdd (Y l))
    {l k : ℕ} (hlk : l ≤ k) (W : Ω → ℝ) (hW : StronglyMeasurable[𝒢 l] W) (hWb : Bdd W) :
    ∫ ω, W ω * (Y k ω - Y l ω) ∂P = 0 := by
  induction k, hlk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hsplit : (fun ω => W ω * (Y (k + 1) ω - Y l ω)) =
        fun ω => W ω * (Y k ω - Y l ω) + W ω * (Y (k + 1) ω - Y k ω) := by
      funext ω; ring
    have hWk : StronglyMeasurable[𝒢 k] W := hW.mono (𝒢.mono hk)
    have hWm : StronglyMeasurable W := hW.mono (𝒢.le l)
    have hYm : ∀ j, StronglyMeasurable (Y j) := fun j => (hY j).mono (𝒢.le j)
    rw [hsplit, integral_add, ih, hO k W hWk hWb, add_zero]
    · exact (hWb.mul ((hYb k).sub (hYb l))).integrable
        ((hWm.mul ((hYm k).sub (hYm l))).aestronglyMeasurable)
    · exact (hWb.mul ((hYb (k+1)).sub (hYb k))).integrable
        ((hWm.mul ((hYm (k+1)).sub (hYm k))).aestronglyMeasurable)

/-- Discrete isometry for martingale transforms. -/
theorem OrthoIncr.integral_sq_transform {Y : ℕ → Ω → ℝ} (hO : OrthoIncr P 𝒢 Y)
    (hY : StronglyAdapted 𝒢 Y) (hYb : ∀ l, Bdd (Y l))
    {D : ℕ → Ω → ℝ} (hD : StronglyAdapted 𝒢 D) (hDb : ∀ l, Bdd (D l)) (K : ℕ) :
    ∫ ω, (∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) ^ 2 ∂P =
      ∫ ω, ∑ l ∈ range K, (D l ω) ^ 2 * (Y (l + 1) ω - Y l ω) ^ 2 ∂P := by
  have hYm : ∀ j, StronglyMeasurable (Y j) := fun j => (hY j).mono (𝒢.le j)
  have hDm : ∀ j, StronglyMeasurable (D j) := fun j => (hD j).mono (𝒢.le j)
  -- measurability of partial sums w.r.t. 𝒢 K
  have hSm : ∀ K, StronglyMeasurable[𝒢 K]
      (fun ω => ∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) := by
    intro K
    refine Finset.stronglyMeasurable_fun_sum _ fun l hl => ?_
    have hl' : l + 1 ≤ K := Finset.mem_range.mp hl
    exact ((hD l).mono (𝒢.mono (by omega))).mul
      (((hY (l+1)).mono (𝒢.mono hl')).sub ((hY l).mono (𝒢.mono (by omega))))
  have hSb : ∀ K, Bdd (fun ω => ∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) := fun K =>
    Bdd.sum _ fun l _ => (hDb l).mul ((hYb (l+1)).sub (hYb l))
  induction K with
  | zero => simp
  | succ K ih =>
    simp only [Finset.sum_range_succ]
    have hexp : (fun ω => (∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω) +
        D K ω * (Y (K + 1) ω - Y K ω)) ^ 2) = fun ω =>
        ((∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) ^ 2 +
          (2 * ((∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) * D K ω) *
            (Y (K + 1) ω - Y K ω))) + (D K ω) ^ 2 * (Y (K + 1) ω - Y K ω) ^ 2 := by
      funext ω; ring
    have hW : StronglyMeasurable[𝒢 K]
        (fun ω => 2 * ((∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) * D K ω)) :=
      stronglyMeasurable_const.mul ((hSm K).mul (hD K))
    have hWb : Bdd (fun ω => 2 * ((∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) * D K ω)) :=
      (Bdd.const 2).mul ((hSb K).mul (hDb K))
    have i1 : Integrable (fun ω => (∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) ^ 2) P := by
      have := (hSb K).mul (hSb K)
      refine (this.integrable ?_).congr (ae_of_all _ fun ω => by ring)
      exact ((hSm K).mono (𝒢.le K)).aestronglyMeasurable.mul
        ((hSm K).mono (𝒢.le K)).aestronglyMeasurable
    have i2 : Integrable (fun ω =>
        2 * ((∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) * D K ω) *
            (Y (K + 1) ω - Y K ω)) P :=
      (hWb.mul ((hYb (K+1)).sub (hYb K))).integrable
        ((hW.mono (𝒢.le K)).mul ((hYm (K+1)).sub (hYm K))).aestronglyMeasurable
    have i3 : Integrable (fun ω => (D K ω) ^ 2 * (Y (K + 1) ω - Y K ω) ^ 2) P := by
      have := ((hDb K).mul (hDb K)).mul (((hYb (K+1)).sub (hYb K)).mul ((hYb (K+1)).sub (hYb K)))
      refine (this.integrable ?_).congr (ae_of_all _ fun ω => by ring)
      exact (((hDm K).mul (hDm K)).mul
        (((hYm (K+1)).sub (hYm K)).mul ((hYm (K+1)).sub (hYm K)))).aestronglyMeasurable
    have i4 : Integrable (fun ω => ∑ l ∈ range K, (D l ω) ^ 2 * (Y (l + 1) ω - Y l ω) ^ 2) P := by
      refine integrable_finsetSum _ fun l _ => ?_
      have := ((hDb l).mul (hDb l)).mul (((hYb (l+1)).sub (hYb l)).mul ((hYb (l+1)).sub (hYb l)))
      refine (this.integrable ?_).congr (ae_of_all _ fun ω => by ring)
      exact (((hDm l).mul (hDm l)).mul
        (((hYm (l+1)).sub (hYm l)).mul ((hYm (l+1)).sub (hYm l)))).aestronglyMeasurable
    have i12 : Integrable (fun ω => (∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) ^ 2 +
        2 * ((∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) * D K ω) *
            (Y (K + 1) ω - Y K ω)) P := i1.add i2
    rw [hexp, integral_add i12 i3, integral_add i1 i2, hO K _ hW hWb, ih,
      integral_add i4 i3]
    simp


/-- Discrete isometry for martingale transforms on an index window `[a, b)`. -/
theorem OrthoIncr.integral_sq_transform_Ico {Y : ℕ → Ω → ℝ} (hO : OrthoIncr P 𝒢 Y)
    (hY : StronglyAdapted 𝒢 Y) (hYb : ∀ l, Bdd (Y l))
    {D : ℕ → Ω → ℝ} (a : ℕ) (hD : ∀ l, a ≤ l → StronglyMeasurable[𝒢 l] (D l))
    (hDb : ∀ l, Bdd (D l)) (b : ℕ) (hab : a ≤ b) :
    ∫ ω, (∑ l ∈ Ico a b, D l ω * (Y (l + 1) ω - Y l ω)) ^ 2 ∂P =
      ∫ ω, ∑ l ∈ Ico a b, (D l ω) ^ 2 * (Y (l + 1) ω - Y l ω) ^ 2 ∂P := by
  have hYm : ∀ j, StronglyMeasurable (Y j) := fun j => (hY j).mono (𝒢.le j)
  have hDm : ∀ j, a ≤ j → StronglyMeasurable (D j) := fun j hj => (hD j hj).mono (𝒢.le j)
  have hSm : ∀ K, a ≤ K → StronglyMeasurable[𝒢 K]
      (fun ω => ∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω)) := by
    intro K _
    refine Finset.stronglyMeasurable_fun_sum _ fun l hl => ?_
    have hl' := Finset.mem_Ico.mp hl
    exact ((hD l hl'.1).mono (𝒢.mono (by omega))).mul
      (((hY (l+1)).mono (𝒢.mono (by omega))).sub ((hY l).mono (𝒢.mono (by omega))))
  have hSb : ∀ K, Bdd (fun ω => ∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω)) := fun K =>
    Bdd.sum _ fun l _ => (hDb l).mul ((hYb (l+1)).sub (hYb l))
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ K hK ih =>
    simp only [Finset.sum_Ico_succ_top hK]
    have hexp : (fun ω => (∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω) +
        D K ω * (Y (K + 1) ω - Y K ω)) ^ 2) = fun ω =>
        ((∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω)) ^ 2 +
          (2 * ((∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω)) * D K ω) *
            (Y (K + 1) ω - Y K ω))) + (D K ω) ^ 2 * (Y (K + 1) ω - Y K ω) ^ 2 := by
      funext ω; ring
    have hW : StronglyMeasurable[𝒢 K]
        (fun ω => 2 * ((∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω)) * D K ω)) :=
      stronglyMeasurable_const.mul ((hSm K hK).mul (hD K hK))
    have hWb : Bdd (fun ω => 2 * ((∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω)) * D K ω)) :=
      (Bdd.const 2).mul ((hSb K).mul (hDb K))
    have i1 : Integrable (fun ω => (∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω)) ^ 2) P := by
      have := (hSb K).mul (hSb K)
      refine (this.integrable ?_).congr (ae_of_all _ fun ω => by ring)
      exact ((hSm K hK).mono (𝒢.le K)).aestronglyMeasurable.mul
        ((hSm K hK).mono (𝒢.le K)).aestronglyMeasurable
    have i2 : Integrable (fun ω =>
        2 * ((∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω)) * D K ω) *
            (Y (K + 1) ω - Y K ω)) P :=
      (hWb.mul ((hYb (K+1)).sub (hYb K))).integrable
        ((hW.mono (𝒢.le K)).mul ((hYm (K+1)).sub (hYm K))).aestronglyMeasurable
    have i3 : Integrable (fun ω => (D K ω) ^ 2 * (Y (K + 1) ω - Y K ω) ^ 2) P := by
      have := ((hDb K).mul (hDb K)).mul (((hYb (K+1)).sub (hYb K)).mul ((hYb (K+1)).sub (hYb K)))
      refine (this.integrable ?_).congr (ae_of_all _ fun ω => by ring)
      exact (((hDm K hK).mul (hDm K hK)).mul
        (((hYm (K+1)).sub (hYm K)).mul ((hYm (K+1)).sub (hYm K)))).aestronglyMeasurable
    have i4 : Integrable (fun ω => ∑ l ∈ Ico a K, (D l ω) ^ 2 * (Y (l + 1) ω - Y l ω) ^ 2) P := by
      refine integrable_finsetSum _ fun l hl => ?_
      have hl' := (Finset.mem_Ico.mp hl).1
      have := ((hDb l).mul (hDb l)).mul (((hYb (l+1)).sub (hYb l)).mul ((hYb (l+1)).sub (hYb l)))
      refine (this.integrable ?_).congr (ae_of_all _ fun ω => by ring)
      exact (((hDm l hl').mul (hDm l hl')).mul
        (((hYm (l+1)).sub (hYm l)).mul ((hYm (l+1)).sub (hYm l)))).aestronglyMeasurable
    have i12 : Integrable (fun ω => (∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω)) ^ 2 +
        2 * ((∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω)) * D K ω) *
            (Y (K + 1) ω - Y K ω)) P := i1.add i2
    rw [hexp, integral_add i12 i3, integral_add i1 i2, hO K _ hW hWb, ih,
      integral_add i4 i3]
    simp

lemma sq_sum_eq_Ico (a : ℕ → ℝ) (K : ℕ) :
    (∑ l ∈ range K, a l) ^ 2 =
      ∑ l ∈ range K, (a l ^ 2 + 2 * (a l * ∑ j ∈ Ico (l + 1) K, a j)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h1 : ∑ l ∈ range (K + 1), (a l ^ 2 + 2 * (a l * ∑ j ∈ Ico (l + 1) (K + 1), a j)) =
        ∑ l ∈ range K, (a l ^ 2 + 2 * (a l * ∑ j ∈ Ico (l + 1) K, a j)) +
          ∑ l ∈ range K, 2 * a l * a K + a K ^ 2 := by
      rw [Finset.sum_range_succ]
      have : ∀ l ∈ range K, a l ^ 2 + 2 * (a l * ∑ j ∈ Ico (l + 1) (K + 1), a j) =
          (a l ^ 2 + 2 * (a l * ∑ j ∈ Ico (l + 1) K, a j)) + 2 * a l * a K := by
        intro l hl
        have hl' := Finset.mem_range.mp hl
        rw [Finset.sum_Ico_succ_top (by omega)]; ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.Ico_self, Finset.sum_empty]
      ring
    have h2 : ∑ l ∈ range K, 2 * a l * a K = 2 * (∑ l ∈ range K, a l) * a K := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [h1, h2, ← ih, Finset.sum_range_succ]; ring

lemma sum_Ico_telescope (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Ico a b, (f (j + 1) - f j) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ K hK ih => rw [Finset.sum_Ico_succ_top hK, ih]; ring


lemma Bdd.integrable' {f : Ω → ℝ} (hf : Bdd f) (hm : StronglyMeasurable f) : Integrable f P :=
  hf.integrable hm.aestronglyMeasurable

lemma Bdd.congr' {f g : Ω → ℝ} (hf : Bdd f) (h : ∀ ω, f ω = g ω) : Bdd g := by
  obtain ⟨B, hB⟩ := hf; exact ⟨B, fun ω => (h ω) ▸ hB ω⟩

lemma Bdd.of_abs_le {f : Ω → ℝ} {C : ℝ} (h : ∀ ω, |f ω| ≤ C) : Bdd f := ⟨C, h⟩

/-- Fourth-moment bound for discrete quadratic variation of a bounded martingale. -/
theorem OrthoIncr.integral_sq_qv_le {Y : ℕ → Ω → ℝ} (hO : OrthoIncr P 𝒢 Y)
    (hY : StronglyAdapted 𝒢 Y) {C : ℝ} (hYC : ∀ l ω, |Y l ω| ≤ C) (K : ℕ) :
    ∫ ω, (∑ l ∈ range K, (Y (l + 1) ω - Y l ω) ^ 2) ^ 2 ∂P ≤
      12 * C ^ 2 * ∫ ω, (Y K ω - Y 0 ω) ^ 2 ∂P := by
  have hYb : ∀ l, Bdd (Y l) := fun l => ⟨C, hYC l⟩
  have hYm : ∀ j, StronglyMeasurable (Y j) := fun j => (hY j).mono (𝒢.le j)
  set d : ℕ → Ω → ℝ := fun l ω => Y (l + 1) ω - Y l ω with hd
  have hdb : ∀ l, Bdd (d l) := fun l => (hYb (l+1)).sub (hYb l)
  have hdm : ∀ l, StronglyMeasurable (d l) := fun l => (hYm (l+1)).sub (hYm l)
  have hdC : ∀ l ω, d l ω ^ 2 ≤ 4 * C ^ 2 := by
    intro l ω
    have h1 := hYC (l+1) ω; have h2 := hYC l ω
    have : |d l ω| ≤ 2 * C := by
      simp only [hd]; exact (abs_sub _ _).trans (by linarith)
    have h0 : 0 ≤ |d l ω| := abs_nonneg _
    nlinarith [sq_abs (d l ω)]
  have hdiffC : ∀ a b ω, (Y a ω - Y b ω) ^ 2 ≤ 4 * C ^ 2 := by
    intro a b ω
    have h1 := hYC a ω; have h2 := hYC b ω
    have : |Y a ω - Y b ω| ≤ 2 * C := (abs_sub _ _).trans (by linarith)
    have h0 : 0 ≤ |Y a ω - Y b ω| := abs_nonneg _
    nlinarith [sq_abs (Y a ω - Y b ω)]
  have hint2 : ∀ l, Integrable (fun ω => d l ω ^ 2) P := fun l =>
    (((hdb l).mul (hdb l)).integrable' ((hdm l).mul (hdm l))).congr
      (ae_of_all _ fun ω => by simp only; ring)
  -- step 1: pointwise expansion
  have hpt : ∀ ω, (∑ l ∈ range K, d l ω ^ 2) ^ 2 =
      ∑ l ∈ range K, (d l ω ^ 2 * d l ω ^ 2 + 2 * (d l ω ^ 2 * ∑ j ∈ Ico (l + 1) K, d j ω ^ 2)) := by
    intro ω; rw [sq_sum_eq_Ico]; congr 1; funext l; ring
  have hintSum : ∀ l, Integrable (fun ω => ∑ j ∈ Ico (l + 1) K, d j ω ^ 2) P := fun l =>
    integrable_finsetSum _ fun j _ => hint2 j
  have hbddSum : ∀ l, Bdd (fun ω => ∑ j ∈ Ico (l + 1) K, d j ω ^ 2) := fun l =>
    Bdd.sum _ fun j _ => (hdb j).mul (hdb j) |>.congr' (fun ω => by ring)
  have hsmSum : ∀ l, StronglyMeasurable (fun ω => ∑ j ∈ Ico (l + 1) K, d j ω ^ 2) := fun l =>
    Finset.stronglyMeasurable_fun_sum _ fun j _ => (hdm j).pow 2
  have hint4 : ∀ l, Integrable (fun ω => d l ω ^ 2 * d l ω ^ 2) P := fun l =>
    (((hdb l).mul (hdb l)).mul ((hdb l).mul (hdb l))).integrable'
      (((hdm l).mul (hdm l)).mul ((hdm l).mul (hdm l))) |>.congr (ae_of_all _ fun ω => by ring)
  have hintX : ∀ l, Integrable (fun ω => d l ω ^ 2 * ∑ j ∈ Ico (l + 1) K, d j ω ^ 2) P :=
    fun l => (((hdb l).mul (hdb l)).mul (hbddSum l)).integrable'
      (((hdm l).mul (hdm l)).mul (hsmSum l)) |>.congr (ae_of_all _ fun ω => by ring)
  -- step 3: cross terms
  have hcross : ∀ l ∈ range K, ∫ ω, d l ω ^ 2 * ∑ j ∈ Ico (l + 1) K, d j ω ^ 2 ∂P ≤
      ∫ ω, 4 * C ^ 2 * d l ω ^ 2 ∂P := by
    intro l hl
    have hlK : l + 1 ≤ K := Finset.mem_range.mp hl
    have hiso := hO.integral_sq_transform_Ico hY hYb (D := fun _ => d l) (l + 1)
      (fun j hj => by
        have : StronglyMeasurable[𝒢 (l+1)] (d l) :=
          (hY (l+1)).sub ((hY l).mono (𝒢.mono (Nat.le_succ l)))
        exact this.mono (𝒢.mono hj))
      (fun _ => hdb l) K hlK
    have e1 : ∀ ω, (∑ j ∈ Ico (l + 1) K, d l ω * (Y (j + 1) ω - Y j ω)) ^ 2 =
        d l ω ^ 2 * (Y K ω - Y (l + 1) ω) ^ 2 := by
      intro ω; rw [← Finset.mul_sum, sum_Ico_telescope (fun j => Y j ω) hlK]; ring
    have e2 : ∀ ω, ∑ j ∈ Ico (l + 1) K, d l ω ^ 2 * (Y (j + 1) ω - Y j ω) ^ 2 =
        d l ω ^ 2 * ∑ j ∈ Ico (l + 1) K, d j ω ^ 2 := by
      intro ω; rw [Finset.mul_sum]
    simp only [e1, e2] at hiso
    rw [← hiso]
    refine integral_mono ?_ ((hint2 l).const_mul _) fun ω => ?_
    · exact (((hdb l).mul (hdb l)).mul (((hYb K).sub (hYb (l+1))).mul
        ((hYb K).sub (hYb (l+1))))).integrable' (((hdm l).mul (hdm l)).mul
        (((hYm K).sub (hYm (l+1))).mul ((hYm K).sub (hYm (l+1))))) |>.congr
        (ae_of_all _ fun ω => by simp only; ring)
    · have := hdiffC K (l+1) ω
      have h0 : 0 ≤ d l ω ^ 2 := sq_nonneg _
      nlinarith
  have hfour : ∀ l, ∫ ω, d l ω ^ 2 * d l ω ^ 2 ∂P ≤ ∫ ω, 4 * C ^ 2 * d l ω ^ 2 ∂P := by
    intro l
    refine integral_mono (hint4 l) ((hint2 l).const_mul _) fun ω => ?_
    have := hdC l ω
    have h0 : 0 ≤ d l ω ^ 2 := sq_nonneg _
    nlinarith
  -- step 2 and 5
  have hisoOne := hO.integral_sq_transform hY hYb (D := fun _ _ => 1)
    (fun _ => stronglyMeasurable_const) (fun _ => Bdd.const 1) K
  simp only [one_mul, one_pow] at hisoOne
  have e : ∀ ω, ∑ x ∈ range K, (Y (x + 1) ω - Y x ω) = Y K ω - Y 0 ω := fun ω =>
    Finset.sum_range_sub (fun j => Y j ω) K
  simp only [e] at hisoOne
  show ∫ ω, (∑ l ∈ range K, d l ω ^ 2) ^ 2 ∂P ≤ 12 * C ^ 2 * ∫ ω, (Y K ω - Y 0 ω) ^ 2 ∂P
  rw [hisoOne, ← integral_const_mul]
  show _ ≤ ∫ ω, 12 * C ^ 2 * ∑ x ∈ range K, d x ω ^ 2 ∂P
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ fun l _ => (hint2 l).const_mul _]
  simp_rw [hpt]
  have hintX2 : ∀ l, Integrable (fun ω => 2 * (d l ω ^ 2 * ∑ j ∈ Ico (l + 1) K, d j ω ^ 2)) P :=
    fun l => (hintX l).const_mul 2
  have hint5 : ∀ l, Integrable (fun ω => d l ω ^ 2 * d l ω ^ 2 +
      2 * (d l ω ^ 2 * ∑ j ∈ Ico (l + 1) K, d j ω ^ 2)) P := fun l => (hint4 l).add (hintX2 l)
  rw [integral_finsetSum _ fun l _ => hint5 l]
  refine Finset.sum_le_sum fun l hl => ?_
  rw [integral_add (hint4 l) (hintX2 l), integral_const_mul, integral_const_mul]
  have h1 := hfour l
  have h2 := hcross l hl
  rw [integral_const_mul] at h1 h2
  linarith


/-- Weak-type Doob maximal inequality for bounded orthogonal-increment sequences. -/
theorem OrthoIncr.maximal_ineq {Y : ℕ → Ω → ℝ} (hO : OrthoIncr P 𝒢 Y)
    (hY : StronglyAdapted 𝒢 Y) (hYb : ∀ l, Bdd (Y l)) (K : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    ENNReal.ofReal (ε ^ 2) * P {ω | ∃ l ≤ K, ε ≤ |Y l ω - Y 0 ω|} ≤
      ENNReal.ofReal (∫ ω, (Y K ω - Y 0 ω) ^ 2 ∂P) := by
  have hYm : ∀ j, StronglyMeasurable (Y j) := fun j => (hY j).mono (𝒢.le j)
  set f : ℕ → Ω → ℝ := fun l ω => (Y l ω - Y 0 ω) ^ 2 with hf
  have hfa : StronglyAdapted 𝒢 f := fun l =>
    ((hY l).sub ((hY 0).mono (𝒢.mono (Nat.zero_le l)))).pow 2
  have hfb : ∀ l, Bdd (f l) := fun l =>
    (((hYb l).sub (hYb 0)).mul ((hYb l).sub (hYb 0))).congr' (fun ω => by simp only [hf]; ring)
  have hfi : ∀ l, Integrable (f l) P := fun l => (hfb l).integrable' ((hfa l).mono (𝒢.le l))
  have hsub : Submartingale f 𝒢 P := by
    refine submartingale_of_setIntegral_le_succ hfa hfi fun l s hs => ?_
    have hsm : MeasurableSet s := 𝒢.le l s hs
    set W : Ω → ℝ := s.indicator (fun ω => 2 * (Y l ω - Y 0 ω)) with hW
    have hWm : StronglyMeasurable[𝒢 l] W :=
      (stronglyMeasurable_const.mul ((hY l).sub ((hY 0).mono (𝒢.mono (Nat.zero_le l))))).indicator hs
    have hWb : Bdd W := by
      obtain ⟨B, hB⟩ := (Bdd.const 2).mul ((hYb l).sub (hYb 0))
      refine ⟨max B 0, fun ω => ?_⟩
      simp only [hW, Set.indicator]
      split_ifs
      · exact (hB ω).trans (le_max_left _ _)
      · simp
    have h0 := hO l W hWm hWb
    have hd2 : Integrable (fun ω => (Y (l+1) ω - Y l ω) ^ 2) P :=
      ((((hYb (l+1)).sub (hYb l)).mul ((hYb (l+1)).sub (hYb l))).integrable'
        (((hYm (l+1)).sub (hYm l)).mul ((hYm (l+1)).sub (hYm l)))).congr
        (ae_of_all _ fun ω => by simp only; ring)
    have hWi : Integrable (fun ω => W ω * (Y (l + 1) ω - Y l ω)) P :=
      (hWb.mul ((hYb (l+1)).sub (hYb l))).integrable'
        ((hWm.mono (𝒢.le l)).mul ((hYm (l+1)).sub (hYm l)))
    have key : ∀ ω, s.indicator (f (l + 1)) ω = s.indicator (f l) ω +
        s.indicator (fun ω => (Y (l+1) ω - Y l ω) ^ 2) ω + W ω * (Y (l + 1) ω - Y l ω) := by
      intro ω
      simp only [hW, hf, Set.indicator]
      split_ifs <;> ring
    rw [← integral_indicator hsm, ← integral_indicator hsm]
    have hA : Integrable (fun ω => s.indicator (f l) ω) P := (hfi l).indicator hsm
    have hB : Integrable (fun ω => s.indicator (fun ω => (Y (l+1) ω - Y l ω) ^ 2) ω) P :=
      hd2.indicator hsm
    have hAB : Integrable (fun ω => s.indicator (f l) ω +
        s.indicator (fun ω => (Y (l+1) ω - Y l ω) ^ 2) ω) P := hA.add hB
    rw [integral_congr_ae (ae_of_all _ key), integral_add hAB hWi, integral_add hA hB, h0]
    have : 0 ≤ ∫ ω, s.indicator (fun ω => (Y (l+1) ω - Y l ω) ^ 2) ω ∂P :=
      integral_nonneg fun ω => Set.indicator_nonneg (fun ω _ => sq_nonneg _) ω
    linarith
  have hnn : 0 ≤ f := fun l ω => sq_nonneg _
  have hmax := MeasureTheory.maximal_ineq hsub hnn (ε := (ε ^ 2).toNNReal) K
  have hsubset : {ω | ∃ l ≤ K, ε ≤ |Y l ω - Y 0 ω|} ⊆
      {ω | (((ε ^ 2).toNNReal : ℝ≥0) : ℝ) ≤
        (range (K + 1)).sup' nonempty_range_add_one fun k => f k ω} := by
    intro ω ⟨l, hl, hle⟩
    simp only [Set.mem_ofPred_eq]
    have hlm : l ∈ range (K + 1) := Finset.mem_range.mpr (by omega)
    refine le_trans ?_ (Finset.le_sup' (fun k => f k ω) hlm)
    simp only [hf]
    rw [Real.coe_toNNReal _ (sq_nonneg ε)]
    have := sq_abs (Y l ω - Y 0 ω)
    nlinarith
  calc ENNReal.ofReal (ε ^ 2) * P {ω | ∃ l ≤ K, ε ≤ |Y l ω - Y 0 ω|}
      ≤ ((ε ^ 2).toNNReal : ℝ≥0∞) * P {ω | (((ε ^ 2).toNNReal : ℝ≥0) : ℝ) ≤
        (range (K + 1)).sup' nonempty_range_add_one fun k => f k ω} := by
        rw [ENNReal.ofReal]; gcongr
    _ ≤ _ := hmax
    _ ≤ ENNReal.ofReal (∫ ω, (Y K ω - Y 0 ω) ^ 2 ∂P) := by
        exact ENNReal.ofReal_le_ofReal (setIntegral_le_integral (hfi K) (ae_of_all _ fun ω => hnn K ω))

end EthierKurtz.ItoAux


open MeasureTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Refinement of a step sum by an integer factor. -/
lemma sum_refine (a : ℕ → ℝ) (Y : ℕ → ℝ) (n L : ℕ) (hL : 0 < L) :
    ∑ k ∈ range n, a k * (Y ((k + 1) * L) - Y (k * L)) =
      ∑ l ∈ range (n * L), a (l / L) * (Y (l + 1) - Y l) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show (n + 1) * L = n * L + L by ring,
      ← Finset.sum_range_add_sum_Ico _ (by omega : n * L ≤ n * L + L)]
    congr 1
    have : ∀ l ∈ Ico (n * L) (n * L + L), a (l / L) * (Y (l + 1) - Y l) =
        a n * (Y (l + 1) - Y l) := by
      intro l hl
      have hl' := Finset.mem_Ico.mp hl
      have : l / L = n := Nat.div_eq_of_lt_le (by linarith [hl'.1]) (by linarith [hl'.2])
      rw [this]
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, sum_Ico_telescope _ (by omega)]

/-- Uniform partition step sum `∑_{k<n} H(ks/n) (N((k+1)s/n) - N(ks/n))`. -/
noncomputable def uSum (H N : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range n, H (k * s / n) ω * (N ((k + 1) * s / n) ω - N (k * s / n) ω)

/-- Martingale increments are orthogonal to bounded past-measurable weights. -/
lemma Martingale.integral_mul_sub_eq_zero {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 m0} {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N ℱ P) {a b : ℝ≥0}
    (hab : a ≤ b) {W : Ω → ℝ} (hW : StronglyMeasurable[ℱ a] W) (hWb : Bdd W) :
    ∫ ω, W ω * (N b ω - N a ω) ∂P = 0 := by
  obtain ⟨B, hB⟩ := hWb
  have hWi : ∀ c, Integrable (fun ω => W ω * N c ω) P := fun c =>
    (hN.integrable c).bdd_mul (hW.mono (ℱ.le a)).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hB ω)
  have h1 : ∫ ω, W ω * N b ω ∂P = ∫ ω, W ω * N a ω ∂P := by
    rw [← integral_condExp (ℱ.le a) (f := fun ω => W ω * N b ω)]
    refine integral_congr_ae ?_
    have := condExp_mul_of_stronglyMeasurable_left (m := ℱ a) (μ := P) hW (hWi b)
      (hN.integrable b)
    filter_upwards [this, hN.condExp_ae_eq hab] with ω h1 h2
    simp only [Pi.mul_apply] at h1
    change P[W * N b | ℱ a] ω = _
    rw [h1, h2]
  simp_rw [mul_sub]
  rw [integral_sub (hWi b) (hWi a), h1, sub_self]


/-- The discrete filtration sampled along a monotone sequence of times. -/
def gridFiltration (ℱ : Filtration ℝ≥0 m0) (g : ℕ → ℝ≥0) (hg : Monotone g) : Filtration ℕ m0 :=
  ⟨fun l => ℱ (g l), fun _ _ h => ℱ.mono (hg h), fun l => ℱ.le (g l)⟩

lemma gridFiltration_apply (ℱ : Filtration ℝ≥0 m0) (g : ℕ → ℝ≥0) (hg : Monotone g) (l : ℕ) :
    gridFiltration ℱ g hg l = ℱ (g l) := rfl

lemma monotone_grid (s : ℝ≥0) (K : ℕ) : Monotone (fun l : ℕ => (l : ℝ≥0) * s / K) := by
  intro i j h
  simp only
  gcongr

variable {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m0}

lemma mart_orthoIncr_grid {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N ℱ P)
    (g : ℕ → ℝ≥0) (hg : Monotone g) :
    OrthoIncr P (gridFiltration ℱ g hg) (fun l => N (g l)) := by
  intro l W hW hWb
  exact Martingale.integral_mul_sub_eq_zero hN (hg (Nat.le_succ l)) hW hWb

lemma mart_stronglyAdapted_grid {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N ℱ P)
    (g : ℕ → ℝ≥0) (hg : Monotone g) :
    StronglyAdapted (gridFiltration ℱ g hg) (fun l => N (g l)) := fun l =>
  hN.stronglyAdapted (g l)

lemma grid_coarse_eq (s : ℝ≥0) (n L k : ℕ) (hn : 0 < n) (hL : 0 < L) :
    ((k * L : ℕ) : ℝ≥0) * s / ((n * L : ℕ) : ℝ≥0) = (k : ℝ≥0) * s / n := by
  push_cast
  have hL' : (L : ℝ≥0) ≠ 0 := by exact_mod_cast hL.ne'
  rw [mul_comm (k : ℝ≥0) (L : ℝ≥0), mul_assoc, mul_comm (n : ℝ≥0) (L : ℝ≥0),
    mul_div_mul_left _ _ hL']

/-- Core refinement estimate: refining a uniform partition by the factor `L` changes the
Itô sum by an `L²` amount controlled by the oscillation `δ` of the integrand. -/
theorem uSum_refine_sq_le {N H : ℝ≥0 → Ω → ℝ} (hN : Martingale N ℱ P) {C : ℝ}
    (hNC : ∀ t ω, |N t ω| ≤ C) (hH : StronglyAdapted ℱ H) (hHC : ∀ t ω, |H t ω| ≤ C)
    (s : ℝ≥0) (n L : ℕ) (hn : 0 < n) (hL : 0 < L) (δ : Ω → ℝ) (hδm : StronglyMeasurable δ)
    (hδb : Bdd δ)
    (hδ : ∀ l < n * L, ∀ ω, |H ((l : ℝ≥0) * s / ((n * L : ℕ) : ℝ≥0)) ω -
      H (((l / L : ℕ) : ℝ≥0) * s / n) ω| ≤ δ ω) {lam : ℝ} (hlam : 0 < lam) :
    ∫ ω, (uSum H N s (n * L) ω - uSum H N s n ω) ^ 2 ∂P ≤
      lam / 2 * ∫ ω, δ ω ^ 4 ∂P + 24 * C ^ 4 / lam := by
  set K := n * L with hK
  set g : ℕ → ℝ≥0 := fun l => (l : ℝ≥0) * s / (K : ℝ≥0) with hg
  have hgm : Monotone g := monotone_grid s K
  set 𝒢 := gridFiltration ℱ g hgm
  set Y : ℕ → Ω → ℝ := fun l => N (g l) with hY
  have hO : OrthoIncr P 𝒢 Y := mart_orthoIncr_grid hN g hgm
  have hYa : StronglyAdapted 𝒢 Y := mart_stronglyAdapted_grid hN g hgm
  have hYb : ∀ l, Bdd (Y l) := fun l => ⟨C, fun ω => hNC _ ω⟩
  set D : ℕ → Ω → ℝ := fun l ω => H (g l) ω - H (((l / L : ℕ) : ℝ≥0) * s / n) ω with hD
  have hcoarse : ∀ l, ((l / L : ℕ) : ℝ≥0) * s / n ≤ g l := by
    intro l
    rw [← grid_coarse_eq s n L (l / L) hn hL]
    exact hgm (Nat.div_mul_le_self l L)
  have hDa : StronglyAdapted 𝒢 D := fun l =>
    (hH (g l)).sub ((hH _).mono (ℱ.mono (hcoarse l)))
  have hDb : ∀ l, Bdd (D l) := fun l => ⟨C + C, fun ω =>
    (abs_sub _ _).trans (add_le_add (hHC _ ω) (hHC _ ω))⟩
  -- express the difference as a martingale transform
  have hdiff : ∀ ω, uSum H N s K ω - uSum H N s n ω =
      ∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω) := by
    intro ω
    have h1 : uSum H N s n ω = ∑ k ∈ range n, H ((k : ℝ≥0) * s / n) ω *
        (Y ((k + 1) * L) ω - Y (k * L) ω) := by
      unfold uSum
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hY, hg]
      rw [grid_coarse_eq s n L (k + 1) hn hL, grid_coarse_eq s n L k hn hL]
      push_cast; ring_nf
    rw [h1, sum_refine (fun k => H ((k : ℝ≥0) * s / n) ω) (fun l => Y l ω) n L hL]
    unfold uSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hD, hY, hg]
    push_cast
    ring
  have hiso := hO.integral_sq_transform hYa hYb hDa hDb K
  simp only [← hdiff] at hiso
  rw [hiso]
  -- pointwise AM-GM bound
  set V : Ω → ℝ := fun ω => ∑ l ∈ range K, (Y (l + 1) ω - Y l ω) ^ 2 with hV
  have hYm : ∀ j, StronglyMeasurable (Y j) := fun j => (hYa j).mono (𝒢.le j)
  have hVm : StronglyMeasurable V :=
    Finset.stronglyMeasurable_fun_sum _ fun l _ => ((hYm (l+1)).sub (hYm l)).pow 2
  have hVb : Bdd V := Bdd.sum _ fun l _ =>
    (((hYb (l+1)).sub (hYb l)).mul ((hYb (l+1)).sub (hYb l))).congr' (fun ω => by ring)
  have hpt : ∀ ω, ∑ l ∈ range K, D l ω ^ 2 * (Y (l + 1) ω - Y l ω) ^ 2 ≤
      lam / 2 * δ ω ^ 4 + 1 / (2 * lam) * V ω ^ 2 := by
    intro ω
    have h1 : ∑ l ∈ range K, D l ω ^ 2 * (Y (l + 1) ω - Y l ω) ^ 2 ≤ δ ω ^ 2 * V ω := by
      rw [hV, Finset.mul_sum]
      refine Finset.sum_le_sum fun l hl => ?_
      have hl' := Finset.mem_range.mp hl
      have := hδ l hl' ω
      have h2 : D l ω ^ 2 ≤ δ ω ^ 2 := by
        have h0 : 0 ≤ |D l ω| := abs_nonneg _
        rw [← sq_abs (D l ω)]
        exact pow_le_pow_left₀ h0 this 2
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    have h3 : δ ω ^ 2 * V ω ≤ lam / 2 * δ ω ^ 4 + 1 / (2 * lam) * V ω ^ 2 := by
      have key : 2 * lam * (δ ω ^ 2 * V ω) ≤
          2 * lam * (lam / 2 * δ ω ^ 4 + 1 / (2 * lam) * V ω ^ 2) := by
        have e : 2 * lam * (lam / 2 * δ ω ^ 4 + 1 / (2 * lam) * V ω ^ 2) =
            lam ^ 2 * δ ω ^ 4 + V ω ^ 2 := by field_simp
        rw [e]; nlinarith [sq_nonneg (lam * δ ω ^ 2 - V ω)]
      exact le_of_mul_le_mul_left key (by positivity)
    linarith
  have hint1 : Integrable (fun ω => ∑ l ∈ range K, D l ω ^ 2 * (Y (l + 1) ω - Y l ω) ^ 2) P := by
    refine integrable_finsetSum _ fun l _ => ?_
    exact (((hDb l).mul (hDb l)).mul (((hYb (l+1)).sub (hYb l)).mul ((hYb (l+1)).sub (hYb l)))
      ).integrable' ((((hDa l).mono (𝒢.le l)).mul ((hDa l).mono (𝒢.le l))).mul
        (((hYm (l+1)).sub (hYm l)).mul ((hYm (l+1)).sub (hYm l)))) |>.congr
        (ae_of_all _ fun ω => by ring)
  have hint4 : Integrable (fun ω => δ ω ^ 4) P :=
    ((hδb.mul hδb).mul (hδb.mul hδb)).integrable' ((hδm.mul hδm).mul (hδm.mul hδm)) |>.congr
      (ae_of_all _ fun ω => by ring)
  have hintV : Integrable (fun ω => V ω ^ 2) P :=
    (hVb.mul hVb).integrable' (hVm.mul hVm) |>.congr (ae_of_all _ fun ω => by ring)
  have hV2 : ∫ ω, V ω ^ 2 ∂P ≤ 48 * C ^ 4 := by
    have h := hO.integral_sq_qv_le hYa (fun l ω => hNC _ ω) K
    have h2 : ∫ ω, (Y K ω - Y 0 ω) ^ 2 ∂P ≤ 4 * C ^ 2 := by
      have : ∀ ω, (Y K ω - Y 0 ω) ^ 2 ≤ 4 * C ^ 2 := by
        intro ω
        have h1 := hNC (g K) ω; have h2 := hNC (g 0) ω
        have : |Y K ω - Y 0 ω| ≤ 2 * C := (abs_sub _ _).trans (by simp only [hY]; linarith)
        nlinarith [sq_abs (Y K ω - Y 0 ω), abs_nonneg (Y K ω - Y 0 ω)]
      calc ∫ ω, (Y K ω - Y 0 ω) ^ 2 ∂P ≤ ∫ ω, 4 * C ^ 2 ∂P :=
            integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _)
              (integrable_const _) (ae_of_all _ this)
        _ = 4 * C ^ 2 := by simp
    calc ∫ ω, V ω ^ 2 ∂P ≤ 12 * C ^ 2 * ∫ ω, (Y K ω - Y 0 ω) ^ 2 ∂P := h
      _ ≤ 12 * C ^ 2 * (4 * C ^ 2) := by gcongr
      _ = 48 * C ^ 4 := by ring
  calc ∫ ω, ∑ l ∈ range K, D l ω ^ 2 * (Y (l + 1) ω - Y l ω) ^ 2 ∂P
      ≤ ∫ ω, (lam / 2 * δ ω ^ 4 + 1 / (2 * lam) * V ω ^ 2) ∂P :=
        integral_mono hint1 ((hint4.const_mul _).add (hintV.const_mul _)) hpt
    _ = lam / 2 * ∫ ω, δ ω ^ 4 ∂P + 1 / (2 * lam) * ∫ ω, V ω ^ 2 ∂P := by
        rw [integral_add (hint4.const_mul _) (hintV.const_mul _), integral_const_mul,
          integral_const_mul]
    _ ≤ lam / 2 * ∫ ω, δ ω ^ 4 ∂P + 1 / (2 * lam) * (48 * C ^ 4) := by
        gcongr
    _ = lam / 2 * ∫ ω, δ ω ^ 4 ∂P + 24 * C ^ 4 / lam := by
        field_simp; ring


/-- Uniform continuity of a continuous path on `[0, T]`. -/
lemma exists_uc {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u v : ℝ≥0, u ≤ T → v ≤ T → dist u v < δ → |f u - f v| ≤ ε := by
  have huc := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).uniformContinuousOn_of_continuous
    hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, h⟩ := huc ε hε
  refine ⟨δ, hδ, fun u v hu hv huv => ?_⟩
  have := h u ⟨zero_le, hu⟩ v ⟨zero_le, hv⟩ huv
  rw [Real.dist_eq] at this
  exact this.le

/-- Uniform dominated convergence over an arbitrary index family. -/
lemma udct {ι : Type*} (F : ℕ → ι → Ω → ℝ) (hFm : ∀ n i, StronglyMeasurable (F n i)) (B : ℝ)
    (hFb : ∀ n i ω, |F n i ω| ≤ B)
    (hF0 : ∀ ω, ∀ ε > 0, ∃ n0, ∀ n ≥ n0, ∀ i, |F n i ω| ≤ ε) :
    ∀ η > 0, ∃ n0, ∀ n ≥ n0, ∀ i, ∫ ω, |F n i ω| ∂P ≤ η := by
  intro η hη
  by_contra hcon
  push Not at hcon
  choose nj hnj ij hij using hcon
  set G : ℕ → Ω → ℝ := fun j ω => ‖F (nj j) (ij j) ω‖ with hG
  have hlim : ∀ ω, Tendsto (fun j => G j ω) atTop (𝓝 0) := by
    intro ω
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n0, hn0⟩ := hF0 ω (ε / 2) (by positivity)
    refine ⟨n0, fun j hj => ?_⟩
    have := hn0 (nj j) ((hnj j).trans' hj) (ij j)
    simp only [hG, Real.dist_eq, sub_zero, Real.norm_eq_abs, abs_abs]
    linarith
  have hT := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => B)
    (fun j => (hFm (nj j) (ij j)).norm.aestronglyMeasurable) (integrable_const B)
    (fun j => ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hFb (nj j) (ij j) ω)
    (ae_of_all _ hlim)
  simp only [integral_zero, Real.norm_eq_abs] at hT
  have := (hT.eventually (gt_mem_nhds hη)).exists
  obtain ⟨j, hj⟩ := this
  exact absurd (hij j) (not_lt.mpr hj.le)


lemma grid_dist (s : ℝ≥0) (n L l : ℕ) (hn : 0 < n) (hL : 0 < L) :
    dist ((l : ℝ≥0) * s / ((n * L : ℕ) : ℝ≥0)) (((l / L : ℕ) : ℝ≥0) * s / n) ≤ s / n := by
  rw [NNReal.dist_eq]
  have h1 : ((l / L : ℕ) : ℝ) * L ≤ l := by exact_mod_cast Nat.div_mul_le_self l L
  have h2 : (l : ℝ) < ((l / L : ℕ) + 1 : ℝ) * L := by
    have := Nat.lt_div_mul_add (a := l) hL
    exact_mod_cast (by linarith [this] : l < (l / L + 1) * L)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hs : (0 : ℝ) ≤ s := s.2
  push_cast
  set a : ℝ := ((l / L : ℕ) : ℝ)
  have e : (l : ℝ) * s / (n * L) - a * s / n = ((l : ℝ) - a * L) * s / (n * L) := by
    field_simp
  rw [e, abs_of_nonneg (by apply div_nonneg; apply mul_nonneg; linarith; exact hs; positivity)]
  rw [div_le_div_iff₀ (by positivity) hn']
  have : ((l : ℝ) - a * L) * s ≤ L * s := by
    apply mul_le_mul_of_nonneg_right _ hs; nlinarith
  nlinarith

lemma uSum_stronglyMeasurable {H N : ℝ≥0 → Ω → ℝ} (hH : ∀ t, StronglyMeasurable (H t))
    (hN : ∀ t, StronglyMeasurable (N t)) (s : ℝ≥0) (n : ℕ) :
    StronglyMeasurable (uSum H N s n) := by
  unfold uSum
  exact Finset.stronglyMeasurable_fun_sum _ fun k _ => (hH _).mul ((hN _).sub (hN _))

lemma uSum_bdd {H N : ℝ≥0 → Ω → ℝ} {C : ℝ} (hHC : ∀ t ω, |H t ω| ≤ C)
    (hNC : ∀ t ω, |N t ω| ≤ C) (s : ℝ≥0) (n : ℕ) : Bdd (uSum H N s n) := by
  unfold uSum
  exact Bdd.sum _ fun k _ => Bdd.mul (show Bdd (H _) from ⟨C, hHC _⟩)
    (Bdd.sub (show Bdd (N _) from ⟨C, hNC _⟩) (show Bdd (N _) from ⟨C, hNC _⟩))

/-- Uniform `L²`-Cauchy property of uniform-partition Itô sums on `[0, T]`. -/
theorem uSum_refine_small {N H : ℝ≥0 → Ω → ℝ} (hN : Martingale N ℱ P) {C : ℝ}
    (hNC : ∀ t ω, |N t ω| ≤ C) (hH : StronglyAdapted ℱ H) (hHC : ∀ t ω, |H t ω| ≤ C)
    (hHc : ∀ ω, Continuous (fun t => H t ω)) (T : ℝ≥0) :
    ∀ η > 0, ∃ n0, ∀ n ≥ n0, ∀ L, 0 < L → ∀ s ≤ T,
      ∫ ω, (uSum H N s (n * L) ω - uSum H N s n ω) ^ 2 ∂P ≤ η := by
  intro η hη
  have hHm : ∀ t, StronglyMeasurable (H t) := fun t => (hH t).mono (ℱ.le t)
  -- oscillation function
  let ι := {p : ℝ≥0 × ℕ // p.1 ≤ T ∧ 0 < p.2}
  let osc : ℕ → ι → ℕ → Ω → ℝ := fun n i l ω =>
    |H ((l : ℝ≥0) * i.1.1 / ((n * i.1.2 : ℕ) : ℝ≥0)) ω - H (((l / i.1.2 : ℕ) : ℝ≥0) * i.1.1 / n) ω|
  let δ : ℕ → ι → Ω → ℝ := fun n i ω =>
    (range (n * i.1.2 + 1)).sup' nonempty_range_add_one (fun l => osc n i l ω)
  have hδm : ∀ n i, StronglyMeasurable (δ n i) := by
    intro n i
    refine Measurable.stronglyMeasurable ?_
    exact Finset.measurable_range_sup'' fun k _ =>
      (((hHm _).sub (hHm _)).measurable).abs
  have hosc0 : ∀ n i l ω, 0 ≤ osc n i l ω := fun n i l ω => abs_nonneg _
  have hδ0' : ∀ n i ω, 0 ≤ δ n i ω := fun n i ω =>
    (hosc0 n i 0 ω).trans (Finset.le_sup' (fun l => osc n i l ω)
      (Finset.mem_range.mpr (Nat.succ_pos _)))
  have hδb : ∀ n i ω, |δ n i ω| ≤ 2 * C := by
    intro n i ω
    rw [abs_of_nonneg (hδ0' n i ω)]
    refine Finset.sup'_le _ _ fun l _ => ?_
    calc osc n i l ω ≤ |H ((l : ℝ≥0) * i.1.1 / ((n * i.1.2 : ℕ) : ℝ≥0)) ω| +
          |H (((l / i.1.2 : ℕ) : ℝ≥0) * i.1.1 / n) ω| := abs_sub _ _
      _ ≤ C + C := add_le_add (hHC _ ω) (hHC _ ω)
      _ = 2 * C := by ring
  have hδ0 : ∀ ω, ∀ ε > 0, ∃ n0, ∀ n ≥ n0, ∀ i, |δ n i ω| ≤ ε := by
    intro ω ε hε
    obtain ⟨r, hr, hrε⟩ := exists_uc (hHc ω) T hε
    obtain ⟨n0, hn0⟩ := exists_nat_gt ((T : ℝ) / r)
    refine ⟨n0 + 1, fun n hn i => ?_⟩
    have hn1 : 0 < n := by omega
    rw [abs_of_nonneg (hδ0' n i ω)]
    refine Finset.sup'_le _ _ fun l hl => ?_
    have hl' : l ≤ n * i.1.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    obtain ⟨⟨s, L⟩, hsT, hL⟩ := i
    simp only at hl' ⊢
    apply hrε
    · -- first point ≤ T
      calc (l : ℝ≥0) * s / ((n * L : ℕ) : ℝ≥0) ≤ ((n * L : ℕ) : ℝ≥0) * s / ((n * L : ℕ) : ℝ≥0) := by
            gcongr
        _ ≤ s := by
            rcases eq_or_ne ((n * L : ℕ) : ℝ≥0) 0 with h | h
            · simp [h]
            · rw [mul_div_assoc, mul_div_cancel₀ _ h]
        _ ≤ T := hsT
    · have hlL : l / L ≤ n := Nat.div_le_of_le_mul (by rw [mul_comm]; exact hl')
      calc ((l / L : ℕ) : ℝ≥0) * s / n ≤ (n : ℝ≥0) * s / n := by gcongr
        _ ≤ s := by
            have : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn1.ne'
            rw [mul_div_assoc, mul_div_cancel₀ _ this]
        _ ≤ T := hsT
    · refine (grid_dist s n L l hn1 hL).trans_lt ?_
      have hnr : (T : ℝ) / r < n := hn0.trans (by exact_mod_cast (by omega : n0 < n))
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
      have h1 := (div_lt_iff₀ hr).mp hnr
      have : (s : ℝ) ≤ T := hsT
      have key : (s : ℝ) / n < r := by rw [div_lt_iff₀ hn']; nlinarith
      exact_mod_cast key
  -- choose the AM-GM parameter
  by_cases hΩ : Nonempty Ω
  swap
  · refine ⟨0, fun n _ L _ s _ => ?_⟩
    have : IsEmpty Ω := not_nonempty_iff.mp hΩ
    simp [integral_of_isEmpty]; linarith
  obtain ⟨ω₀⟩ := hΩ
  have hC : 0 ≤ C := (abs_nonneg _).trans (hHC 0 ω₀)
  set lam : ℝ := 48 * C ^ 4 / η + 1 with hlam
  have hlam0 : 0 < lam := by positivity
  set η' : ℝ := η / (lam * (8 * C ^ 3 + 1)) with hη'
  have hη'0 : 0 < η' := by positivity
  obtain ⟨n0, hn0⟩ := udct (P := P) δ hδm (2 * C) hδb hδ0 η' hη'0
  refine ⟨n0 + 1, fun n hn L hL s hs => ?_⟩
  have hn1 : 0 < n := by omega
  let i : ι := ⟨(s, L), hs, hL⟩
  have hb := uSum_refine_sq_le hN hNC hH hHC s n L hn1 hL (δ n i) (hδm n i)
    ⟨2 * C, hδb n i⟩ (fun l hl ω => Finset.le_sup' (fun l => osc n i l ω)
      (Finset.mem_range.mpr (by show l < n * L + 1; omega))) hlam0
  have hint : ∫ ω, |δ n i ω| ∂P ≤ η' := hn0 n (by omega) i
  have h4 : ∫ ω, δ n i ω ^ 4 ∂P ≤ 8 * C ^ 3 * η' := by
    have hδint : Integrable (δ n i) P := (Bdd.of_abs_le (hδb n i)).integrable' (hδm n i)
    calc ∫ ω, δ n i ω ^ 4 ∂P ≤ ∫ ω, 8 * C ^ 3 * |δ n i ω| ∂P := by
          refine integral_mono ?_ (hδint.abs.const_mul _) fun ω => ?_
          · exact ((Bdd.of_abs_le (hδb n i)).mul (Bdd.of_abs_le (hδb n i)) |>.mul
              ((Bdd.of_abs_le (hδb n i)).mul (Bdd.of_abs_le (hδb n i)))).integrable'
              (((hδm n i).mul (hδm n i)).mul ((hδm n i).mul (hδm n i))) |>.congr
              (ae_of_all _ fun ω => by ring)
          · have h0 := hδ0' n i ω
            have h1 : δ n i ω ≤ 2 * C := (le_abs_self _).trans (hδb n i ω)
            rw [abs_of_nonneg h0]
            have : δ n i ω ^ 3 ≤ (2 * C) ^ 3 := pow_le_pow_left₀ h0 h1 3
            nlinarith [pow_nonneg h0 3]
      _ = 8 * C ^ 3 * ∫ ω, |δ n i ω| ∂P := integral_const_mul _ _
      _ ≤ 8 * C ^ 3 * η' := by gcongr
  have e1 : lam / 2 * (8 * C ^ 3 * η') ≤ η / 2 := by
    rw [hη']
    have : 8 * C ^ 3 / (8 * C ^ 3 + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc lam / 2 * (8 * C ^ 3 * (η / (lam * (8 * C ^ 3 + 1))))
        = η / 2 * (8 * C ^ 3 / (8 * C ^ 3 + 1)) := by field_simp
      _ ≤ η / 2 * 1 := by gcongr
      _ = η / 2 := by ring
  have e2 : 24 * C ^ 4 / lam ≤ η / 2 := by
    rw [div_le_iff₀ hlam0, hlam]
    have : η / 2 * (48 * C ^ 4 / η + 1) = 24 * C ^ 4 + η / 2 := by field_simp; ring
    rw [this]; linarith
  calc _ ≤ lam / 2 * ∫ ω, δ n i ω ^ 4 ∂P + 24 * C ^ 4 / lam := hb
    _ ≤ lam / 2 * (8 * C ^ 3 * η') + 24 * C ^ 4 / lam := by gcongr
    _ ≤ η := by linarith

end EthierKurtz.ItoAux


open MeasureTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Fixed-grid Itô integral process on `[0, T]` with `K` cells. -/
noncomputable def gSum (H N : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (K : ℕ) (u : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k ∈ range K, H ((k : ℝ≥0) * T / K) ω *
    (N (min (((k : ℝ≥0) + 1) * T / K) u) ω - N (min ((k : ℝ≥0) * T / K) u) ω)

lemma min_grid (T : ℝ≥0) (K a l : ℕ) :
    min ((a : ℝ≥0) * T / K) ((l : ℝ≥0) * T / K) = ((min a l : ℕ) : ℝ≥0) * T / K := by
  rcases le_total a l with h | h
  · rw [min_eq_left h, min_eq_left (monotone_grid T K h)]
  · rw [min_eq_right h, min_eq_right (monotone_grid T K h)]

/-- Evaluating the grid process at a point of a refined grid. -/
lemma gSum_eq_fine (H N : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (K M l : ℕ) (hK : 0 < K) (hM : 0 < M)
    (hl : l ≤ K * M) (ω : Ω) :
    gSum H N T K ((l : ℝ≥0) * T / ((K * M : ℕ) : ℝ≥0)) ω =
      ∑ j ∈ range l, H (((j / M : ℕ) : ℝ≥0) * T / K) ω *
        (N (((j : ℝ≥0) + 1) * T / ((K * M : ℕ) : ℝ≥0)) ω -
          N ((j : ℝ≥0) * T / ((K * M : ℕ) : ℝ≥0)) ω) := by
  set Y : ℕ → ℝ := fun j => N (((min j l : ℕ) : ℝ≥0) * T / ((K * M : ℕ) : ℝ≥0)) ω with hY
  have h1 : gSum H N T K ((l : ℝ≥0) * T / ((K * M : ℕ) : ℝ≥0)) ω =
      ∑ k ∈ range K, H ((k : ℝ≥0) * T / K) ω * (Y ((k + 1) * M) - Y (k * M)) := by
    unfold gSum
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hY]
    rw [← min_grid, ← min_grid, grid_coarse_eq T K M (k + 1) hK hM, grid_coarse_eq T K M k hK hM]
    push_cast; ring_nf
  rw [h1, sum_refine (fun k => H ((k : ℝ≥0) * T / K) ω) Y K M hM,
    ← Finset.sum_range_add_sum_Ico _ hl]
  have h2 : ∑ j ∈ Ico l (K * M), H (((j / M : ℕ) : ℝ≥0) * T / K) ω * (Y (j + 1) - Y j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := (Finset.mem_Ico.mp hj).1
    simp only [hY, min_eq_right hj', min_eq_right (by omega : l ≤ j + 1), sub_self, mul_zero]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  simp only [hY, min_eq_left hj'.le, min_eq_left (by omega : j + 1 ≤ l)]
  push_cast; ring_nf

/-- At the terminal time the grid process is the uniform-partition sum. -/
lemma gSum_terminal (H N : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (K : ℕ) (hK : 0 < K) (ω : Ω) :
    gSum H N T K T ω = uSum H N T K ω := by
  have := gSum_eq_fine H N T K 1 K hK one_pos (by omega) ω
  simp only [mul_one, Nat.div_one] at this
  have hK' : (K : ℝ≥0) ≠ 0 := by exact_mod_cast hK.ne'
  rw [mul_div_assoc, mul_div_cancel₀ _ hK'] at this
  rw [this]
  unfold uSum
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring_nf

/-- At a coarse grid point `l T / K` the grid process is the uniform sum with `l` cells. -/
lemma gSum_grid_point (H N : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (K l : ℕ) (hK : 0 < K) (hl : l ≤ K)
    (hl0 : 0 < l) (ω : Ω) :
    gSum H N T K ((l : ℝ≥0) * T / K) ω = uSum H N ((l : ℝ≥0) * T / K) l ω := by
  have := gSum_eq_fine H N T K 1 l hK one_pos (by omega) ω
  simp only [mul_one, Nat.div_one] at this
  rw [this]
  unfold uSum
  have hl' : (l : ℝ≥0) ≠ 0 := by exact_mod_cast hl0.ne'
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ∀ a : ℝ≥0, a * ((l : ℝ≥0) * T / K) / l = a * T / K := by
    intro a; field_simp
  rw [e, e]


lemma gSum_continuous {H N : ℝ≥0 → Ω → ℝ} (hNc : ∀ ω, Continuous (fun t => N t ω))
    (T : ℝ≥0) (K : ℕ) (ω : Ω) : Continuous (fun u => gSum H N T K u ω) := by
  unfold gSum
  refine continuous_finsetSum _ fun k _ => continuous_const.mul ?_
  exact ((hNc ω).comp (continuous_const.min continuous_id)).sub
    ((hNc ω).comp (continuous_const.min continuous_id))

lemma grid_le (T : ℝ≥0) (K k : ℕ) (hk : k ≤ K) : (k : ℝ≥0) * T / K ≤ T := by
  rcases Nat.eq_zero_or_pos K with h | h
  · subst h; simp
  · have hK : (K : ℝ≥0) ≠ 0 := by exact_mod_cast h.ne'
    calc (k : ℝ≥0) * T / K ≤ (K : ℝ≥0) * T / K := by gcongr
      _ = T := by rw [mul_div_assoc, mul_div_cancel₀ _ hK]

lemma gSum_of_le {H N : ℝ≥0 → Ω → ℝ} (T : ℝ≥0) (K : ℕ) {u : ℝ≥0} (hu : T ≤ u) (ω : Ω) :
    gSum H N T K u ω = gSum H N T K T ω := by
  unfold gSum
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have h1 : ((k : ℝ≥0) + 1) * T / K ≤ T := by exact_mod_cast grid_le T K (k + 1) hk'
  have h2 : (k : ℝ≥0) * T / K ≤ T := grid_le T K k hk'.le
  rw [min_eq_left (h1.trans hu), min_eq_left (h2.trans hu), min_eq_left h1, min_eq_left h2]

lemma gSum_zero {H N : ℝ≥0 → Ω → ℝ} (T : ℝ≥0) (K : ℕ) (ω : Ω) : gSum H N T K 0 ω = 0 := by
  unfold gSum; simp

lemma uSum_zero_time {H N : ℝ≥0 → Ω → ℝ} (n : ℕ) (ω : Ω) : uSum H N 0 n ω = 0 := by
  unfold uSum; simp

lemma uSum_continuous_time {H N : ℝ≥0 → Ω → ℝ} (hHc : ∀ ω, Continuous (fun t => H t ω))
    (hNc : ∀ ω, Continuous (fun t => N t ω)) (n : ℕ) (ω : Ω) :
    Continuous (fun s => uSum H N s n ω) := by
  unfold uSum
  refine continuous_finsetSum _ fun k _ => ?_
  have c1 : Continuous (fun s : ℝ≥0 => (k : ℝ≥0) * s / n) :=
    (continuous_const.mul continuous_id).div_const _
  have c2 : Continuous (fun s : ℝ≥0 => ((k : ℝ≥0) + 1) * s / n) :=
    (continuous_const.mul continuous_id).div_const _
  exact ((hHc ω).comp c1).mul (((hNc ω).comp c2).sub ((hNc ω).comp c1))

lemma gSum_stronglyMeasurable {ℱ : Filtration ℝ≥0 m0} {H N : ℝ≥0 → Ω → ℝ}
    (hH : StronglyAdapted ℱ H) (hN : StronglyAdapted ℱ N) (T : ℝ≥0) (K : ℕ) (u : ℝ≥0) :
    StronglyMeasurable[ℱ u] (gSum H N T K u) := by
  unfold gSum
  refine Finset.stronglyMeasurable_fun_sum _ fun k _ => ?_
  by_cases hk : (k : ℝ≥0) * T / K ≤ u
  · refine ((hH _).mono (ℱ.mono hk)).mul (((hN _).mono (ℱ.mono (min_le_right _ _))).sub
      ((hN _).mono (ℱ.mono (min_le_right _ _))))
  · push Not at hk
    have h1 : min ((k : ℝ≥0) * T / K) u = u := min_eq_right hk.le
    have h2 : min (((k : ℝ≥0) + 1) * T / K) u = u := by
      apply min_eq_right
      refine hk.le.trans ?_
      gcongr
      exact le_add_of_nonneg_right zero_le_one
    have : (fun ω => H ((k : ℝ≥0) * T / K) ω *
        (N (min (((k : ℝ≥0) + 1) * T / K) u) ω - N (min ((k : ℝ≥0) * T / K) u) ω)) =
        fun _ => 0 := by
      funext ω; rw [h1, h2, sub_self, mul_zero]
    rw [this]; exact stronglyMeasurable_const

/-- Dyadic approximation from below of a point of `[0, T]`. -/
lemma dyadic_approx (T s : ℝ≥0) (hT : 0 < T) (hs : s ≤ T) :
    ∃ l : ℕ → ℕ, (∀ j, l j ≤ 2 ^ j) ∧
      Tendsto (fun j => ((l j : ℕ) : ℝ≥0) * T / ((2 ^ j : ℕ) : ℝ≥0)) atTop (𝓝 s) := by
  refine ⟨fun j => ⌊(2 ^ j : ℝ≥0) * s / T⌋₊, fun j => ?_, ?_⟩
  · apply Nat.floor_le_of_le
    calc (2 ^ j : ℝ≥0) * s / T ≤ (2 ^ j : ℝ≥0) * T / T := by gcongr
      _ = 2 ^ j := by rw [mul_div_assoc, div_self hT.ne', mul_one]
      _ = ((2 ^ j : ℕ) : ℝ≥0) := by push_cast; rfl
  · rw [← NNReal.tendsto_coe]
    have hT' : (0 : ℝ) < T := hT
    -- squeeze between s - T/2^j and s
    have hup : ∀ j, (((⌊(2 ^ j : ℝ≥0) * s / T⌋₊ : ℕ) : ℝ≥0) * T / ((2 ^ j : ℕ) : ℝ≥0) : ℝ) ≤ s := by
      intro j
      have h2 : (0 : ℝ) < 2 ^ j := by positivity
      push_cast
      rw [div_le_iff₀ h2]
      have := Nat.floor_le (a := (2 ^ j : ℝ≥0) * s / T) (by positivity)
      have h' : ((⌊(2 ^ j : ℝ≥0) * s / T⌋₊ : ℝ≥0) : ℝ) ≤ (2 ^ j : ℝ) * s / T := by
        exact_mod_cast this
      push_cast at h'
      rw [le_div_iff₀ hT'] at h'
      linarith
    have hlo : ∀ j, (s : ℝ) - T / 2 ^ j ≤
        (((⌊(2 ^ j : ℝ≥0) * s / T⌋₊ : ℕ) : ℝ≥0) * T / ((2 ^ j : ℕ) : ℝ≥0) : ℝ) := by
      intro j
      have h2 : (0 : ℝ) < 2 ^ j := by positivity
      have := Nat.lt_floor_add_one ((2 ^ j : ℝ≥0) * s / T)
      have h' : (2 ^ j : ℝ) * s / T < ((⌊(2 ^ j : ℝ≥0) * s / T⌋₊ : ℝ≥0) : ℝ) + 1 := by
        exact_mod_cast this
      push_cast at h' ⊢
      rw [div_lt_iff₀ hT'] at h'
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h2]
      nlinarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hlo hup
    have : Tendsto (fun j : ℕ => (T : ℝ) / 2 ^ j) atTop (𝓝 0) := by
      have := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      simpa [div_eq_mul_inv, inv_pow] using this.const_mul (T : ℝ)
    simpa using tendsto_const_nhds.sub this


lemma OrthoIncr.transform {P : Measure Ω} {𝒢 : Filtration ℕ m0} {Y : ℕ → Ω → ℝ}
    (hO : OrthoIncr P 𝒢 Y) {D : ℕ → Ω → ℝ} (hD : StronglyAdapted 𝒢 D) (hDb : ∀ l, Bdd (D l)) :
    OrthoIncr P 𝒢 (fun l ω => ∑ j ∈ range l, D j ω * (Y (j + 1) ω - Y j ω)) := by
  intro l W hW hWb
  have : ∀ ω, W ω * (∑ j ∈ range (l + 1), D j ω * (Y (j + 1) ω - Y j ω) -
      ∑ j ∈ range l, D j ω * (Y (j + 1) ω - Y j ω)) = (W ω * D l ω) * (Y (l + 1) ω - Y l ω) := by
    intro ω; rw [Finset.sum_range_succ]; ring
  simp only [this]
  exact hO l _ (hW.mul (hD l)) (hWb.mul (hDb l))

lemma stronglyAdapted_transform {𝒢 : Filtration ℕ m0} {Y D : ℕ → Ω → ℝ}
    (hY : StronglyAdapted 𝒢 Y) (hD : StronglyAdapted 𝒢 D) :
    StronglyAdapted 𝒢 (fun l ω => ∑ j ∈ range l, D j ω * (Y (j + 1) ω - Y j ω)) := by
  intro l
  refine Finset.stronglyMeasurable_fun_sum _ fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  exact ((hD j).mono (𝒢.mono (by omega))).mul (((hY (j+1)).mono (𝒢.mono (by omega))).sub
    ((hY j).mono (𝒢.mono (by omega))))

lemma pow_two_mul_sub (a m : ℕ) (ha : a ≤ m) : 2 ^ a * 2 ^ (m - a) = 2 ^ m := by
  rw [← pow_add, Nat.add_sub_cancel' ha]

variable {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m0}

/-- Doob's inequality for the difference of two dyadic grid processes, on a finer grid. -/
theorem gSum_diff_maximal {N H : ℝ≥0 → Ω → ℝ} (hN : Martingale N ℱ P) {C : ℝ}
    (hNC : ∀ t ω, |N t ω| ≤ C) (hH : StronglyAdapted ℱ H) (hHC : ∀ t ω, |H t ω| ≤ C)
    (T : ℝ≥0) (a b m : ℕ) (ha : a ≤ m) (hb : b ≤ m) {ε : ℝ} (hε : 0 ≤ ε) :
    ENNReal.ofReal (ε ^ 2) * P {ω | ∃ l : ℕ, l ≤ 2 ^ m ∧ ε ≤
      |gSum H N T (2 ^ a) ((l : ℝ≥0) * T / ((2 ^ m : ℕ) : ℝ≥0)) ω -
        gSum H N T (2 ^ b) ((l : ℝ≥0) * T / ((2 ^ m : ℕ) : ℝ≥0)) ω|} ≤
      ENNReal.ofReal (∫ ω, (uSum H N T (2 ^ a) ω - uSum H N T (2 ^ b) ω) ^ 2 ∂P) := by
  set K : ℕ := 2 ^ m with hK
  set g : ℕ → ℝ≥0 := fun l => (l : ℝ≥0) * T / (K : ℝ≥0) with hg
  have hgm : Monotone g := monotone_grid T K
  set 𝒢 := gridFiltration ℱ g hgm
  set Y : ℕ → Ω → ℝ := fun l => N (g l) with hY
  have hO : OrthoIncr P 𝒢 Y := mart_orthoIncr_grid hN g hgm
  have hYa : StronglyAdapted 𝒢 Y := mart_stronglyAdapted_grid hN g hgm
  have hYb : ∀ l, Bdd (Y l) := fun l => ⟨C, fun ω => hNC _ ω⟩
  set Ma : ℕ := 2 ^ (m - a)
  set Mb : ℕ := 2 ^ (m - b)
  have hKa : 2 ^ a * Ma = K := pow_two_mul_sub a m ha
  have hKb : 2 ^ b * Mb = K := pow_two_mul_sub b m hb
  set D : ℕ → Ω → ℝ := fun j ω => H (((j / Ma : ℕ) : ℝ≥0) * T / ((2 ^ a : ℕ) : ℝ≥0)) ω -
    H (((j / Mb : ℕ) : ℝ≥0) * T / ((2 ^ b : ℕ) : ℝ≥0)) ω with hD
  have hcoarse : ∀ (c : ℕ) (Mc : ℕ), 0 < Mc → 2 ^ c * Mc = K → ∀ j,
      ((j / Mc : ℕ) : ℝ≥0) * T / ((2 ^ c : ℕ) : ℝ≥0) ≤ g j := by
    intro c Mc hMc hc j
    have := grid_coarse_eq T (2 ^ c) Mc (j / Mc) (by positivity) hMc
    rw [hc] at this
    rw [← this]
    exact hgm (Nat.div_mul_le_self j Mc)
  have hDa : StronglyAdapted 𝒢 D := fun j =>
    ((hH _).mono (ℱ.mono (hcoarse a Ma (by positivity) hKa j))).sub
      ((hH _).mono (ℱ.mono (hcoarse b Mb (by positivity) hKb j)))
  have hDb : ∀ j, Bdd (D j) := fun j => ⟨C + C, fun ω =>
    (abs_sub _ _).trans (add_le_add (hHC _ ω) (hHC _ ω))⟩
  set Z : ℕ → Ω → ℝ := fun l ω => ∑ j ∈ range l, D j ω * (Y (j + 1) ω - Y j ω) with hZ
  have hZO : OrthoIncr P 𝒢 Z := hO.transform hDa hDb
  have hZa : StronglyAdapted 𝒢 Z := stronglyAdapted_transform hYa hDa
  have hZb : ∀ l, Bdd (Z l) := fun l => Bdd.sum _ fun j _ => (hDb j).mul ((hYb (j+1)).sub (hYb j))
  -- identify Z with the difference of grid processes
  have hrep : ∀ l ≤ K, ∀ ω, Z l ω = gSum H N T (2 ^ a) ((l : ℝ≥0) * T / (K : ℝ≥0)) ω -
      gSum H N T (2 ^ b) ((l : ℝ≥0) * T / (K : ℝ≥0)) ω := by
    intro l hl ω
    have e1 := gSum_eq_fine H N T (2 ^ a) Ma l (by positivity) (by positivity) (by omega) ω
    have e2 := gSum_eq_fine H N T (2 ^ b) Mb l (by positivity) (by positivity) (by omega) ω
    rw [hKa] at e1; rw [hKb] at e2
    rw [e1, e2, hZ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hD, hY, hg]
    push_cast
    ring
  have hmax := hZO.maximal_ineq hZa hZb K hε
  have hZ0 : ∀ ω, Z 0 ω = 0 := fun ω => by simp [hZ]
  have hZK : ∀ ω, Z K ω = uSum H N T (2 ^ a) ω - uSum H N T (2 ^ b) ω := by
    intro ω
    rw [hrep K le_rfl ω]
    have hK0 : (K : ℝ≥0) ≠ 0 := by positivity
    rw [mul_div_assoc, mul_div_cancel₀ _ hK0, gSum_terminal _ _ _ _ (by positivity),
      gSum_terminal _ _ _ _ (by positivity)]
  simp only [hZ0, sub_zero, hZK] at hmax
  refine le_trans (le_of_eq ?_) hmax
  congr 2
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨l, hl, h⟩; exact ⟨l, hl, by rw [hrep l hl ω]; exact h⟩
  · rintro ⟨l, hl, h⟩; exact ⟨l, hl, by rw [← hrep l hl ω]; exact h⟩

end EthierKurtz.ItoAux


open MeasureTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Fatou's lemma for squares of almost surely convergent sequences. -/
lemma fatou_sq {P : Measure Ω} {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} (hX : ∀ j, Measurable (X j))
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun j => X j ω) atTop (𝓝 (Y ω))) {η : ℝ≥0∞}
    (hb : ∀ᶠ j in atTop, ∫⁻ ω, ENNReal.ofReal (X j ω ^ 2) ∂P ≤ η) :
    ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P ≤ η := by
  have h1 : ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P =
      ∫⁻ ω, liminf (fun j => ENNReal.ofReal (X j ω ^ 2)) atTop ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hlim] with ω hω
    have : Tendsto (fun j => ENNReal.ofReal (X j ω ^ 2)) atTop (𝓝 (ENNReal.ofReal (Y ω ^ 2))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp ((continuous_pow 2).continuousAt.tendsto.comp hω)
    exact this.liminf_eq.symm
  rw [h1]
  refine (lintegral_liminf_le' fun j => ((hX j).pow_const 2).ennreal_ofReal.aemeasurable).trans ?_
  exact liminf_le_of_frequently_le' (hb.frequently)

/-- A sequence of continuous functions with geometrically small successive differences
converges uniformly to a continuous limit. -/
lemma continuous_limit_of_geom {f : ℕ → ℝ≥0 → ℝ} (hf : ∀ k, Continuous (f k)) (k0 : ℕ)
    (hd : ∀ k ≥ k0, ∀ u, |f k u - f (k + 1) u| ≤ (1 / 2 : ℝ) ^ k) :
    ∃ g : ℝ≥0 → ℝ, Continuous g ∧ ∀ u, Tendsto (fun k => f k u) atTop (𝓝 (g u)) := by
  have hbound : ∀ k ≥ k0, ∀ j ≥ k, ∀ u,
      |f k u - f j u| ≤ 2 * (1 / 2 : ℝ) ^ k - 2 * (1 / 2 : ℝ) ^ j := by
    intro k hk j hj u
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ j hkj ih =>
      have h1 := hd j (hk.trans hkj) u
      calc |f k u - f (j + 1) u| ≤ |f k u - f j u| + |f j u - f (j + 1) u| := abs_sub_le _ _ _
        _ ≤ (2 * (1 / 2 : ℝ) ^ k - 2 * (1 / 2 : ℝ) ^ j) + (1 / 2 : ℝ) ^ j := add_le_add ih h1
        _ = 2 * (1 / 2 : ℝ) ^ k - 2 * (1 / 2 : ℝ) ^ (j + 1) := by ring
  have hbound' : ∀ k ≥ k0, ∀ j ≥ k, ∀ u, |f k u - f j u| ≤ 2 * (1 / 2 : ℝ) ^ k := by
    intro k hk j hj u
    have := hbound k hk j hj u
    have : 0 ≤ 2 * (1 / 2 : ℝ) ^ j := by positivity
    linarith
  have hsmall : ∀ ε > 0, ∃ k1 ≥ k0, 2 * (1 / 2 : ℝ) ^ k1 < ε := by
    intro ε hε
    obtain ⟨k1, hk1⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨max k1 k0, le_max_right _ _, ?_⟩
    have : (1 / 2 : ℝ) ^ max k1 k0 ≤ (1 / 2 : ℝ) ^ k1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
    linarith
  have hcauchy : ∀ u, CauchySeq (fun k => f k u) := by
    intro u
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨k1, hk1, hk1ε⟩ := hsmall ε hε
    refine ⟨k1, fun j hj => ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    exact (hbound' k1 hk1 j hj u).trans_lt hk1ε
  choose g hg using fun u => cauchySeq_tendsto_of_complete (hcauchy u)
  have hunif : ∀ k ≥ k0, ∀ u, |f k u - g u| ≤ 2 * (1 / 2 : ℝ) ^ k := by
    intro k hk u
    have hT : Tendsto (fun j => |f k u - f j u|) atTop (𝓝 (|f k u - g u|)) :=
      ((continuous_abs.comp (continuous_const.sub continuous_id)).tendsto _).comp (hg u)
    exact le_of_tendsto hT (eventually_atTop.mpr ⟨k, fun j hj => hbound' k hk j hj u⟩)
  refine ⟨g, ?_, hg⟩
  have hTU : TendstoUniformly f g atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨k1, hk1, hk1ε⟩ := hsmall ε hε
    refine eventually_atTop.mpr ⟨k1, fun k hk u => ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have : 2 * (1 / 2 : ℝ) ^ k ≤ 2 * (1 / 2 : ℝ) ^ k1 := by
      have := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hk
      linarith
    exact (hunif k (hk1.trans hk) u).trans_lt (this.trans_lt hk1ε)
  exact hTU.continuous (Eventually.of_forall hf).frequently

end EthierKurtz.ItoAux


open MeasureTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 m0}

/-- Uniform `L²`-Cauchy property in the number of cells. -/
theorem uSum_cauchy {N H : ℝ≥0 → Ω → ℝ} (hN : Martingale N ℱ P) {C : ℝ}
    (hNC : ∀ t ω, |N t ω| ≤ C) (hH : StronglyAdapted ℱ H) (hHC : ∀ t ω, |H t ω| ≤ C)
    (hHc : ∀ ω, Continuous (fun t => H t ω)) (T : ℝ≥0) :
    ∀ η > 0, ∃ n0, ∀ n ≥ n0, ∀ m ≥ n0, ∀ s ≤ T,
      ∫ ω, (uSum H N s n ω - uSum H N s m ω) ^ 2 ∂P ≤ η := by
  intro η hη
  obtain ⟨n0, hn0⟩ := uSum_refine_small hN hNC hH hHC hHc T (η / 4) (by positivity)
  refine ⟨max n0 1, fun n hn m hm s hs => ?_⟩
  have hn1 : 0 < n := by omega
  have hm1 : 0 < m := by omega
  have h1 := hn0 n (le_of_max_le_left hn) m hm1 s hs
  have h2 := hn0 m (le_of_max_le_left hm) n hn1 s hs
  rw [mul_comm m n] at h2
  have hHm : ∀ t, StronglyMeasurable (H t) := fun t => (hH t).mono (ℱ.le t)
  have hNm : ∀ t, StronglyMeasurable (N t) := fun t => (hN.stronglyAdapted t).mono (ℱ.le t)
  have hint : ∀ a b : ℕ, Integrable (fun ω => (uSum H N s a ω - uSum H N s b ω) ^ 2) P := by
    intro a b
    have hb := (uSum_bdd hHC hNC s a).sub (uSum_bdd hHC hNC s b)
    exact ((hb.mul hb).integrable' (((uSum_stronglyMeasurable hHm hNm s a).sub
      (uSum_stronglyMeasurable hHm hNm s b)).mul ((uSum_stronglyMeasurable hHm hNm s a).sub
      (uSum_stronglyMeasurable hHm hNm s b)))).congr (ae_of_all _ fun ω => by ring)
  calc ∫ ω, (uSum H N s n ω - uSum H N s m ω) ^ 2 ∂P
      ≤ ∫ ω, (2 * (uSum H N s (n * m) ω - uSum H N s n ω) ^ 2 +
          2 * (uSum H N s (n * m) ω - uSum H N s m ω) ^ 2) ∂P := by
        refine integral_mono (hint n m) (((hint _ _).const_mul 2).add ((hint _ _).const_mul 2))
          fun ω => ?_
        nlinarith [sq_nonneg (uSum H N s (n * m) ω - uSum H N s n ω +
          (uSum H N s (n * m) ω - uSum H N s m ω))]
    _ = 2 * ∫ ω, (uSum H N s (n * m) ω - uSum H N s n ω) ^ 2 ∂P +
          2 * ∫ ω, (uSum H N s (n * m) ω - uSum H N s m ω) ^ 2 ∂P := by
        rw [integral_add ((hint _ _).const_mul 2) ((hint _ _).const_mul 2), integral_const_mul,
          integral_const_mul]
    _ ≤ 2 * (η / 4) + 2 * (η / 4) := by gcongr
    _ ≤ η := by linarith

lemma ennreal_le_of_mul_le {x y : ℝ} (hx : 0 < x) {p : ℝ≥0∞}
    (h : ENNReal.ofReal x * p ≤ ENNReal.ofReal y) : p ≤ ENNReal.ofReal (y / x) := by
  have hx' : ENNReal.ofReal x ≠ 0 := by simp [hx]
  have hx'' : ENNReal.ofReal x ≠ ⊤ := ENNReal.ofReal_ne_top
  calc p = (ENNReal.ofReal x)⁻¹ * (ENNReal.ofReal x * p) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hx' hx'', one_mul]
    _ ≤ (ENNReal.ofReal x)⁻¹ * ENNReal.ofReal y := by gcongr
    _ = ENNReal.ofReal (y / x) := by
        rw [ENNReal.ofReal_div_of_pos hx, div_eq_mul_inv, mul_comm]


lemma lintegral_sq_le_of_integral {f : Ω → ℝ} (hf : Integrable (fun ω => f ω ^ 2) P) {η : ℝ}
    (h : ∫ ω, f ω ^ 2 ∂P ≤ η) : ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂P ≤ ENNReal.ofReal η := by
  rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun ω => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

lemma dyadic_cast (T : ℝ≥0) (l p k : ℕ) (hpk : p ≤ k) :
    ((l * 2 ^ (k - p) : ℕ) : ℝ≥0) * T / ((2 ^ k : ℕ) : ℝ≥0) =
      (l : ℝ≥0) * T / ((2 ^ p : ℕ) : ℝ≥0) := by
  have e : (2 : ℝ≥0) ^ k = 2 ^ p * 2 ^ (k - p) := by rw [← pow_add, Nat.add_sub_cancel' hpk]
  push_cast
  rw [e]
  have h1 : (2 : ℝ≥0) ^ (k - p) ≠ 0 := by positivity
  have h2 : (2 : ℝ≥0) ^ p ≠ 0 := by positivity
  field_simp

/-- Bounded case: the continuous adapted stochastic integral on `[0, T]`, with a uniform
`L²` rate for uniform-partition Itô sums. -/
theorem exists_cont_integral_bdd
    (hcomplete : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {N H : ℝ≥0 → Ω → ℝ} (hN : Martingale N ℱ P) {C : ℝ}
    (hNC : ∀ t ω, |N t ω| ≤ C) (hNc : ∀ ω, Continuous (fun t => N t ω))
    (hH : StronglyAdapted ℱ H) (hHC : ∀ t ω, |H t ω| ≤ C)
    (hHc : ∀ ω, Continuous (fun t => H t ω)) (T : ℝ≥0) (hT : 0 < T) :
    ∃ J : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (fun t => J t ω)) ∧ StronglyAdapted ℱ J ∧
      ∀ η > 0, ∃ n0, ∀ n ≥ n0, ∀ s ≤ T,
        ∫⁻ ω, ENNReal.ofReal ((uSum H N s n ω - J s ω) ^ 2) ∂P ≤ ENNReal.ofReal η := by
  classical
  have hcau := uSum_cauchy hN hNC hH hHC hHc T
  have hHm : ∀ t, StronglyMeasurable (H t) := fun t => (hH t).mono (ℱ.le t)
  have hNa : StronglyAdapted ℱ N := hN.stronglyAdapted
  have hNm : ∀ t, StronglyMeasurable (N t) := fun t => (hNa t).mono (ℱ.le t)
  choose n0 hn0 using fun k : ℕ => hcau ((1 / 8 : ℝ) ^ k) (by positivity)
  set Nk : ℕ → ℕ := fun k => (range (k + 1)).sup n0 + k with hNk
  have hNk_mono : StrictMono Nk := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    simp only [hNk]
    have : (range (k + 1)).sup n0 ≤ (range (k + 1 + 1)).sup n0 :=
      Finset.sup_mono (Finset.range_subset_range.mpr (by omega))
    omega
  have hNk_ge : ∀ k, n0 k ≤ 2 ^ Nk k := by
    intro k
    have h1 : n0 k ≤ (range (k + 1)).sup n0 := Finset.le_sup (Finset.mem_range.mpr (by omega))
    have h2 : Nk k < 2 ^ Nk k := Nat.lt_two_pow_self
    simp only [hNk] at h2 ⊢
    omega
  have hNk_ge' : ∀ k, k ≤ Nk k := fun k => by simp only [hNk]; omega
  set I : ℕ → ℝ≥0 → Ω → ℝ := fun k => gSum H N T (2 ^ Nk k) with hI
  -- dyadic points
  set d : ℕ → ℕ → ℝ≥0 := fun m l => (l : ℝ≥0) * T / ((2 ^ m : ℕ) : ℝ≥0) with hd
  set A : ℕ → ℕ → Set Ω := fun k m => {ω | ∃ l : ℕ, l ≤ 2 ^ m ∧
    (1 / 2 : ℝ) ^ k ≤ |I k (d m l) ω - I (k + 1) (d m l) ω|} with hA
  set B : ℕ → Set Ω := fun k => ⋃ m, A k m with hB
  have hImeas : ∀ k u, StronglyMeasurable (I k u) := fun k u =>
    (gSum_stronglyMeasurable hH hNa T _ u).mono (ℱ.le u)
  have hAmeas : ∀ k m, MeasurableSet (A k m) := by
    intro k m
    have : A k m = ⋃ l ∈ {l : ℕ | l ≤ 2 ^ m}, {ω | (1 / 2 : ℝ) ^ k ≤
        |I k (d m l) ω - I (k + 1) (d m l) ω|} := by
      ext ω; simp [hA]
    rw [this]
    refine MeasurableSet.biUnion (Set.to_countable _) fun l _ => ?_
    exact measurableSet_le measurable_const
      (((hImeas k _).sub (hImeas (k+1) _)).measurable.abs)
  have hBmeas : ∀ k, MeasurableSet (B k) := fun k => MeasurableSet.iUnion (hAmeas k)
  have hAmono : ∀ k, Monotone (A k) := by
    intro k
    refine monotone_nat_of_le_succ fun m => ?_
    rintro ω ⟨l, hl, h⟩
    refine ⟨2 * l, by rw [pow_succ]; omega, ?_⟩
    have : d (m + 1) (2 * l) = d m l := by
      simp only [hd]; push_cast; rw [pow_succ]
      have : (2 : ℝ≥0) ^ m ≠ 0 := by positivity
      field_simp
    rw [this]; exact h
  have hAbound : ∀ k m, Nk (k + 1) ≤ m → P (A k m) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
    intro k m hm
    have hk1 : Nk k ≤ m := (hNk_mono.monotone (Nat.le_succ k)).trans hm
    have hmax := gSum_diff_maximal hN hNC hH hHC T (Nk k) (Nk (k + 1)) m hk1 hm
      (ε := (1 / 2 : ℝ) ^ k) (by positivity)
    have hint := hn0 k (2 ^ Nk k) (hNk_ge k) (2 ^ Nk (k + 1))
      ((hNk_ge k).trans (Nat.pow_le_pow_right (by norm_num) (hNk_mono.monotone (Nat.le_succ k))))
      T le_rfl
    have h2 : P (A k m) ≤ ENNReal.ofReal ((1 / 8 : ℝ) ^ k / ((1 / 2 : ℝ) ^ k) ^ 2) := by
      refine ennreal_le_of_mul_le (by positivity) (hmax.trans ?_)
      exact ENNReal.ofReal_le_ofReal hint
    refine h2.trans (le_of_eq ?_)
    congr 1
    rw [div_eq_iff (by positivity), ← pow_mul, ← pow_add,
      show (1 / 8 : ℝ) = (1 / 2) ^ 3 by norm_num, ← pow_mul]
    congr 1; ring
  have hBbound : ∀ k, P (B k) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
    intro k
    rw [hB, (hAmono k).measure_iUnion]
    refine iSup_le fun m => ?_
    exact (measure_mono ((hAmono k) (le_max_left m (Nk (k + 1))))).trans
      (hAbound k _ (le_max_right _ _))
  have hsum : ∑' k, P (B k) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k) ?_
      (ENNReal.tsum_le_tsum fun k => ?_)
    · rw [ENNReal.tsum_geometric]
      rw [ENNReal.one_sub_inv_two, inv_inv]; exact ENNReal.ofNat_ne_top
    · refine (hBbound k).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
  have hBC : P (limsup B atTop) = 0 := measure_limsup_atTop_eq_zero hsum
  set G : Set Ω := (limsup B atTop)ᶜ with hG
  have hLmeas : MeasurableSet (limsup B atTop) := MeasurableSet.measurableSet_limsup hBmeas
  have hG0 : MeasurableSet[ℱ 0] G := (hcomplete _ hLmeas hBC).compl
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    rw [ae_iff]
    have : {a | ¬ a ∈ G} = limsup B atTop := by ext; simp [hG]
    rw [this, hBC]
  -- pathwise geometric bound on G
  have hcontI : ∀ k ω, Continuous (fun u => I k u ω) := fun k ω => gSum_continuous hNc T _ ω
  have hgeom : ∀ ω ∈ G, ∃ k0, ∀ k ≥ k0, ∀ u, |I k u ω - I (k + 1) u ω| ≤ (1 / 2 : ℝ) ^ k := by
    intro ω hω
    have hnf : ¬ ∃ᶠ k in atTop, ω ∈ B k := by
      intro hfreq; exact hω (mem_limsup_iff_frequently_mem.mpr hfreq)
    rw [not_frequently, eventually_atTop] at hnf
    obtain ⟨k0, hk0⟩ := hnf
    refine ⟨k0, fun k hk u => ?_⟩
    have hdy : ∀ m l, l ≤ 2 ^ m → |I k (d m l) ω - I (k + 1) (d m l) ω| ≤ (1 / 2 : ℝ) ^ k := by
      intro m l hl
      by_contra hcon
      push Not at hcon
      exact hk0 k hk (Set.mem_iUnion.mpr ⟨m, l, hl, hcon.le⟩)
    -- reduce to u ≤ T
    have hT' : ∀ v, T ≤ v → ∀ j, I j v ω = I j T ω := fun v hv j => gSum_of_le T _ hv ω
    have key : ∀ v ≤ T, |I k v ω - I (k + 1) v ω| ≤ (1 / 2 : ℝ) ^ k := by
      intro v hv
      obtain ⟨l, hl, hlim⟩ := dyadic_approx T v hT hv
      have hc : Continuous (fun u => |I k u ω - I (k + 1) u ω|) :=
        ((hcontI k ω).sub (hcontI (k+1) ω)).abs
      exact le_of_tendsto ((hc.tendsto v).comp hlim)
        (Eventually.of_forall fun j => hdy j (l j) (hl j))
    rcases le_total u T with h | h
    · exact key u h
    · rw [hT' u h k, hT' u h (k + 1)]; exact key T le_rfl
  -- the limit process
  set J : ℝ≥0 → Ω → ℝ := fun u ω => if ω ∈ G then limUnder atTop (fun k => I k u ω) else 0
    with hJ
  have hJlim : ∀ ω ∈ G, ∀ u, Tendsto (fun k => I k u ω) atTop (𝓝 (J u ω)) := by
    intro ω hω u
    obtain ⟨k0, hk0⟩ := hgeom ω hω
    obtain ⟨g, -, hg⟩ := continuous_limit_of_geom (fun k => hcontI k ω) k0
      (fun k hk u => hk0 k hk u)
    simp only [hJ, if_pos hω]
    rw [(hg u).limUnder_eq]; exact hg u
  have hJcont : ∀ ω, Continuous (fun t => J t ω) := by
    intro ω
    by_cases hω : ω ∈ G
    · obtain ⟨k0, hk0⟩ := hgeom ω hω
      obtain ⟨g, hgc, hg⟩ := continuous_limit_of_geom (fun k => hcontI k ω) k0
        (fun k hk u => hk0 k hk u)
      have : (fun t => J t ω) = g := funext fun u => tendsto_nhds_unique (hJlim ω hω u) (hg u)
      rw [this]; exact hgc
    · simp only [hJ, if_neg hω]; exact continuous_const
  have hJadapt : StronglyAdapted ℱ J := by
    intro u
    have hconv : Tendsto (fun k => G.indicator (I k u)) atTop (𝓝 (J u)) := by
      rw [tendsto_pi_nhds]; intro ω
      by_cases hω : ω ∈ G
      · simp only [Set.indicator_of_mem hω]; exact hJlim ω hω u
      · simp only [Set.indicator_of_notMem hω, hJ, if_neg hω]; exact tendsto_const_nhds
    exact stronglyMeasurable_of_tendsto _ (fun k =>
      (gSum_stronglyMeasurable hH hNa T _ u).indicator (ℱ.mono (show (0:ℝ≥0) ≤ u from zero_le) _ hG0)) hconv
  refine ⟨J, hJcont, hJadapt, fun η hη => ?_⟩
  obtain ⟨n1, hn1⟩ := hcau η hη
  refine ⟨n1, fun n hn s hs => ?_⟩
  have hJm : ∀ u, Measurable (J u) := fun u => ((hJadapt u).mono (ℱ.le u)).measurable
  have huSm : ∀ s n, Measurable (uSum H N s n) := fun s n =>
    (uSum_stronglyMeasurable hHm hNm s n).measurable
  have hsqint : ∀ s a b, Integrable (fun ω => (uSum H N s a ω - uSum H N s b ω) ^ 2) P := by
    intro s a b
    have hb := (uSum_bdd hHC hNC s a).sub (uSum_bdd hHC hNC s b)
    exact ((hb.mul hb).integrable' (((uSum_stronglyMeasurable hHm hNm s a).sub
      (uSum_stronglyMeasurable hHm hNm s b)).mul ((uSum_stronglyMeasurable hHm hNm s a).sub
      (uSum_stronglyMeasurable hHm hNm s b)))).congr (ae_of_all _ fun ω => by ring)
  have hdyadic : ∀ p l, l ≤ 2 ^ p →
      ∫⁻ ω, ENNReal.ofReal ((uSum H N (d p l) n ω - J (d p l) ω) ^ 2) ∂P ≤ ENNReal.ofReal η := by
    intro p l hl
    rcases Nat.eq_zero_or_pos l with hl0 | hl0
    · have h0 : d p l = 0 := by simp [hd, hl0]
      have hJ0 : ∀ ω, J 0 ω = 0 := by
        intro ω
        by_cases hω : ω ∈ G
        · have h := hJlim ω hω 0
          simp only [hI, gSum_zero] at h
          exact (tendsto_nhds_unique h tendsto_const_nhds)
        · simp [hJ, hω]
      simp [h0, uSum_zero_time, hJ0]
    · refine fatou_sq (X := fun k ω => uSum H N (d p l) n ω - I k (d p l) ω)
        (fun k => (huSm _ _).sub (hImeas k _).measurable) ?_ ?_
      · filter_upwards [hGae] with ω hω
        exact tendsto_const_nhds.sub (hJlim ω hω _)
      · rw [eventually_atTop]
        refine ⟨p + n1, fun k hk => ?_⟩
        have hpk : p ≤ Nk k := (by omega : p ≤ k).trans (hNk_ge' k)
        have hm : n1 ≤ l * 2 ^ (Nk k - p) := by
          have h1 : Nk k - p < 2 ^ (Nk k - p) := Nat.lt_two_pow_self
          have h2 : k ≤ Nk k := hNk_ge' k
          have h3 : 2 ^ (Nk k - p) ≤ l * 2 ^ (Nk k - p) := Nat.le_mul_of_pos_left _ hl0
          omega
        have hpt : ∀ ω, I k (d p l) ω = uSum H N (d p l) (l * 2 ^ (Nk k - p)) ω := by
          intro ω
          simp only [hI, hd]
          rw [← dyadic_cast T l p (Nk k) hpk]
          rw [gSum_grid_point H N T (2 ^ Nk k) (l * 2 ^ (Nk k - p)) (by positivity)
            (by rw [← pow_two_mul_sub p (Nk k) hpk]; exact Nat.mul_le_mul_right _ hl)
            (by positivity) ω]
        simp only [hpt]
        exact lintegral_sq_le_of_integral (hsqint _ _ _)
          (hn1 n hn _ hm _ (grid_le T _ l (by exact_mod_cast hl)))
  obtain ⟨l, hl, hlim⟩ := dyadic_approx T s hT hs
  refine fatou_sq (X := fun j ω => uSum H N (d j (l j)) n ω - J (d j (l j)) ω)
    (fun j => (huSm _ _).sub (hJm _)) (ae_of_all _ fun ω => ?_)
    (Eventually.of_forall fun j => hdyadic j (l j) (hl j))
  exact (((uSum_continuous_time hHc hNc n ω).tendsto s).comp hlim).sub
    (((hJcont ω).tendsto s).comp hlim)

end EthierKurtz.ItoAux


open MeasureTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

@[simp] lemma untopA_coe' (a : ℝ≥0) : ((a : WithTop ℝ≥0)).untopA = a :=
  WithTop.untopD_coe (Classical.arbitrary ℝ≥0) a

/-- First time a real process reaches level `c` (`⊤` if never). -/
noncomputable def hitTime (Z : ℝ≥0 → Ω → ℝ) (c : ℝ) (ω : Ω) : WithTop ℝ≥0 := by
  classical
  exact if ∃ t, c ≤ Z t ω then ((sInf {t | c ≤ Z t ω} : ℝ≥0) : WithTop ℝ≥0) else ⊤

lemma hitTime_le_iff {Z : ℝ≥0 → Ω → ℝ} (hZ : ∀ ω, Continuous (fun t => Z t ω)) (c : ℝ)
    (ω : Ω) (t : ℝ≥0) : hitTime Z c ω ≤ t ↔ ∃ u ≤ t, c ≤ Z u ω := by
  classical
  unfold hitTime
  split_ifs with h
  · have hS : IsClosed {u | c ≤ Z u ω} := isClosed_le continuous_const (hZ ω)
    have hmem : sInf {u | c ≤ Z u ω} ∈ {u | c ≤ Z u ω} :=
      hS.csInf_mem h (OrderBot.bddBelow {u | c ≤ Z u ω})
    rw [WithTop.coe_le_coe]
    constructor
    · intro hle; exact ⟨_, hle, hmem⟩
    · rintro ⟨u, hu, hcu⟩
      exact (csInf_le (OrderBot.bddBelow {u | c ≤ Z u ω}) (show u ∈ {u | c ≤ Z u ω} from hcu)).trans hu
  · simp only [top_le_iff, WithTop.coe_ne_top, false_iff]
    rintro ⟨u, -, hu⟩; exact h ⟨u, hu⟩

lemma lt_of_lt_hitTime {Z : ℝ≥0 → Ω → ℝ} (hZ : ∀ ω, Continuous (fun t => Z t ω)) {c : ℝ}
    {ω : Ω} {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) < hitTime Z c ω) : Z t ω < c := by
  by_contra h
  push Not at h
  exact absurd ((hitTime_le_iff hZ c ω t).mpr ⟨t, le_rfl, h⟩) (not_le.mpr ht)

/-- Before or at the hitting time (if positive) the process is at most `c`. -/
lemma le_of_le_hitTime {Z : ℝ≥0 → Ω → ℝ} (hZ : ∀ ω, Continuous (fun t => Z t ω)) {c : ℝ}
    {ω : Ω} {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) ≤ hitTime Z c ω) (h0 : Z 0 ω ≤ c) :
    Z t ω ≤ c := by
  rcases (ht.lt_or_eq) with h | h
  · exact (lt_of_lt_hitTime hZ h).le
  · -- t is the hitting time; approach from the left
    rcases eq_or_ne t 0 with ht0 | ht0
    · rw [ht0]; exact h0
    · have hlim : Tendsto (fun s : ℝ≥0 => Z s ω) (𝓝[<] t) (𝓝 (Z t ω)) :=
        ((hZ ω).tendsto t).mono_left nhdsWithin_le_nhds
      have hne : (𝓝[<] t).NeBot := by
        rw [← pos_iff_ne_zero] at ht0
        exact nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
      refine le_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (lt_of_lt_hitTime hZ (by rw [← h]; exact_mod_cast hs)).le

/-- The hitting time of a closed upper level by a continuous adapted process is a stopping
time (no right-continuity of the filtration is needed). -/
theorem isStoppingTime_hitTime {ℱ : Filtration ℝ≥0 m0} {Z : ℝ≥0 → Ω → ℝ}
    (hZa : StronglyAdapted ℱ Z) (hZ : ∀ ω, Continuous (fun t => Z t ω)) (c : ℝ) :
    IsStoppingTime ℱ (hitTime Z c) := by
  intro t
  -- dense countable set of times in [0, t]
  let D : {r : ℚ // 0 ≤ r ∧ r ≤ 1} → ℝ≥0 := fun r => t * Real.toNNReal (r.1 : ℝ)
  have hD : ∀ r, D r ≤ t := by
    intro r
    have : Real.toNNReal (r.1 : ℝ) ≤ 1 := Real.toNNReal_le_one.mpr (by exact_mod_cast r.2.2)
    exact mul_le_of_le_one_right bot_le this
  have hset : {ω | hitTime Z c ω ≤ t} =
      ⋂ j : ℕ, ⋃ r, {ω | c - 1 / ((j : ℝ) + 1) < Z (D r) ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    rw [hitTime_le_iff hZ c ω t]
    constructor
    · rintro ⟨u, hu, hcu⟩ j
      have hε : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      -- continuity of r ↦ Z (t * r) at r = u / t
      rcases eq_or_ne t 0 with ht | ht
      · refine ⟨⟨0, le_rfl, zero_le_one⟩, ?_⟩
        have : u = 0 := le_antisymm (ht ▸ hu) bot_le
        simp only [D, ht, zero_mul]
        rw [this] at hcu; linarith
      · have hcont : Continuous (fun x : ℝ => Z (t * Real.toNNReal x) ω) :=
          (hZ ω).comp (continuous_const.mul continuous_real_toNNReal)
        set x0 : ℝ := (u : ℝ) / t
        have hx0 : t * Real.toNNReal x0 = u := by
          have htpos : (0 : ℝ) < t := by positivity
          apply NNReal.eq
          rw [NNReal.coe_mul, Real.coe_toNNReal', max_eq_left (show 0 ≤ x0 from div_nonneg u.2 t.2)]
          simp only [x0]
          field_simp
        have hx01 : x0 ∈ Set.Icc (0 : ℝ) 1 := by
          refine ⟨div_nonneg u.2 t.2, ?_⟩
          rw [div_le_one (by positivity)]; exact_mod_cast hu
        -- find rational r ∈ [0,1] near x0
        have hU : {x : ℝ | c - 1 / ((j : ℝ) + 1) < Z (t * Real.toNNReal x) ω} ∈ 𝓝 x0 := by
          apply (isOpen_lt continuous_const hcont).mem_nhds
          simp only [Set.mem_ofPred_eq, hx0]; linarith
        -- rationals in [0,1] are dense in [0,1]
        have hcl : x0 ∈ closure ((fun q : ℚ => (q : ℝ)) '' {q : ℚ | 0 ≤ q ∧ q ≤ 1}) := by
          have : (fun q : ℚ => (q : ℝ)) '' {q : ℚ | 0 ≤ q ∧ q ≤ 1} =
              Set.range ((↑) : ℚ → ℝ) ∩ Set.Icc 0 1 := by
            ext y; constructor
            · rintro ⟨q, hq, rfl⟩
              exact ⟨⟨q, rfl⟩, show (0:ℝ) ≤ (q:ℝ) by exact_mod_cast hq.1,
                show (q:ℝ) ≤ 1 by exact_mod_cast hq.2⟩
            · rintro ⟨⟨q, rfl⟩, h1, h2⟩
              exact ⟨q, (⟨by exact_mod_cast h1, by exact_mod_cast h2⟩ : 0 ≤ q ∧ q ≤ 1), rfl⟩
          rw [this]
          have h1 : Set.Ioo (0:ℝ) 1 ⊆ closure (Set.range ((↑) : ℚ → ℝ) ∩ Set.Icc 0 1) :=
            fun y hy => closure_mono (fun z (hz : z ∈ Set.Ioo (0:ℝ) 1 ∩ Set.range ((↑) : ℚ → ℝ)) =>
              (⟨hz.2, Set.Ioo_subset_Icc_self hz.1⟩ : z ∈ Set.range ((↑) : ℚ → ℝ) ∩ Set.Icc 0 1))
              (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo hy)
          have h2 : Set.Icc (0:ℝ) 1 ⊆ closure (Set.range ((↑) : ℚ → ℝ) ∩ Set.Icc 0 1) := by
            intro y hy
            rw [← closure_Ioo (zero_ne_one' ℝ)] at hy
            exact closure_minimal h1 isClosed_closure hy
          exact h2 hx01
        obtain ⟨y, hyU, ⟨q, hq, rfl⟩⟩ := mem_closure_iff_nhds.mp hcl _ hU
        refine ⟨⟨q, hq⟩, ?_⟩
        exact hyU
    · intro h
      -- compactness: maximum of Z on [0, t]
      obtain ⟨u, hu, humax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMaxOn
        (Set.nonempty_Icc.mpr bot_le) (hZ ω).continuousOn
      refine ⟨u, hu.2, ?_⟩
      by_contra hlt
      push Not at hlt
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      obtain ⟨r, hr⟩ := h j
      have := humax ⟨bot_le, hD r⟩
      simp only [Set.mem_ofPred_eq] at this
      linarith
  rw [hset]
  refine MeasurableSet.iInter fun j => MeasurableSet.iUnion fun r => ?_
  exact measurableSet_lt measurable_const (((hZa (D r)).mono (ℱ.mono (hD r))).measurable)

end EthierKurtz.ItoAux


open MeasureTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Dyadic upper approximation of a random time. -/
noncomputable def dyUp (m : ℕ) (σ : Ω → WithTop ℝ≥0) : Ω → WithTop ℝ≥0 := fun ω =>
  (σ ω).map (fun x => ((⌈(2 : ℝ≥0) ^ m * x⌉₊ : ℕ) : ℝ≥0) / 2 ^ m)

lemma dyUp_coe (m : ℕ) (σ : Ω → WithTop ℝ≥0) (ω : Ω) (x : ℝ≥0) (h : σ ω = x) :
    dyUp m σ ω = (((⌈(2 : ℝ≥0) ^ m * x⌉₊ : ℕ) : ℝ≥0) / 2 ^ m : ℝ≥0) := by
  simp only [dyUp, h]; rfl

lemma dyUp_top (m : ℕ) (σ : Ω → WithTop ℝ≥0) (ω : Ω) (h : σ ω = ⊤) : dyUp m σ ω = ⊤ := by
  simp [dyUp, h]

lemma le_ceil_div (m : ℕ) (x : ℝ≥0) : x ≤ ((⌈(2 : ℝ≥0) ^ m * x⌉₊ : ℕ) : ℝ≥0) / 2 ^ m := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact Nat.le_ceil _

lemma ceil_div_le (m : ℕ) (x : ℝ≥0) :
    ((⌈(2 : ℝ≥0) ^ m * x⌉₊ : ℕ) : ℝ≥0) / 2 ^ m ≤ x + 1 / 2 ^ m := by
  rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity), mul_comm]
  exact (Nat.ceil_lt_add_one (by positivity)).le

lemma le_dyUp (m : ℕ) (σ : Ω → WithTop ℝ≥0) (ω : Ω) : σ ω ≤ dyUp m σ ω := by
  cases h : σ ω with
  | top => rw [dyUp_top m σ ω h]
  | coe x => rw [dyUp_coe m σ ω x h]; exact_mod_cast le_ceil_div m x

lemma ceil_div_le_iff (m : ℕ) (x t : ℝ≥0) :
    ((⌈(2 : ℝ≥0) ^ m * x⌉₊ : ℕ) : ℝ≥0) / 2 ^ m ≤ t ↔
      x ≤ ((⌊(2 : ℝ≥0) ^ m * t⌋₊ : ℕ) : ℝ≥0) / 2 ^ m := by
  have h2 : (0 : ℝ≥0) < 2 ^ m := by positivity
  rw [div_le_iff₀ h2, le_div_iff₀ h2, mul_comm t, mul_comm x]
  constructor
  · intro h
    have h1 : ⌈(2 : ℝ≥0) ^ m * x⌉₊ ≤ ⌊(2 : ℝ≥0) ^ m * t⌋₊ := Nat.le_floor h
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  · intro h
    have h1 : ⌈(2 : ℝ≥0) ^ m * x⌉₊ ≤ ⌊(2 : ℝ≥0) ^ m * t⌋₊ := Nat.ceil_le.mpr h
    exact (by exact_mod_cast h1 : (⌈(2 : ℝ≥0) ^ m * x⌉₊ : ℝ≥0) ≤ ⌊(2 : ℝ≥0) ^ m * t⌋₊).trans
      (Nat.floor_le (by positivity))

lemma floor_div_le (m : ℕ) (t : ℝ≥0) : ((⌊(2 : ℝ≥0) ^ m * t⌋₊ : ℕ) : ℝ≥0) / 2 ^ m ≤ t := by
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact Nat.floor_le (by positivity)

lemma isStoppingTime_dyUp {ℱ : Filtration ℝ≥0 m0} {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime ℱ σ) (m : ℕ) : IsStoppingTime ℱ (dyUp m σ) := by
  intro t
  have : {ω | dyUp m σ ω ≤ t} =
      {ω | σ ω ≤ (((⌊(2 : ℝ≥0) ^ m * t⌋₊ : ℕ) : ℝ≥0) / 2 ^ m : ℝ≥0)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    cases h : σ ω with
    | top =>
      rw [dyUp_top m σ ω h]
      constructor <;> intro hh <;> exact absurd (top_le_iff.mp hh) WithTop.coe_ne_top.symm.symm
    | coe x =>
      rw [dyUp_coe m σ ω x h, WithTop.coe_le_coe, WithTop.coe_le_coe]
      exact ceil_div_le_iff m x t
  rw [this]
  exact ℱ.mono (floor_div_le m t) _ (hσ _)

lemma countable_range_dyUp (m : ℕ) (σ : Ω → WithTop ℝ≥0) : (Set.range (dyUp m σ)).Countable := by
  refine ((Set.countable_range (fun n : ℕ => ((n : ℝ≥0) / 2 ^ m : ℝ≥0))).image
    (fun x : ℝ≥0 => (x : WithTop ℝ≥0))).union (Set.countable_singleton ⊤) |>.mono ?_
  rintro _ ⟨ω, rfl⟩
  cases h : σ ω with
  | top => right; exact dyUp_top m σ ω h
  | coe x => left; exact ⟨_, ⟨_, rfl⟩, (dyUp_coe m σ ω x h).symm⟩

lemma tendsto_dyUp (σ : Ω → WithTop ℝ≥0) (ω : Ω) (x : ℝ≥0) (h : σ ω = x) :
    Tendsto (fun m => (dyUp m σ ω).untopA) atTop (𝓝 x) := by
  have e : ∀ m, (dyUp m σ ω).untopA = ((⌈(2 : ℝ≥0) ^ m * x⌉₊ : ℕ) : ℝ≥0) / 2 ^ m := by
    intro m; rw [dyUp_coe m σ ω x h]; exact WithTop.untopD_coe _ _
  simp_rw [e]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (le_ceil_div · x)
    (ceil_div_le · x)
  have : Tendsto (fun m : ℕ => (1 : ℝ≥0) / 2 ^ m) atTop (𝓝 0) := by
    simp only [one_div, ← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  simpa using tendsto_const_nhds.add this


variable {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 m0}

@[simp] lemma untopA_coe_nn (a : ℝ≥0) : ((a : WithTop ℝ≥0)).untopA = a :=
  WithTop.untopD_coe _ a

lemma untopA_min_coe (y c : ℝ≥0) :
    (min (y : WithTop ℝ≥0) (c : WithTop ℝ≥0)).untopA = min y c := by
  rw [← WithTop.coe_min, untopA_coe_nn]

/-- Convergence of the dyadic approximations of a stopped continuous martingale, at a fixed
time, in `L¹` (hence also integrability of the limit). -/
lemma stoppedValue_dyUp_L1 {Y : ℝ≥0 → Ω → ℝ} (hY : Martingale Y ℱ P)
    (hYc : ∀ ω, Continuous (fun t => Y t ω)) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime ℱ σ) (c : ℝ≥0) :
    Integrable (stoppedProcess Y σ c) P ∧
      ∀ A : Set Ω, Tendsto (fun m => ∫ ω in A,
        stoppedValue Y (fun ω => min (dyUp m σ ω) (c : WithTop ℝ≥0)) ω ∂P) atTop
          (𝓝 (∫ ω in A, stoppedProcess Y σ c ω ∂P)) := by
  set τ : ℕ → Ω → WithTop ℝ≥0 := fun m ω => min (dyUp m σ ω) (c : WithTop ℝ≥0) with hτ
  have hτst : ∀ m, IsStoppingTime ℱ (τ m) := fun m => (isStoppingTime_dyUp hσ m).min_const c
  have hτle : ∀ m ω, τ m ω ≤ c := fun m ω => min_le_right _ _
  have hτcount : ∀ m, (Set.range (τ m)).Countable := by
    intro m
    refine ((countable_range_dyUp m σ).image (fun x => min x (c : WithTop ℝ≥0))).mono ?_
    rintro _ ⟨ω, rfl⟩; exact ⟨dyUp m σ ω, ⟨ω, rfl⟩, rfl⟩
  set f : ℕ → Ω → ℝ := fun m => stoppedValue Y (τ m) with hf
  set g : Ω → ℝ := stoppedProcess Y σ c with hg
  have hcond : ∀ m, f m =ᵐ[P] P[Y c | (hτst m).measurableSpace] := fun m =>
    hY.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hτst m) (hτle m) (hτcount m)
  have hUI : UniformIntegrable f 1 P :=
    ((hY.integrable c).uniformIntegrable_condExp (fun m => (hτst m).measurableSpace_le)).ae_eq
      (fun m => (hcond m).symm)
  have hlim : ∀ ω, Tendsto (fun m => f m ω) atTop (𝓝 (g ω)) := by
    intro ω
    simp only [hf, hg, stoppedValue, stoppedProcess, hτ]
    cases h : σ ω with
    | top =>
      simp only [dyUp_top _ σ ω h, min_eq_right le_top]
      rw [min_eq_left le_top]
      exact tendsto_const_nhds
    | coe x =>
      have h1 := tendsto_dyUp σ ω x h
      have e : ∀ m, (min (dyUp m σ ω) (c : WithTop ℝ≥0)).untopA =
          min ((dyUp m σ ω).untopA) c := by
        intro m; rw [dyUp_coe m σ ω x h, untopA_min_coe, untopA_coe_nn]
      have h2 : Tendsto (fun m => (min (dyUp m σ ω) (c : WithTop ℝ≥0)).untopA) atTop
          (𝓝 (min x c)) := by
        simp_rw [e]; exact h1.min tendsto_const_nhds
      rw [min_comm, untopA_min_coe]
      exact ((hYc ω).tendsto _).comp h2
  have hfm : ∀ m, AEStronglyMeasurable (f m) P := fun m => hUI.1 m
  have hgmem : MemLp g 1 P := hUI.memLp_of_tendstoInMeasure
    (tendstoInMeasure_of_tendsto_ae hfm (ae_of_all _ hlim))
  have hL1 := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hfm hgmem hUI.2.1
    (ae_of_all _ hlim)
  refine ⟨memLp_one_iff_integrable.mp hgmem, fun A => ?_⟩
  refine tendsto_setIntegral_of_L1 g hgmem.1 (Eventually.of_forall fun m =>
    memLp_one_iff_integrable.mp (hUI.memLp m)) ?_ A
  simp_rw [← eLpNorm_one_eq_lintegral_enorm]
  exact hL1


lemma integrable_stoppedValue_cr {Y : ℝ≥0 → Ω → ℝ} (hY : Martingale Y ℱ P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {n : ℝ≥0} (hτle : ∀ ω, τ ω ≤ n)
    (hc : (Set.range τ).Countable) : Integrable (stoppedValue Y τ) P :=
  integrable_condExp.congr
    (hY.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range hτ hτle hc).symm

/-- Optional sampling between a constant time and a later bounded countable-range time. -/
lemma setIntegral_stoppedValue_eq {Y : ℝ≥0 → Ω → ℝ} (hY : Martingale Y ℱ P)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime ℱ ρ) {a b : ℝ≥0} (haρ : ∀ ω, (a : WithTop ℝ≥0) ≤ ρ ω)
    (hρb : ∀ ω, ρ ω ≤ b) (hc : (Set.range ρ).Countable) {A : Set Ω}
    (hA : MeasurableSet[ℱ a] A) :
    ∫ ω in A, stoppedValue Y ρ ω ∂P = ∫ ω in A, Y a ω ∂P := by
  have hconst : IsStoppingTime ℱ (fun _ : Ω => (a : WithTop ℝ≥0)) := isStoppingTime_const ℱ a
  have h := hY.stoppedValue_ae_eq_condExp_of_le_of_countable_range hρ hconst haρ hρb hc
    (by
      refine (Set.countable_singleton (a : WithTop ℝ≥0)).mono ?_
      rintro _ ⟨ω, rfl⟩; rfl)
  rw [IsStoppingTime.measurableSpace_const] at h
  have hint := integrable_stoppedValue_cr hY hρ hρb hc
  rw [← setIntegral_condExp (ℱ.le a) hint hA]
  refine setIntegral_congr_ae (ℱ.le a A hA) ?_
  filter_upwards [h] with ω hω _
  rw [← hω]; rfl

/-- **Optional stopping in continuous time**: a martingale with continuous paths stopped at a
stopping time is a martingale (no right-continuity of the filtration is needed). -/
theorem martingale_stoppedProcess_of_continuous {Y : ℝ≥0 → Ω → ℝ} (hY : Martingale Y ℱ P)
    (hYc : ∀ ω, Continuous (fun t => Y t ω)) {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) :
    Martingale (stoppedProcess Y σ) ℱ P := by
  have hadapt : StronglyAdapted ℱ (stoppedProcess Y σ) :=
    (hY.stronglyAdapted.isStronglyProgressive_of_continuous hYc).stronglyAdapted_stoppedProcess hσ
  refine ⟨hadapt, fun a b hab => ?_⟩
  obtain ⟨hib, hlimb⟩ := stoppedValue_dyUp_L1 hY hYc hσ b
  obtain ⟨hia, hlima⟩ := stoppedValue_dyUp_L1 hY hYc hσ a
  have key : ∀ A, MeasurableSet[ℱ a] A →
      ∫ ω in A, stoppedProcess Y σ b ω ∂P = ∫ ω in A, stoppedProcess Y σ a ω ∂P := by
    intro A hA
    have heq : ∀ m, ∫ ω in A, stoppedValue Y (fun ω => min (dyUp m σ ω) (b : WithTop ℝ≥0)) ω ∂P =
        ∫ ω in A, stoppedValue Y (fun ω => min (dyUp m σ ω) (a : WithTop ℝ≥0)) ω ∂P := by
      intro m
      have hd := isStoppingTime_dyUp hσ m
      have hdc := countable_range_dyUp m σ
      set τb : Ω → WithTop ℝ≥0 := fun ω => min (dyUp m σ ω) (b : WithTop ℝ≥0)
      set τa : Ω → WithTop ℝ≥0 := fun ω => min (dyUp m σ ω) (a : WithTop ℝ≥0)
      set ρ : Ω → WithTop ℝ≥0 := fun ω => max (τb ω) (a : WithTop ℝ≥0)
      have hτb : IsStoppingTime ℱ τb := hd.min_const b
      have hτa : IsStoppingTime ℱ τa := hd.min_const a
      have hρ : IsStoppingTime ℱ ρ := hτb.max_const a
      have hcnt : ∀ c : ℝ≥0, (Set.range (fun ω => min (dyUp m σ ω) (c : WithTop ℝ≥0))).Countable :=
        fun c => (hdc.image (fun x => min x (c : WithTop ℝ≥0))).mono (by
          rintro _ ⟨ω, rfl⟩; exact ⟨dyUp m σ ω, ⟨ω, rfl⟩, rfl⟩)
      have hρc : (Set.range ρ).Countable :=
        ((hcnt b).image (fun x => max x (a : WithTop ℝ≥0))).mono (by
          rintro _ ⟨ω, rfl⟩; exact ⟨τb ω, ⟨ω, rfl⟩, rfl⟩)
      have hρb : ∀ ω, ρ ω ≤ b := fun ω => max_le (min_le_right _ _) (by exact_mod_cast hab)
      have haρ : ∀ ω, (a : WithTop ℝ≥0) ≤ ρ ω := fun ω => le_max_right _ _
      have hib' := integrable_stoppedValue_cr hY hτb (fun ω => min_le_right _ _) (hcnt b)
      have hia' := integrable_stoppedValue_cr hY hτa (fun ω => min_le_right _ _) (hcnt a)
      have hiρ := integrable_stoppedValue_cr hY hρ hρb hρc
      have hpt : ∀ ω, stoppedValue Y τb ω - stoppedValue Y τa ω = stoppedValue Y ρ ω - Y a ω := by
        intro ω
        simp only [stoppedValue, τb, τa, ρ]
        rcases le_or_gt (dyUp m σ ω) (a : WithTop ℝ≥0) with h | h
        · have hb' : dyUp m σ ω ≤ (b : WithTop ℝ≥0) := h.trans (by exact_mod_cast hab)
          rw [min_eq_left hb', min_eq_left h, max_eq_right h, sub_self]
          exact (sub_eq_zero.mpr rfl).symm
        · have h1 : (a : WithTop ℝ≥0) ≤ min (dyUp m σ ω) (b : WithTop ℝ≥0) :=
            le_min h.le (by exact_mod_cast hab)
          rw [min_eq_right h.le, max_eq_left h1]; rfl
      have h1 : ∫ ω in A, (stoppedValue Y τb ω - stoppedValue Y τa ω) ∂P = 0 := by
        simp_rw [hpt]
        rw [integral_sub hiρ.integrableOn (hY.integrable a).integrableOn,
          setIntegral_stoppedValue_eq hY hρ haρ hρb hρc hA, sub_self]
      rw [integral_sub hib'.integrableOn hia'.integrableOn] at h1
      linarith
    exact tendsto_nhds_unique (hlimb A) ((hlima A).congr (fun m => (heq m).symm))
  exact (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le a) hib (fun s _ _ => hia.integrableOn)
    (fun s hs _ => (key s hs).symm) (hadapt a).aestronglyMeasurable).symm

end EthierKurtz.ItoAux


open MeasureTheory Filter Finset ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

lemma stoppedProcess_coe_eq {Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω} {x : ℝ≥0}
    (h : τ ω = x) (t : ℝ≥0) : stoppedProcess Y τ t ω = Y (min t x) ω := by
  simp only [stoppedProcess, h]
  rw [← WithTop.coe_min]; rfl

lemma stoppedProcess_top_eq {Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω}
    (h : τ ω = ⊤) (t : ℝ≥0) : stoppedProcess Y τ t ω = Y t ω := by
  simp only [stoppedProcess, h, min_top_right]; rfl

lemma continuous_stoppedProcess {Y : ℝ≥0 → Ω → ℝ} (hYc : ∀ ω, Continuous (fun t => Y t ω))
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) : Continuous (fun t => stoppedProcess Y τ t ω) := by
  cases h : τ ω with
  | top => simp_rw [stoppedProcess_top_eq h]; exact hYc ω
  | coe x =>
    simp_rw [stoppedProcess_coe_eq h]
    exact (hYc ω).comp (continuous_id.min continuous_const)

lemma stoppedProcess_of_lt {Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω} {t : ℝ≥0}
    (h : (t : WithTop ℝ≥0) ≤ τ ω) : stoppedProcess Y τ t ω = Y t ω := by
  simp only [stoppedProcess, min_eq_left h]; rfl

end EthierKurtz.ItoAux


open MeasureTheory Filter Finset ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- With a complete measure and null sets in `ℱ 0`, a function a.e. equal to an
`ℱ t`-measurable one is `ℱ t`-measurable. -/
lemma stronglyMeasurable_of_ae_eq {P : Measure Ω} [P.IsComplete] {ℱ : Filtration ℝ≥0 m0}
    (hcomplete : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) {t : ℝ≥0}
    {f g : Ω → ℝ} (hg : StronglyMeasurable[ℱ t] g) (hfg : f =ᵐ[P] g) :
    StronglyMeasurable[ℱ t] f := by
  have hnull : ∀ s : Set Ω, P s = 0 → MeasurableSet[ℱ t] s := fun s hs =>
    ℱ.mono (show (0:ℝ≥0) ≤ t from bot_le) _ (hcomplete s (NullMeasurableSet.of_null hs).measurable_of_complete hs)
  set D := {ω | f ω ≠ g ω} with hD
  have hDnull : P D = 0 := hfg
  refine Measurable.stronglyMeasurable ?_
  intro B hB
  have : f ⁻¹' B = (g ⁻¹' B \ D) ∪ (f ⁻¹' B ∩ D) := by
    ext ω
    by_cases h : ω ∈ D
    · simp [h]
    · have : f ω = g ω := by simpa [hD] using h
      simp [h, this]
  rw [this]
  exact ((hg.measurable hB).diff (hnull D hDnull)).union
    (hnull _ (measure_mono_null Set.inter_subset_right hDnull))


/-- Shifting a source local martingale to start at zero. -/
lemma localMart_shift {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 m0}
    {M : ℝ≥0 → Ω → ℝ} (hMa : Adapted ℱ M) (hMl : IsSourceLocalMartingale P ℱ M) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence ℱ τ P ∧
      ∀ n, Martingale (stoppedProcess (fun t ω => M t ω - M 0 ω) (τ n)) ℱ P := by
  obtain ⟨τ, hτ, hmart⟩ := hMl
  refine ⟨τ, hτ, fun n => ?_⟩
  have hM0 : StronglyMeasurable[ℱ ⊥] (M 0) := (hMa 0).stronglyMeasurable
  have hM0i : Integrable (M 0) P := by
    have := (hmart 0).integrable 0
    refine this.congr (ae_of_all _ fun ω => ?_)
    simp only [stoppedProcess]
    rw [min_eq_left (by simp : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ τ 0 ω)]; rfl
  have hc := martingale_const_fun ℱ P hM0 hM0i
  have : stoppedProcess (fun t ω => M t ω - M 0 ω) (τ n) =
      stoppedProcess M (τ n) - fun _ => M 0 := by
    funext t ω; simp [stoppedProcess]
  rw [this]
  exact (hmart n).sub hc


lemma denseRange_rat_nnreal : DenseRange (fun q : ℚ => Real.toNNReal q) := by
  have hs : Function.Surjective Real.toNNReal := fun x => ⟨x, Real.toNNReal_coe⟩
  exact hs.denseRange.comp Rat.denseRange_cast continuous_real_toNNReal

lemma le_of_le_hitTime' {Z : ℝ≥0 → Ω → ℝ} (hZ : ∀ ω, Continuous (fun t => Z t ω)) {c : ℝ}
    {ω : Ω} {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) ≤ hitTime Z c ω) (ht0 : t ≠ 0) :
    Z t ω ≤ c := by
  rcases (ht.lt_or_eq) with h | h
  · exact (lt_of_lt_hitTime hZ h).le
  · have hlim : Tendsto (fun s : ℝ≥0 => Z s ω) (𝓝[<] t) (𝓝 (Z t ω)) :=
      ((hZ ω).tendsto t).mono_left nhdsWithin_le_nhds
    have hne : (𝓝[<] t).NeBot := by
      rw [← pos_iff_ne_zero] at ht0
      exact nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (lt_of_lt_hitTime hZ (by rw [← h]; exact_mod_cast hs)).le

lemma hitTime_mono {Z : ℝ≥0 → Ω → ℝ} (hZ : ∀ ω, Continuous (fun t => Z t ω)) {c c' : ℝ}
    (hcc : c ≤ c') (ω : Ω) : hitTime Z c ω ≤ hitTime Z c' ω := by
  classical
  cases h : hitTime Z c' ω with
  | top => exact le_top
  | coe x =>
    have := (hitTime_le_iff hZ c' ω x).mp (le_of_eq h)
    obtain ⟨u, hu, hcu⟩ := this
    exact (hitTime_le_iff hZ c ω x).mpr ⟨u, hu, hcc.trans hcu⟩

/-- For a continuous process, the hitting times of increasing levels eventually exceed any
fixed time. -/
lemma eventually_lt_hitTime {Z : ℝ≥0 → Ω → ℝ} (hZ : ∀ ω, Continuous (fun t => Z t ω))
    (ω : Ω) (s : ℝ≥0) : ∀ᶠ k : ℕ in atTop, (s : WithTop ℝ≥0) < hitTime Z k ω := by
  obtain ⟨u, hu, humax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := s)).exists_isMaxOn
    (Set.nonempty_Icc.mpr bot_le) (hZ ω).continuousOn
  obtain ⟨k0, hk0⟩ := exists_nat_gt (Z u ω)
  refine eventually_atTop.mpr ⟨k0, fun k hk => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨v, hv, hkv⟩ := (hitTime_le_iff hZ k ω s).mp hcon
  have h1 := humax ⟨bot_le, hv⟩
  simp only [Set.mem_ofPred_eq] at h1
  have : (k0 : ℝ) ≤ k := by exact_mod_cast hk
  linarith


/-- **Existence of the continuous stochastic integral** of a continuous adapted integrand
against a continuous source local martingale: uniform-partition Itô sums converge in
probability at every time to a continuous adapted process. -/
theorem exists_cont_integral {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
    {ℱ : Filtration ℝ≥0 m0}
    (hcomplete : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {M H : ℝ≥0 → Ω → ℝ} (hMc : ∀ ω, Continuous (fun t => M t ω)) (hMa : Adapted ℱ M)
    (hMl : IsSourceLocalMartingale P ℱ M) (hHc : ∀ ω, Continuous (fun t => H t ω))
    (hHa : Adapted ℱ H) :
    ∃ J : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (fun t => J t ω)) ∧ Adapted ℱ J ∧
      ∀ s, TendstoInMeasure P (fun n => uSum H M s n) atTop (J s) := by
  classical
  obtain ⟨τ, hτ, hmart⟩ := localMart_shift hMa hMl
  set M' : ℝ≥0 → Ω → ℝ := fun t ω => M t ω - M 0 ω with hM'
  have hM'c : ∀ ω, Continuous (fun t => M' t ω) := fun ω => (hMc ω).sub continuous_const
  have hM'a : StronglyAdapted ℱ M' := fun t =>
    (hMa t).stronglyMeasurable.sub ((hMa 0).stronglyMeasurable.mono (ℱ.mono bot_le))
  have hHa' : StronglyAdapted ℱ H := fun t => (hHa t).stronglyMeasurable
  have hsum : ∀ s n ω, uSum H M s n ω = uSum H M' s n ω := by
    intro s n ω; unfold uSum
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hM']; ring
  set Z : ℝ≥0 → Ω → ℝ := fun t ω => ‖M' t ω‖ ⊔ ‖H t ω‖ with hZ
  have hZc : ∀ ω, Continuous (fun t => Z t ω) := fun ω =>
    ((hM'c ω).norm).sup ((hHc ω).norm)
  have hZa : StronglyAdapted ℱ Z := fun t =>
    ((continuous_norm.comp continuous_fst).sup (continuous_norm.comp continuous_snd)
      ).comp_stronglyMeasurable ((hM'a t).prodMk (hHa' t))
  set σ : ℕ → Ω → WithTop ℝ≥0 := fun k => hitTime Z k with hσ
  have hσst : ∀ k, IsStoppingTime ℱ (σ k) := fun k => isStoppingTime_hitTime hZa hZc k
  set ρ : ℕ → Ω → WithTop ℝ≥0 := fun k ω => min (σ k ω) (τ k ω) with hρ
  have hρst : ∀ k, IsStoppingTime ℱ (ρ k) := fun k => (hσst k).min (hτ.isStoppingTime k)
  set N : ℕ → ℝ≥0 → Ω → ℝ := fun k => stoppedProcess M' (ρ k) with hN
  have hNmart : ∀ k, Martingale (N k) ℱ P := by
    intro k
    have h1 := martingale_stoppedProcess_of_continuous (hmart k)
      (continuous_stoppedProcess hM'c (τ k)) (hσst k)
    rw [stoppedProcess_stoppedProcess] at h1
    exact h1
  have hNc : ∀ k ω, Continuous (fun t => N k t ω) := fun k ω =>
    continuous_stoppedProcess hM'c _ ω
  have hZM : ∀ t ω, |M' t ω| ≤ Z t ω := fun t ω => by
    simp only [hZ, ← Real.norm_eq_abs]; exact le_sup_left
  have hZH : ∀ t ω, |H t ω| ≤ Z t ω := fun t ω => by
    simp only [hZ, ← Real.norm_eq_abs]; exact le_sup_right
  have hρσ : ∀ k ω, ρ k ω ≤ σ k ω := fun k ω => min_le_left _ _
  have hNb : ∀ (k : ℕ) t ω, |N k t ω| ≤ (k : ℝ) := by
    intro k t ω
    cases h : ρ k ω with
    | top =>
      have hσt : σ k ω = ⊤ := top_le_iff.mp (h ▸ hρσ k ω)
      simp only [hN]
      rw [stoppedProcess_top_eq h]
      have : (t : WithTop ℝ≥0) < hitTime Z k ω := by
        rw [show hitTime Z k ω = σ k ω from rfl, hσt]; exact WithTop.coe_lt_top t
      exact (hZM t ω).trans (lt_of_lt_hitTime hZc this).le
    | coe x =>
      simp only [hN]
      rw [stoppedProcess_coe_eq h]
      rcases eq_or_ne (min t x) 0 with h0 | h0
      · rw [h0]; simp [hM']
      · have hle : ((min t x : ℝ≥0) : WithTop ℝ≥0) ≤ hitTime Z k ω := by
          have : ((min t x : ℝ≥0) : WithTop ℝ≥0) ≤ ρ k ω := by
            rw [h]; exact_mod_cast min_le_right t x
          exact this.trans (hρσ k ω)
        exact (hZM _ ω).trans (le_of_le_hitTime' hZc hle h0)
  set Hk : ℕ → ℝ≥0 → Ω → ℝ := fun k t ω => max (-(k : ℝ)) (min (k : ℝ) (H t ω)) with hHk
  have hHkc : ∀ k ω, Continuous (fun t => Hk k t ω) := fun k ω =>
    continuous_const.max (continuous_const.min (hHc ω))
  have hHka : ∀ k, StronglyAdapted ℱ (Hk k) := fun k t =>
    (measurable_const.max (measurable_const.min (hHa t))).stronglyMeasurable
  have hHkb : ∀ (k : ℕ) t ω, |Hk k t ω| ≤ (k : ℝ) := by
    intro k t ω
    simp only [hHk]
    rw [abs_le]; constructor
    · exact le_max_left _ _
    · exact max_le (by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith) (min_le_left _ _)
  have hagree : ∀ k (s : ℝ≥0) n ω, (s : WithTop ℝ≥0) < ρ k ω →
      uSum H M s n ω = uSum (Hk k) (N k) s n ω := by
    intro k s n ω hs
    rw [hsum]
    have hpt : ∀ t : ℝ≥0, t ≤ s → M' t ω = N k t ω ∧ H t ω = Hk k t ω := by
      intro t ht
      have hts : (t : WithTop ℝ≥0) < ρ k ω := lt_of_le_of_lt (by exact_mod_cast ht) hs
      refine ⟨(stoppedProcess_of_lt hts.le).symm, ?_⟩
      have hZt : Z t ω < k := lt_of_lt_hitTime hZc (hts.trans_le (hρσ k ω))
      have hH : |H t ω| < k := (hZH t ω).trans_lt hZt
      rw [abs_lt] at hH
      simp only [hHk]
      rw [min_eq_right hH.2.le, max_eq_right hH.1.le]
    unfold uSum
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have h1 : (j : ℝ≥0) * s / n ≤ s := grid_le s n j hj'.le
    have h2 : ((j : ℝ≥0) + 1) * s / n ≤ s := by exact_mod_cast grid_le s n (j + 1) hj'
    rw [(hpt _ h1).1, (hpt _ h1).2, (hpt _ h2).1]
  -- bounded-case integrals
  set T : ℕ → ℝ≥0 := fun k => (k : ℝ≥0) + 1 with hT
  have hbdd : ∀ k : ℕ, ∃ J : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (fun t => J t ω)) ∧
      StronglyAdapted ℱ J ∧ ∀ η > 0, ∃ n0, ∀ n ≥ n0, ∀ s ≤ T k,
        ∫⁻ ω, ENNReal.ofReal ((uSum (Hk k) (N k) s n ω - J s ω) ^ 2) ∂P ≤ ENNReal.ofReal η :=
    fun k => exists_cont_integral_bdd hcomplete (hNmart k) (hNb k) (hNc k) (hHka k) (hHkb k)
      (hHkc k) (T k) (by positivity)
  choose Jk hJkc hJka hJkL2 using hbdd
  have hJkm : ∀ k s, Measurable (Jk k s) := fun k s => ((hJka k s).mono (ℱ.le s)).measurable
  have hHkm : ∀ k t, StronglyMeasurable (Hk k t) := fun k t => (hHka k t).mono (ℱ.le t)
  have hNm : ∀ k t, StronglyMeasurable (N k t) := fun k t =>
    ((hNmart k).stronglyAdapted t).mono (ℱ.le t)
  have hρmeas : ∀ k (s : ℝ≥0), MeasurableSet {ω | (s : WithTop ℝ≥0) < ρ k ω} := by
    intro k s
    have e : {ω | (s : WithTop ℝ≥0) < ρ k ω} = {ω | ρ k ω ≤ s}ᶜ := by
      ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    rw [e]; exact (ℱ.le s _ ((hρst k) s)).compl
  -- consistency at a fixed time
  have hcons : ∀ k k' (s : ℝ≥0), s ≤ T k → s ≤ T k' → ∀ᵐ ω ∂P,
      ((s : WithTop ℝ≥0) < ρ k ω ∧ (s : WithTop ℝ≥0) < ρ k' ω) → Jk k s ω = Jk k' s ω := by
    intro k k' s hsk hsk'
    set E : Set Ω := {ω | (s : WithTop ℝ≥0) < ρ k ω ∧ (s : WithTop ℝ≥0) < ρ k' ω} with hE
    have hEm : MeasurableSet E := (hρmeas k s).inter (hρmeas k' s)
    set F : Ω → ℝ≥0∞ := E.indicator (fun ω => ENNReal.ofReal ((Jk k s ω - Jk k' s ω) ^ 2))
      with hF
    have hFm : Measurable F :=
      (((hJkm k s).sub (hJkm k' s)).pow_const 2).ennreal_ofReal.indicator hEm
    have hF0 : ∫⁻ ω, F ω ∂P = 0 := by
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) (zero_le)
      obtain ⟨n1, hn1⟩ := hJkL2 k ((ε : ℝ) / 4) (by positivity)
      obtain ⟨n2, hn2⟩ := hJkL2 k' ((ε : ℝ) / 4) (by positivity)
      have h1 := hn1 (max n1 n2) (le_max_left _ _) s hsk
      have h2 := hn2 (max n1 n2) (le_max_right _ _) s hsk'
      set n := max n1 n2
      calc ∫⁻ ω, F ω ∂P ≤ ∫⁻ ω, (2 * ENNReal.ofReal ((uSum (Hk k) (N k) s n ω - Jk k s ω) ^ 2) +
            2 * ENNReal.ofReal ((uSum (Hk k') (N k') s n ω - Jk k' s ω) ^ 2)) ∂P := by
            refine lintegral_mono fun ω => ?_
            by_cases hω : ω ∈ E
            · simp only [hF, Set.indicator_of_mem hω]
              have e1 := hagree k s n ω hω.1
              have e2 := hagree k' s n ω hω.2
              rw [← e1, ← e2]
              set c := uSum H M s n ω
              rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
                ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
                (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              nlinarith [sq_nonneg ((c - Jk k s ω) + (c - Jk k' s ω))]
            · simp only [hF, Set.indicator_of_notMem hω]; exact zero_le
        _ = 2 * ∫⁻ ω, ENNReal.ofReal ((uSum (Hk k) (N k) s n ω - Jk k s ω) ^ 2) ∂P +
            2 * ∫⁻ ω, ENNReal.ofReal ((uSum (Hk k') (N k') s n ω - Jk k' s ω) ^ 2) ∂P := by
            rw [lintegral_add_left, lintegral_const_mul, lintegral_const_mul]
            · exact ((((uSum_stronglyMeasurable (hHkm k') (hNm k') s n).measurable).sub
                (hJkm k' s)).pow_const 2).ennreal_ofReal
            · exact ((((uSum_stronglyMeasurable (hHkm k) (hNm k) s n).measurable).sub
                (hJkm k s)).pow_const 2).ennreal_ofReal
            · exact (((((uSum_stronglyMeasurable (hHkm k) (hNm k) s n).measurable).sub
                (hJkm k s)).pow_const 2).ennreal_ofReal).const_mul _
        _ ≤ 2 * ENNReal.ofReal ((ε : ℝ) / 4) + 2 * ENNReal.ofReal ((ε : ℝ) / 4) := by gcongr
        _ ≤ 0 + (ε : ℝ≥0∞) := by
            rw [zero_add, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_ofNat 2,
              ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
            apply ENNReal.ofReal_le_ofReal; linarith
    have hFae := (lintegral_eq_zero_iff' hFm.aemeasurable).mp hF0
    filter_upwards [hFae] with ω hω hEω
    have : ENNReal.ofReal ((Jk k s ω - Jk k' s ω) ^ 2) = 0 := by
      have := hω; simp only [hF, Pi.zero_apply, Set.indicator_of_mem (show ω ∈ E from hEω)] at this
      exact this
    rw [ENNReal.ofReal_eq_zero] at this
    nlinarith [sq_nonneg (Jk k s ω - Jk k' s ω)]
  -- the good set
  set G : Set Ω := {ω | (∀ k k' (q : ℚ), Real.toNNReal q ≤ T k → Real.toNNReal q ≤ T k' →
      ((Real.toNNReal q : WithTop ℝ≥0) < ρ k ω ∧ (Real.toNNReal q : WithTop ℝ≥0) < ρ k' ω) →
        Jk k (Real.toNNReal q) ω = Jk k' (Real.toNNReal q) ω) ∧
      Tendsto (fun k => τ k ω) atTop (𝓝 ⊤)} with hG
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    have h1 : ∀ᵐ ω ∂P, ∀ k k' (q : ℚ), Real.toNNReal q ≤ T k → Real.toNNReal q ≤ T k' →
        ((Real.toNNReal q : WithTop ℝ≥0) < ρ k ω ∧ (Real.toNNReal q : WithTop ℝ≥0) < ρ k' ω) →
          Jk k (Real.toNNReal q) ω = Jk k' (Real.toNNReal q) ω := by
      rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro k'; rw [ae_all_iff]; intro q
      by_cases h1 : Real.toNNReal q ≤ T k
      · by_cases h2 : Real.toNNReal q ≤ T k'
        · filter_upwards [hcons k k' _ h1 h2] with ω hω _ _ hE using hω hE
        · exact ae_of_all _ fun ω _ h => absurd h h2
      · exact ae_of_all _ fun ω h => absurd h h1
    filter_upwards [h1, hτ.tendsto_top] with ω hω1 hω2 using ⟨hω1, hω2⟩
  have hev : ∀ ω ∈ G, ∀ s : ℝ≥0, ∀ᶠ k in atTop, s < T k ∧ (s : WithTop ℝ≥0) < ρ k ω := by
    intro ω hω s
    have h1 : ∀ᶠ k : ℕ in atTop, s < T k := by
      obtain ⟨k0, hk0⟩ := exists_nat_gt s
      refine eventually_atTop.mpr ⟨k0, fun k hk => ?_⟩
      simp only [hT]
      calc s < k0 := hk0
        _ ≤ k := by exact_mod_cast hk
        _ < (k : ℝ≥0) + 1 := lt_add_one _
    have h2 : ∀ᶠ k in atTop, (s : WithTop ℝ≥0) < τ k ω :=
      hω.2.eventually (lt_mem_nhds (WithTop.coe_lt_top s))
    have h3 := eventually_lt_hitTime hZc ω s
    filter_upwards [h1, h2, h3] with k hk1 hk2 hk3 using ⟨hk1, lt_min hk3 hk2⟩
  have hagreeR : ∀ ω ∈ G, ∀ k k' (s : ℝ≥0), s < T k → s < T k' →
      (s : WithTop ℝ≥0) < ρ k ω → (s : WithTop ℝ≥0) < ρ k' ω → Jk k s ω = Jk k' s ω := by
    intro ω hω k k' s h1 h2 h3 h4
    set U : Set ℝ≥0 := {u | u < T k ∧ u < T k' ∧ (u : WithTop ℝ≥0) < ρ k ω ∧
      (u : WithTop ℝ≥0) < ρ k' ω} with hU
    have hUo : IsOpen U :=
      (isOpen_lt continuous_id continuous_const).inter ((isOpen_lt continuous_id continuous_const).inter
        ((isOpen_lt WithTop.continuous_coe continuous_const).inter
          (isOpen_lt WithTop.continuous_coe continuous_const)))
    have heq : Set.EqOn (fun u => Jk k u ω) (fun u => Jk k' u ω)
        (U ∩ Set.range (fun q : ℚ => Real.toNNReal q)) := by
      rintro u ⟨hu, q, rfl⟩
      exact hω.1 k k' q hu.1.le hu.2.1.le ⟨hu.2.2.1, hu.2.2.2⟩
    exact heq.closure (hJkc k ω) (hJkc k' ω)
      (denseRange_rat_nnreal.open_subset_closure_inter hUo ⟨h1, h2, h3, h4⟩)
  -- the glued process
  set J : ℝ≥0 → Ω → ℝ := fun s ω => if ω ∈ G then limUnder atTop (fun k => Jk k s ω) else 0
    with hJ
  have hJeq : ∀ ω ∈ G, ∀ s k, s < T k → (s : WithTop ℝ≥0) < ρ k ω → J s ω = Jk k s ω := by
    intro ω hω s k h1 h2
    have hlim : Tendsto (fun j => Jk j s ω) atTop (𝓝 (Jk k s ω)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [hev ω hω s] with j hj
      exact hagreeR ω hω k j s h1 hj.1 h2 hj.2
    simp only [hJ, if_pos hω]; exact hlim.limUnder_eq
  have hJc : ∀ ω, Continuous (fun t => J t ω) := by
    intro ω
    by_cases hω : ω ∈ G
    · rw [continuous_iff_continuousAt]; intro s0
      obtain ⟨k, hk1, hk2⟩ := (hev ω hω (s0 + 1)).exists
      have : (fun t => J t ω) =ᶠ[𝓝 s0] (fun t => Jk k t ω) := by
        filter_upwards [Iio_mem_nhds (lt_add_one s0)] with t ht
        exact hJeq ω hω t k (lt_trans ht hk1) (lt_of_le_of_lt (by exact_mod_cast ht.le) hk2)
      exact ((hJkc k ω).continuousAt).congr this.symm
    · simp only [hJ, if_neg hω]; exact continuous_const
  have hJa : Adapted ℱ J := by
    intro s
    have hlimm : StronglyMeasurable[ℱ s] (fun ω => limUnder atTop (fun k => Jk k s ω)) :=
      @StronglyMeasurable.limUnder ℕ Ω ℝ (ℱ s) _ _ atTop _ (fun k => Jk k s) _ _
        (fun k => hJka k s)
    have hae : J s =ᵐ[P] (fun ω => limUnder atTop (fun k => Jk k s ω)) := by
      filter_upwards [hGae] with ω hω; simp [hJ, hω]
    exact (stronglyMeasurable_of_ae_eq hcomplete hlimm hae).measurable
  refine ⟨J, hJc, hJa, fun s => ?_⟩
  set B : ℕ → Set Ω := fun k => {ω | ¬ ((s : WithTop ℝ≥0) < ρ k ω)} with hB
  have hBm : ∀ k, MeasurableSet (B k) := fun k => (hρmeas k s).compl
  have hBlim : Tendsto (fun k => P (B k)) atTop (𝓝 0) := by
    set C : ℕ → Set Ω := fun k => ⋃ j ≥ k, B j with hC
    have hCanti : Antitone C := fun a b hab =>
      Set.biUnion_subset_biUnion_left (fun j hj => le_trans hab hj)
    have hCm : ∀ k, NullMeasurableSet (C k) P := fun k =>
      (MeasurableSet.biUnion (Set.to_countable _) fun j _ => hBm j).nullMeasurableSet
    have h1 := tendsto_measure_iInter_atTop hCm hCanti ⟨0, measure_ne_top _ _⟩
    have h2 : P (⋂ k, C k) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hGae)
      intro ω hω hωG
      obtain ⟨k0, hk0⟩ := eventually_atTop.mp (hev ω hωG s)
      have := Set.mem_iInter.mp hω k0
      obtain ⟨j, hj, hjB⟩ := Set.mem_iUnion₂.mp this
      exact hjB (hk0 j hj).2
    rw [h2] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun k => zero_le)
      (fun k => measure_mono (Set.subset_biUnion_of_mem (u := B) (le_refl k)))
  have hTev : ∀ᶠ k : ℕ in atTop, s < T k := by
    obtain ⟨k0, hk0⟩ := exists_nat_gt s
    refine eventually_atTop.mpr ⟨k0, fun k hk => ?_⟩
    simp only [hT]
    calc s < k0 := hk0
      _ ≤ k := by exact_mod_cast hk
      _ < (k : ℝ≥0) + 1 := lt_add_one _
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  by_cases hδtop : δ = ⊤
  · exact Eventually.of_forall fun n => hδtop ▸ le_top
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨k, hkB, hkT⟩ := ((hBlim.eventually (gt_mem_nhds hδ2)).and hTev).exists
  have hδ2r : 0 < (δ / 2).toReal :=
    ENNReal.toReal_pos hδ2.ne' (ENNReal.div_ne_top hδtop two_ne_zero)
  set η : ℝ := ε ^ 2 * (δ / 2).toReal with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨n0, hn0⟩ := hJkL2 k η hη0
  refine eventually_atTop.mpr ⟨n0, fun n hn => ?_⟩
  have hL2 := hn0 n hn s hkT.le
  set X : Ω → ℝ := fun ω => uSum (Hk k) (N k) s n ω - Jk k s ω with hX
  have hXm : Measurable X :=
    ((uSum_stronglyMeasurable (hHkm k) (hNm k) s n).measurable).sub (hJkm k s)
  have hsub : {ω | ε ≤ dist (uSum H M s n ω) (J s ω)} ⊆
      ({ω | ω ∉ G} ∪ B k) ∪ {ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (X ω ^ 2)} := by
    intro ω hω
    by_cases hG' : ω ∈ G
    · by_cases hB' : ω ∈ B k
      · exact Or.inl (Or.inr hB')
      · right
        have hlt : (s : WithTop ℝ≥0) < ρ k ω := not_not.mp hB'
        have e1 := hagree k s n ω hlt
        have e2 := hJeq ω hG' s k hkT hlt
        simp only [Set.mem_ofPred_eq, Real.dist_eq, e1, e2] at hω ⊢
        apply ENNReal.ofReal_le_ofReal
        have : ε ≤ |X ω| := hω
        nlinarith [abs_nonneg (X ω), sq_abs (X ω)]
    · exact Or.inl (Or.inl hG')
  have hP3 : P {ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (X ω ^ 2)} ≤ δ / 2 := by
    have h := mul_meas_ge_le_lintegral₀ (μ := P) ((hXm.pow_const 2).ennreal_ofReal.aemeasurable)
      (ENNReal.ofReal (ε ^ 2))
    have h' := ennreal_le_of_mul_le (by positivity : 0 < ε ^ 2) (h.trans hL2)
    refine h'.trans (le_of_eq ?_)
    rw [hη, mul_div_cancel_left₀ _ (by positivity), ENNReal.ofReal_toReal
      (ENNReal.div_ne_top hδtop two_ne_zero)]
  calc P {ω | ε ≤ dist (uSum H M s n ω) (J s ω)}
      ≤ P (({ω | ω ∉ G} ∪ B k) ∪ {ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (X ω ^ 2)}) :=
        measure_mono hsub
    _ ≤ P {ω | ω ∉ G} + P (B k) + P {ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (X ω ^ 2)} :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ 0 + δ / 2 + δ / 2 := by
        gcongr
        exact le_of_eq (ae_iff.mp hGae)
    _ = δ := by rw [zero_add, ENNReal.add_halves]

end EthierKurtz.ItoAux


open MeasureTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

lemma tim_add {ι : Type*} {l : Filter ι} {f g : ι → Ω → ℝ} {F G : Ω → ℝ}
    (hf : TendstoInMeasure P f l F) (hg : TendstoInMeasure P g l G) :
    TendstoInMeasure P (fun i ω => f i ω + g i ω) l (fun ω => F ω + G ω) := by
  rw [tendstoInMeasure_iff_dist] at *
  intro ε hε
  have h1 := hf (ε / 2) (by positivity)
  have h2 := hg (ε / 2) (by positivity)
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
    (fun i => ?_)
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [Set.mem_ofPred_eq, Real.dist_eq, Set.mem_union] at hω ⊢
  by_contra hcon
  push Not at hcon
  have := abs_add_le (f i ω - F ω) (g i ω - G ω)
  have e : f i ω + g i ω - (F ω + G ω) = (f i ω - F ω) + (g i ω - G ω) := by ring
  rw [e] at hω
  linarith [hcon.1, hcon.2]

lemma tim_const_mul {ι : Type*} {l : Filter ι} {f : ι → Ω → ℝ} {F : Ω → ℝ}
    (hf : TendstoInMeasure P f l F) (c : ℝ) :
    TendstoInMeasure P (fun i ω => c * f i ω) l (fun ω => c * F ω) := by
  rcases eq_or_ne c 0 with hc | hc
  · subst hc; simp only [zero_mul]
    rw [tendstoInMeasure_iff_dist]; intro ε hε
    simp [not_le.mpr hε]; exact tendsto_const_nhds
  rw [tendstoInMeasure_iff_dist] at *
  intro ε hε
  have hc' : 0 < |c| := abs_pos.mpr hc
  refine (hf (ε / |c|) (by positivity)).congr fun i => ?_
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, Real.dist_eq]
  rw [← mul_sub, abs_mul, div_le_iff₀ hc', mul_comm]

lemma tim_sub {ι : Type*} {l : Filter ι} {f g : ι → Ω → ℝ} {F G : Ω → ℝ}
    (hf : TendstoInMeasure P f l F) (hg : TendstoInMeasure P g l G) :
    TendstoInMeasure P (fun i ω => f i ω - g i ω) l (fun ω => F ω - G ω) := by
  have := tim_add hf (tim_const_mul hg (-1))
  simpa [sub_eq_add_neg] using this

lemma tim_const {ι : Type*} {l : Filter ι} (F : Ω → ℝ) :
    TendstoInMeasure P (fun _ : ι => F) l F := by
  rw [tendstoInMeasure_iff_dist]; intro ε hε; simp [not_le.mpr hε]; exact tendsto_const_nhds

lemma tim_congr_eventually {ι : Type*} {l : Filter ι} {f g : ι → Ω → ℝ} {F : Ω → ℝ}
    (hf : TendstoInMeasure P f l F) (h : ∀ᶠ i in l, ∀ ω, f i ω = g i ω) :
    TendstoInMeasure P g l F := by
  rw [tendstoInMeasure_iff_dist] at *
  intro ε hε
  refine (hf ε hε).congr' ?_
  filter_upwards [h] with i hi
  simp only [hi]

/-- A limit in measure of a.e. nonnegative functions is a.e. nonnegative. -/
lemma tim_nonneg [IsFiniteMeasure P] {f : ℕ → Ω → ℝ} {F : Ω → ℝ}
    (hf : TendstoInMeasure P f atTop F) (hpos : ∀ n ω, 0 ≤ f n ω) : ∀ᵐ ω ∂P, 0 ≤ F ω := by
  obtain ⟨ns, -, hns⟩ := hf.exists_seq_tendsto_ae
  filter_upwards [hns] with ω hω
  exact ge_of_tendsto' hω fun n => hpos _ ω

/-- Products with a fixed function preserve convergence in measure (finite measure). -/
lemma tim_mul_left [IsFiniteMeasure P] {f : ℕ → Ω → ℝ} {F : Ω → ℝ} (G : Ω → ℝ)
    (hfm : ∀ n, AEStronglyMeasurable (f n) P) (hGm : AEStronglyMeasurable G P)
    (hf : TendstoInMeasure P f atTop F) :
    TendstoInMeasure P (fun n ω => G ω * f n ω) atTop (fun ω => G ω * F ω) := by
  have hm : ∀ n, AEStronglyMeasurable (fun ω => G ω * f n ω) P := fun n => hGm.mul (hfm n)
  rw [exists_seq_tendstoInMeasure_atTop_iff hm]
  intro ns hns
  obtain ⟨ns', hns', h⟩ := (hf.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ns', hns', ?_⟩
  filter_upwards [h] with ω hω
  exact tendsto_const_nhds.mul hω

end EthierKurtz.ItoAux


open MeasureTheory Filter Finset ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Uniform-partition quadratic variation sum. -/
noncomputable def qvSum (N : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range n, (N (((k : ℝ≥0) + 1) * s / n) ω - N ((k : ℝ≥0) * s / n) ω) ^ 2

lemma qvSum_nonneg (N : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (n : ℕ) (ω : Ω) : 0 ≤ qvSum N s n ω :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma qvSum_zero (N : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : qvSum N 0 n ω = 0 := by
  unfold qvSum; simp

/-- Monotonicity of QV sums along commensurable uniform partitions. -/
lemma qvSum_mono_commensurable (N : ℝ≥0 → Ω → ℝ) (a b c m : ℕ) (hab : a ≤ b) (ha : 0 < a)
    (ω : Ω) : qvSum N ((a : ℝ≥0) / (c + 1)) (a * (m + 1)) ω ≤
      qvSum N ((b : ℝ≥0) / (c + 1)) (b * (m + 1)) ω := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hpt : ∀ (x : ℕ) (hx : 0 < x) (k : ℝ≥0), k * ((x : ℝ≥0) / (c + 1)) / ((x * (m + 1) : ℕ) : ℝ≥0)
      = k / ((c + 1) * (m + 1)) := by
    intro x hx k
    have hx' : (x : ℝ≥0) ≠ 0 := by exact_mod_cast hx.ne'
    push_cast
    field_simp
  unfold qvSum
  simp only [hpt a ha, hpt b hb]
  have hsub : range (a * (m + 1)) ⊆ range (b * (m + 1)) :=
    Finset.range_subset_range.mpr (Nat.mul_le_mul_right _ hab)
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _


/-- A continuous function monotone on the points `a/(c+1)` is monotone. -/
lemma monotone_of_rat {f : ℝ≥0 → ℝ} (hf : Continuous f)
    (h : ∀ a b c : ℕ, a ≤ b → f ((a : ℝ≥0) / (c + 1)) ≤ f ((b : ℝ≥0) / (c + 1))) :
    Monotone f := by
  intro s t hst
  set d : ℕ → ℝ≥0 := fun j => ((⌊s * (j + 1)⌋₊ : ℕ) : ℝ≥0) / (j + 1)
  set e : ℕ → ℝ≥0 := fun j => ((⌈t * (j + 1)⌉₊ : ℕ) : ℝ≥0) / (j + 1)
  have hde : ∀ j, f (d j) ≤ f (e j) := by
    intro j
    apply h
    have h1 : (⌊s * (j + 1)⌋₊ : ℝ≥0) ≤ s * (j + 1) := Nat.floor_le (by positivity)
    have h2 : t * (j + 1) ≤ (⌈t * (j + 1)⌉₊ : ℝ≥0) := Nat.le_ceil _
    have : (⌊s * (j + 1)⌋₊ : ℝ≥0) ≤ (⌈t * (j + 1)⌉₊ : ℝ≥0) :=
      h1.trans ((mul_le_mul_of_nonneg_right hst (by positivity)).trans h2)
    exact_mod_cast this
  have hd : Tendsto d atTop (𝓝 s) := by
    rw [← NNReal.tendsto_coe]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun j : ℕ => (s : ℝ) - 1 / ((j : ℝ) + 1))
      (h := fun _ => (s : ℝ)) ?_ tendsto_const_nhds (fun j => ?_) (fun j => ?_)
    · simpa using (tendsto_const_nhds (x := (s : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have := Nat.lt_floor_add_one (s * (j + 1))
      have h' : (s : ℝ) * ((j : ℝ) + 1) < ((⌊s * (j + 1)⌋₊ : ℝ≥0) : ℝ) + 1 := by exact_mod_cast this
      simp only [d, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hj]
      push_cast at h' ⊢
      nlinarith
    · have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have := Nat.floor_le (a := s * (j + 1)) (by positivity)
      have h' : ((⌊s * (j + 1)⌋₊ : ℝ≥0) : ℝ) ≤ (s : ℝ) * ((j : ℝ) + 1) := by exact_mod_cast this
      simp only [d, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
      rw [div_le_iff₀ hj]
      push_cast at h' ⊢
      linarith
  have he : Tendsto e atTop (𝓝 t) := by
    rw [← NNReal.tendsto_coe]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => (t : ℝ))
      (h := fun j : ℕ => (t : ℝ) + 1 / ((j : ℝ) + 1)) tendsto_const_nhds ?_ (fun j => ?_) (fun j => ?_)
    · simpa using (tendsto_const_nhds (x := (t : ℝ))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have := Nat.le_ceil (t * (j + 1))
      have h' : (t : ℝ) * ((j : ℝ) + 1) ≤ ((⌈t * (j + 1)⌉₊ : ℝ≥0) : ℝ) := by exact_mod_cast this
      simp only [e, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
      rw [le_div_iff₀ hj]
      push_cast at h' ⊢
      linarith
    · have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have := Nat.ceil_lt_add_one (a := t * (j + 1)) (by positivity)
      have h' : ((⌈t * (j + 1)⌉₊ : ℝ≥0) : ℝ) < (t : ℝ) * ((j : ℝ) + 1) + 1 := by exact_mod_cast this
      simp only [e, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
      rw [div_le_iff₀ hj, add_mul, one_div, inv_mul_cancel₀ hj.ne']
      push_cast at h' ⊢
      linarith
  exact le_of_tendsto_of_tendsto ((hf.tendsto s).comp hd) ((hf.tendsto t).comp he)
    (Eventually.of_forall hde)


end EthierKurtz.ItoAux


open MeasureTheory Filter Finset ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

lemma stopped_mart_min {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 m0}
    {M : ℝ≥0 → Ω → ℝ} (hMc : ∀ ω, Continuous (fun t => M t ω)) {τ σ : Ω → WithTop ℝ≥0}
    (hτm : Martingale (stoppedProcess M τ) ℱ P) (hσ : IsStoppingTime ℱ σ) :
    Martingale (stoppedProcess M (fun ω => min (τ ω) (σ ω))) ℱ P := by
  have h := martingale_stoppedProcess_of_continuous hτm (continuous_stoppedProcess hMc τ) hσ
  rw [stoppedProcess_stoppedProcess] at h
  have e : (σ ⊓ τ) = fun ω => min (τ ω) (σ ω) := by funext ω; exact inf_comm _ _
  rwa [e] at h

lemma isSourceLocalMartingale_add_sub {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 m0} {M M' : ℝ≥0 → Ω → ℝ} (hMc : ∀ ω, Continuous (fun t => M t ω))
    (hM'c : ∀ ω, Continuous (fun t => M' t ω)) (hM : IsSourceLocalMartingale P ℱ M)
    (hM' : IsSourceLocalMartingale P ℱ M') :
    IsSourceLocalMartingale P ℱ (fun t ω => M t ω + M' t ω) ∧
      IsSourceLocalMartingale P ℱ (fun t ω => M t ω - M' t ω) := by
  obtain ⟨τ, hτ, hτm⟩ := hM
  obtain ⟨σ, hσ, hσm⟩ := hM'
  have hρ : IsLocalizingSequence ℱ (min τ σ) P := hτ.min hσ
  have h1 : ∀ n, Martingale (stoppedProcess M (fun ω => min (τ n ω) (σ n ω))) ℱ P := fun n =>
    stopped_mart_min hMc (hτm n) (hσ.isStoppingTime n)
  have h2 : ∀ n, Martingale (stoppedProcess M' (fun ω => min (τ n ω) (σ n ω))) ℱ P := by
    intro n
    have := stopped_mart_min hM'c (hσm n) (hτ.isStoppingTime n)
    have e : (fun ω => min (σ n ω) (τ n ω)) = fun ω => min (τ n ω) (σ n ω) := by
      funext ω; exact min_comm _ _
    rwa [e] at this
  refine ⟨⟨min τ σ, hρ, fun n => ?_⟩, ⟨min τ σ, hρ, fun n => ?_⟩⟩
  · have e : stoppedProcess (fun t ω => M t ω + M' t ω) ((min τ σ) n) =
        stoppedProcess M (fun ω => min (τ n ω) (σ n ω)) +
          stoppedProcess M' (fun ω => min (τ n ω) (σ n ω)) := by
      funext t ω; simp [stoppedProcess]
    rw [e]; exact (h1 n).add (h2 n)
  · have e : stoppedProcess (fun t ω => M t ω - M' t ω) ((min τ σ) n) =
        stoppedProcess M (fun ω => min (τ n ω) (σ n ω)) -
          stoppedProcess M' (fun ω => min (τ n ω) (σ n ω)) := by
      funext t ω; simp [stoppedProcess]
    rw [e]; exact (h1 n).sub (h2 n)

end EthierKurtz.ItoAux


open MeasureTheory Filter Finset ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

lemma qvSum_eq (N : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (n : ℕ) (hn : 0 < n) (ω : Ω) :
    qvSum N s n ω = N s ω ^ 2 - N 0 ω ^ 2 - 2 * uSum N N s n ω := by
  unfold qvSum uSum
  have hsq : ∀ k ∈ range n, (N (((k : ℝ≥0) + 1) * s / n) ω - N ((k : ℝ≥0) * s / n) ω) ^ 2 =
      (N (((k : ℝ≥0) + 1) * s / n) ω ^ 2 - N ((k : ℝ≥0) * s / n) ω ^ 2) -
        2 * (N ((k : ℝ≥0) * s / n) ω * (N (((k : ℝ≥0) + 1) * s / n) ω -
          N ((k : ℝ≥0) * s / n) ω)) := fun k _ => by ring
  rw [Finset.sum_congr rfl hsq, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have htel := Finset.sum_range_sub (fun k : ℕ => N ((k : ℝ≥0) * s / n) ω ^ 2) n
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, zero_div] at htel
  rw [htel]
  have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
  rw [mul_div_cancel_left₀ _ hn']

/-- **Quadratic variation** of a continuous source local martingale: a continuous adapted
nondecreasing process, null at zero, which is the limit in probability of the uniform-partition
sums of squared increments. -/
theorem exists_qv {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
    {ℱ : Filtration ℝ≥0 m0}
    (hcomplete : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {N : ℝ≥0 → Ω → ℝ} (hNc : ∀ ω, Continuous (fun t => N t ω)) (hNa : Adapted ℱ N)
    (hNl : IsSourceLocalMartingale P ℱ N) :
    ∃ Q : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (fun t => Q t ω)) ∧ Adapted ℱ Q ∧
      (∀ ω, Monotone (fun t => Q t ω)) ∧ (∀ ω, Q 0 ω = 0) ∧
      ∀ s, TendstoInMeasure P (fun n => qvSum N s n) atTop (Q s) := by
  classical
  obtain ⟨J, hJc, hJa, hJlim⟩ := exists_cont_integral hcomplete hNc hNa hNl hNc hNa
  set Q0 : ℝ≥0 → Ω → ℝ := fun s ω => N s ω ^ 2 - N 0 ω ^ 2 - 2 * J s ω with hQ0
  have hQ0c : ∀ ω, Continuous (fun t => Q0 t ω) := fun ω =>
    (((hNc ω).pow 2).sub continuous_const).sub (continuous_const.mul (hJc ω))
  have hQ0lim : ∀ s, TendstoInMeasure P (fun n => qvSum N s n) atTop (Q0 s) := by
    intro s
    have h1 := tim_sub (tim_const (P := P) (l := atTop) (fun ω => N s ω ^ 2 - N 0 ω ^ 2))
      (tim_const_mul (hJlim s) 2)
    refine tim_congr_eventually h1 ?_
    filter_upwards [eventually_gt_atTop 0] with n hn ω
    rw [qvSum_eq N s n hn ω]
  have hJ0 : ∀ᵐ ω ∂P, J 0 ω = 0 := by
    have h0 : TendstoInMeasure P (fun n => uSum N N 0 n) atTop (fun _ => 0) := by
      refine tim_congr_eventually (tim_const (fun _ => (0 : ℝ))) (Eventually.of_forall ?_)
      intro n ω; unfold uSum; simp
    exact tendstoInMeasure_ae_unique (hJlim 0) h0
  have hmonoD : ∀ᵐ ω ∂P, ∀ a b c : ℕ, a ≤ b →
      Q0 ((a : ℝ≥0) / (c + 1)) ω ≤ Q0 ((b : ℝ≥0) / (c + 1)) ω := by
    rw [ae_all_iff]; intro a; rw [ae_all_iff]; intro b; rw [ae_all_iff]; intro c
    rcases Nat.eq_zero_or_pos a with ha | ha
    · -- a = 0: Q0 0 = 0 a.e., Q0 _ ≥ 0
      have hnn := tim_nonneg (hQ0lim ((b : ℝ≥0) / (c + 1))) (fun n ω => qvSum_nonneg N _ n ω)
      filter_upwards [hJ0, hnn] with ω h0 hnn _
      simp only [ha, Nat.cast_zero, zero_div, hQ0, h0]
      simp only [hQ0] at hnn
      linarith
    · by_cases hab : a ≤ b
      · have hb : 0 < b := lt_of_lt_of_le ha hab
        have hta : Tendsto (fun m : ℕ => a * (m + 1)) atTop atTop :=
          (tendsto_add_atTop_nat 1).const_mul_atTop' ha
        have htb : Tendsto (fun m : ℕ => b * (m + 1)) atTop atTop :=
          (tendsto_add_atTop_nat 1).const_mul_atTop' hb
        have h1 := (hQ0lim ((a : ℝ≥0) / (c + 1))).comp hta
        have h2 := (hQ0lim ((b : ℝ≥0) / (c + 1))).comp htb
        have hd := tim_sub h2 h1
        have hnn := tim_nonneg hd (fun m ω => sub_nonneg.mpr
          (qvSum_mono_commensurable N a b c m hab ha ω))
        filter_upwards [hnn] with ω hω _
        linarith
      · exact ae_of_all _ fun ω h => absurd h hab
  set G : Set Ω := {ω | (∀ a b c : ℕ, a ≤ b →
      Q0 ((a : ℝ≥0) / (c + 1)) ω ≤ Q0 ((b : ℝ≥0) / (c + 1)) ω) ∧ J 0 ω = 0} with hG
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by filter_upwards [hmonoD, hJ0] with ω h1 h2 using ⟨h1, h2⟩
  set Q : ℝ≥0 → Ω → ℝ := fun s ω => if ω ∈ G then Q0 s ω else 0 with hQ
  have hQae : ∀ s, Q s =ᵐ[P] Q0 s := fun s => by
    filter_upwards [hGae] with ω hω; simp [hQ, hω]
  refine ⟨Q, fun ω => ?_, fun s => ?_, fun ω => ?_, fun ω => ?_, fun s => ?_⟩
  · by_cases hω : ω ∈ G
    · simp only [hQ, if_pos hω]; exact hQ0c ω
    · simp only [hQ, if_neg hω]; exact continuous_const
  · have hQ0m : StronglyMeasurable[ℱ s] (Q0 s) :=
      (((hNa s).pow_const 2).sub ((hNa 0).mono (ℱ.mono bot_le) le_rfl |>.pow_const 2)).sub
        (measurable_const.mul (hJa s)) |>.stronglyMeasurable
    exact (stronglyMeasurable_of_ae_eq hcomplete hQ0m (hQae s)).measurable
  · by_cases hω : ω ∈ G
    · simp only [hQ, if_pos hω]; exact monotone_of_rat (hQ0c ω) hω.1
    · simp only [hQ, if_neg hω]; exact monotone_const
  · by_cases hω : ω ∈ G
    · simp only [hQ, if_pos hω, hQ0, hω.2]; ring
    · simp [hQ, hω]
  · exact (hQ0lim s).congr_right (hQae s).symm


end EthierKurtz.ItoAux


open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology BigOperators

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (N : ℝ≥0 → Ω → ℝ) (hNc : ∀ ω, Continuous (fun t => N t ω)) (hNa : Adapted ℱ N)
    (hNl : EthierKurtz.IsSourceLocalMartingale P ℱ N) :
    ∃ Q : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (fun t => Q t ω)) ∧ Adapted ℱ Q ∧
      (∀ ω, Monotone (fun t => Q t ω)) ∧ (∀ ω, Q 0 ω = 0) ∧
      ∀ s : ℝ≥0, TendstoInMeasure P (fun (n : ℕ) (ω : Ω) => ∑ k ∈ Finset.range n,
        (N (((k : ℝ≥0) + 1) * s / n) ω - N ((k : ℝ≥0) * s / n) ω) ^ 2) atTop (Q s) := by
  obtain ⟨Q, h1, h2, h3, h4, h5⟩ := EthierKurtz.ItoAux.exists_qv hcomplete hNc hNa hNl
  exact ⟨Q, h1, h2, h3, h4, h5⟩
