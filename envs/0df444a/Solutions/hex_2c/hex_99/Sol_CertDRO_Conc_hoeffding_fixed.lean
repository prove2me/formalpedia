-- Prove2me | solution 1 for CertDRO.Conc.hoeffding_fixed
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:13:36.57383+00:00
-- url     : https://prove2.me/submissions/88047dda-9e21-4824-8af6-05788722bf69

import Mathlib
import Definitions.hex_df.hex_8e.Def_CertDRO_Conc_model

namespace CertDRO.Conc
open MeasureTheory ProbabilityTheory

lemma hoeff_one {m n : ℕ} (P₀ : Measure (CertDRO.SGD.Data m)) [IsProbabilityMeasure P₀]
    (g : CertDRO.SGD.Data m → ℝ) (hg : AEMeasurable g P₀) (K : ℝ) (hK : ∀ᵐ z ∂P₀, |g z| ≤ K)
    (s : ℝ) (hs : 0 ≤ s) :
    (Measure.pi fun _ : Fin n => P₀).real {ω | s ≤ ∑ i, (g (ω i) - ∫ z, g z ∂P₀)} ≤
      Real.exp (-s ^ 2 / (2 * (n * K ^ 2))) := by
  set μ : Measure (Fin n → CertDRO.SGD.Data m) := Measure.pi fun _ : Fin n => P₀ with hμ
  set E := ∫ z, g z ∂P₀ with hE
  have hK0 : 0 ≤ K := by
    obtain ⟨z, hz⟩ := hK.exists
    exact (abs_nonneg _).trans hz
  have hev : ∀ i : Fin n, MeasurePreserving (fun ω : Fin n → CertDRO.SGD.Data m => ω i) μ P₀ :=
    fun i => measurePreserving_eval (fun _ : Fin n => P₀) i
  have hsub : ∀ i : Fin n, HasSubgaussianMGF (fun ω => g (ω i) - E) ((‖K - (-K)‖₊ / 2) ^ 2) μ := by
    intro i
    have hm : AEMeasurable (fun ω : Fin n → CertDRO.SGD.Data m => g (ω i)) μ :=
      hg.comp_quasiMeasurePreserving (hev i).quasiMeasurePreserving
    have hb : ∀ᵐ ω ∂μ, g (ω i) ∈ Set.Icc (-K) K := by
      have := (hev i).quasiMeasurePreserving.ae hK
      filter_upwards [this] with ω hω
      exact abs_le.mp hω
    have := hasSubgaussianMGF_of_mem_Icc (μ := μ) hm hb
    have hint : μ[fun ω : Fin n → CertDRO.SGD.Data m => g (ω i)] = E := by
      have := integral_map (μ := μ) (hev i).measurable.aemeasurable
        (f := g) (by rw [(hev i).map_eq]; exact hg.aestronglyMeasurable)
      rw [(hev i).map_eq] at this
      rw [hE, this]
    simpa [hint] using this
  have hind : iIndepFun (fun (i : Fin n) (ω : Fin n → CertDRO.SGD.Data m) => g (ω i) - E) μ :=
    iIndepFun_pi (μ := fun _ : Fin n => P₀) (X := fun (_ : Fin n) (z : CertDRO.SGD.Data m) => g z - E)
      (fun _ => hg.sub_const E)
  have := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind (s := Finset.univ)
    (c := fun _ => (‖K - (-K)‖₊ / 2) ^ 2) (fun i _ => hsub i) hs
  have hc : ((∑ i : Fin n, (‖K - -K‖₊ / 2) ^ 2 : NNReal) : ℝ) = n * K ^ 2 := by
    push_cast
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, coe_nnnorm, Real.norm_eq_abs]
    rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; ring
  rw [hc] at this
  exact this


lemma hoeff_fixed {m n : ℕ} (P₀ : Measure (CertDRO.SGD.Data m)) [IsProbabilityMeasure P₀]
    (f : CertDRO.SGD.Data m → ℝ) (hf : AEMeasurable f P₀) (K t : ℝ) (ht : 0 < t)
    (hK : ∀ᵐ z ∂P₀, |f z| ≤ K) :
    (Measure.pi fun _ : Fin n => P₀) {ω | t / 2 ≤ |(n : ℝ)⁻¹ * ∑ i, f (ω i) - ∫ z, f z ∂P₀|} ≤
      2 * ENNReal.ofReal (Real.exp (-(n : ℝ) * t ^ 2 / (8 * K ^ 2))) := by
  set μ : Measure (Fin n → CertDRO.SGD.Data m) := Measure.pi fun _ : Fin n => P₀ with hμ
  rcases Nat.eq_zero_or_pos n with h0 | hp
  · subst h0
    have : μ {ω | t / 2 ≤ |((0:ℕ) : ℝ)⁻¹ * ∑ i, f (ω i) - ∫ z, f z ∂P₀|} ≤ 1 := prob_le_one
    refine this.trans ?_
    simp only [Nat.cast_zero, neg_zero, zero_mul, zero_div, Real.exp_zero, ENNReal.ofReal_one, mul_one]
    norm_num
  have hn : (0:ℝ) < n := by exact_mod_cast hp
  set E := ∫ z, f z ∂P₀ with hE
  have hs : 0 ≤ (n:ℝ) * t / 2 := by positivity
  have hA := hoeff_one (n := n) P₀ f hf K hK ((n:ℝ) * t / 2) hs
  have hB := hoeff_one (n := n) P₀ (fun z => - f z) hf.neg K (by simpa using hK) ((n:ℝ) * t / 2) hs
  have hexp : -((n:ℝ) * t / 2) ^ 2 / (2 * (n * K ^ 2)) = -(n : ℝ) * t ^ 2 / (8 * K ^ 2) := by
    by_cases hK0 : K = 0
    · simp [hK0]
    · field_simp; ring
  rw [hexp] at hA hB
  have hsub : {ω : Fin n → CertDRO.SGD.Data m | t / 2 ≤ |(n : ℝ)⁻¹ * ∑ i, f (ω i) - E|} ⊆
      {ω : Fin n → CertDRO.SGD.Data m | (n:ℝ) * t / 2 ≤ ∑ i, (f (ω i) - E)} ∪
      {ω : Fin n → CertDRO.SGD.Data m | (n:ℝ) * t / 2 ≤ ∑ i, ((fun z => - f z) (ω i) - ∫ z, (fun z => - f z) z ∂P₀)} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω
    have e : (n : ℝ)⁻¹ * ∑ i, f (ω i) - E = (n:ℝ)⁻¹ * ∑ i, (f (ω i) - E) := by
      rw [Finset.sum_sub_distrib]; simp; field_simp
    rw [e] at hω
    have e2 : ∑ i, ((fun z => - f z) (ω i) - ∫ z, (fun z => - f z) z ∂P₀) = - ∑ i, (f (ω i) - E) := by
      rw [integral_neg, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    simp only [Set.mem_union, Set.mem_setOf_eq]
    rw [e2]
    rcases le_abs'.mp hω with h | h
    · right
      have : (n:ℝ) * (t / 2) ≤ (n:ℝ) * ((n:ℝ)⁻¹ * -(∑ i, (f (ω i) - E))) := by
        apply mul_le_mul_of_nonneg_left _ hn.le; linarith
      rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at this
      linarith
    · left
      have : (n:ℝ) * (t / 2) ≤ (n:ℝ) * ((n:ℝ)⁻¹ * (∑ i, (f (ω i) - E))) := mul_le_mul_of_nonneg_left h hn.le
      rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at this
      linarith
  calc μ {ω | t / 2 ≤ |(n : ℝ)⁻¹ * ∑ i, f (ω i) - E|} ≤ _ := measure_mono hsub
    _ ≤ μ _ + μ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * t ^ 2 / (8 * K ^ 2))) + ENNReal.ofReal (Real.exp (-(n : ℝ) * t ^ 2 / (8 * K ^ 2))) := by
      gcongr
      · rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hA
      · rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hB
    _ = _ := by rw [two_mul]

end CertDRO.Conc

open CertDRO.Conc MeasureTheory

theorem solution {d m n : ℕ} (Z : Set (CertDRO.SGD.Data m)) (c : CertDRO.SGD.Data m → CertDRO.SGD.Data m → ℝ)
    (T : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m) (P₀ : Measure (CertDRO.SGD.Data m)) [IsProbabilityMeasure P₀]
    (θ : CertDRO.SGD.Param d) (K t : ℝ) (ht : 0 < t)
    (hP₀ : P₀ Zᶜ = 0) (hmeas : AEMeasurable (fun z => c (T θ z) z) P₀)
    (hK : ∀ z ∈ Z, |c (T θ z) z| ≤ K) :
    (Measure.pi fun _ : Fin n => P₀) {ω | t / 2 ≤ deviation T c P₀ ω θ} ≤
      2 * ENNReal.ofReal (Real.exp (-(n : ℝ) * t ^ 2 / (8 * K ^ 2))) := by
  have hae : ∀ᵐ z ∂P₀, z ∈ Z := by
    rw [ae_iff]; exact hP₀
  have := hoeff_fixed (n := n) P₀ (fun z => c (T θ z) z) hmeas K t ht
    (by filter_upwards [hae] with z hz using hK z hz)
  exact this
