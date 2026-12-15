-- Prove2me | solution 1 for CertDRO.Conc.tail_bound
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:16:54.452318+00:00
-- url     : https://prove2.me/submissions/24e95044-82b6-4732-b6c4-646081fc7a96

import Mathlib
import Definitions.hex_df.hex_8e.Def_CertDRO_Conc_model

namespace CertDRO.Conc
open MeasureTheory ProbabilityTheory

lemma optCond {m : ℕ} (Z : Set (CertDRO.SGD.Data m)) (l cc : CertDRO.SGD.Data m → ℝ) (g : CertDRO.SGD.Data m)
    (γ : ℝ) (hγ : 0 ≤ γ) (hcc : StrongConvexOn Z 1 cc) (z₁ z₂ : CertDRO.SGD.Data m)
    (h1 : z₁ ∈ Z) (h2 : z₂ ∈ Z) (hg : HasGradientAt l g z₁)
    (hmax : ∀ z ∈ Z, l z - γ * cc z ≤ l z₁ - γ * cc z₁) :
    inner ℝ g (z₂ - z₁) ≤ γ * (cc z₂ - cc z₁) - γ / 2 * ‖z₁ - z₂‖ ^ 2 := by
  set v := z₂ - z₁ with hv
  set D := ‖z₁ - z₂‖ with hD
  set φ : ℝ → ℝ := fun t => l (z₁ + t • v) - l z₁ - γ * t * (cc z₂ - cc z₁) + γ / 2 * (t * (1 - t) * D ^ 2) with hφ
  have hder : HasDerivAt φ (inner ℝ g v - γ * (cc z₂ - cc z₁) + γ / 2 * D ^ 2) 0 := by
    have h1' : HasDerivAt (fun t : ℝ => z₁ + t • v) v 0 := by
      have := ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z₁
      simpa using this
    have hl : HasFDerivAt l (InnerProductSpace.toDual ℝ _ g) (z₁ + (0:ℝ) • v) := by
      rw [zero_smul, add_zero]; exact hg.hasFDerivAt
    have h3 := hl.comp_hasDerivAt (0:ℝ) h1'
    have h4 : HasDerivAt (fun t : ℝ => γ * t * (cc z₂ - cc z₁)) (γ * (cc z₂ - cc z₁)) 0 := by
      simpa using (((hasDerivAt_id (0:ℝ)).const_mul γ).mul_const (cc z₂ - cc z₁))
    have h5 : HasDerivAt (fun t : ℝ => γ / 2 * (t * (1 - t) * D ^ 2)) (γ / 2 * D ^ 2) 0 := by
      have : HasDerivAt (fun t : ℝ => t * (1 - t) * D ^ 2) (D ^ 2) 0 := by
        have h := (((hasDerivAt_id' (0:ℝ)).mul ((hasDerivAt_id' (0:ℝ)).const_sub 1))).mul_const (D ^ 2)
        refine h.congr_deriv ?_; simp
      exact this.const_mul _
    have := ((h3.sub_const (l z₁)).sub h4).add h5
    refine this.congr_deriv ?_
    simp [InnerProductSpace.toDual_apply_apply]
  have hle : ∀ t ∈ Set.Icc (0:ℝ) 1, φ t ≤ φ 0 := by
    intro t ht
    have hw : z₁ + t • v ∈ Z := by
      have := hcc.1 h1 h2 (show (0:ℝ) ≤ 1 - t by linarith [ht.2]) ht.1 (by ring)
      convert this using 1
      simp [hv, smul_sub, sub_smul]; abel
    have hsc := hcc.2 h1 h2 (show (0:ℝ) ≤ 1 - t by linarith [ht.2]) ht.1 (by ring)
    have hm := hmax _ hw
    have heq : (1 - t) • z₁ + t • z₂ = z₁ + t • v := by
      simp [hv, smul_sub, sub_smul]; abel
    rw [heq] at hsc
    simp only [smul_eq_mul] at hsc
    have h0 : φ 0 = 0 := by simp [hφ]
    rw [h0]
    simp only [hφ]
    have : D = ‖z₁ - z₂‖ := rfl
    nlinarith [mul_le_mul_of_nonneg_left hsc hγ]
  have hloc : IsLocalMaxOn φ (Set.Icc (0:ℝ) 1) 0 :=
    Filter.eventually_of_mem self_mem_nhdsWithin (fun t ht => hle t ht)
  have hpos : (1:ℝ) ∈ posTangentConeAt (Set.Icc (0:ℝ) 1) 0 :=
    mem_posTangentConeAt_of_segment_subset (by simp [segment_eq_Icc])
  have := hloc.hasFDerivWithinAt_nonpos hder.hasFDerivAt.hasFDerivWithinAt hpos
  simp at this
  linarith


lemma stab {d m : ℕ} (Z : Set (CertDRO.SGD.Data m)) (Θ : Set (CertDRO.SGD.Param d))
    (ℓ : CertDRO.SGD.Param d → CertDRO.SGD.Data m → ℝ) (gθ : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Param d)
    (gz : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m) (c : CertDRO.SGD.Data m → CertDRO.SGD.Data m → ℝ) (T : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m)
    (Lθθ Lzz Lθz Lzθ γ : ℝ)
    (hA : CertDRO.SGD.AssumptionA Z c) (hB : AssumptionB Θ Z ℓ gθ gz Lθθ Lzz Lθz Lzθ)
    (hγ : Lzz < γ) (hT : IsTransportMap Θ Z ℓ c γ T)
    (z : CertDRO.SGD.Data m) (hz : z ∈ Z) (θ₁ : CertDRO.SGD.Param d) (h1 : θ₁ ∈ Θ) (θ₂ : CertDRO.SGD.Param d) (h2 : θ₂ ∈ Θ) :
    (γ - Lzz) * ‖T θ₁ z - T θ₂ z‖ ≤ Lzθ * ‖θ₁ - θ₂‖ := by
  obtain ⟨_, _, _, hLzθ⟩ := hB.nonneg
  have hγ0 : 0 ≤ γ := by linarith
  obtain ⟨hz1, hm1⟩ := hT θ₁ h1 z hz
  obtain ⟨hz2, hm2⟩ := hT θ₂ h2 z hz
  set z₁ := T θ₁ z
  set z₂ := T θ₂ z
  have I1 := optCond Z (fun w => ℓ θ₁ w) (fun w => c w z) (gz θ₁ z₁) γ hγ0 (hA.strongConvexOn z hz) z₁ z₂ hz1 hz2
    (hB.hasGradient_z θ₁ h1 z₁ hz1) hm1
  have I2 := optCond Z (fun w => ℓ θ₂ w) (fun w => c w z) (gz θ₂ z₂) γ hγ0 (hA.strongConvexOn z hz) z₂ z₁ hz2 hz1
    (hB.hasGradient_z θ₂ h2 z₂ hz2) hm2
  set D := ‖z₁ - z₂‖ with hD
  have hD' : ‖z₂ - z₁‖ = D := norm_sub_rev _ _
  rw [hD'] at I2
  have hsum : γ * D ^ 2 ≤ inner ℝ (gz θ₂ z₂ - gz θ₁ z₁) (z₂ - z₁) := by
    have e : inner ℝ (gz θ₂ z₂ - gz θ₁ z₁) (z₂ - z₁) = inner ℝ (gz θ₂ z₂) (z₂ - z₁) - inner ℝ (gz θ₁ z₁) (z₂ - z₁) := inner_sub_left _ _ _
    have e2 : inner ℝ (gz θ₂ z₂) (z₁ - z₂) = - inner ℝ (gz θ₂ z₂) (z₂ - z₁) := by
      rw [← inner_neg_right, neg_sub]
    rw [e]; rw [e2] at I2; linarith
  have hn : ‖gz θ₂ z₂ - gz θ₁ z₁‖ ≤ Lzz * D + Lzθ * ‖θ₁ - θ₂‖ := by
    have a1 := hB.lip_zz θ₂ h2 z₂ hz2 z₁ hz1
    have a2 := hB.lip_zθ θ₂ h2 θ₁ h1 z₁ hz1
    have : ‖z₂ - z₁‖ = D := hD'
    have a3 : ‖θ₂ - θ₁‖ = ‖θ₁ - θ₂‖ := norm_sub_rev _ _
    calc ‖gz θ₂ z₂ - gz θ₁ z₁‖ = ‖(gz θ₂ z₂ - gz θ₂ z₁) + (gz θ₂ z₁ - gz θ₁ z₁)‖ := by congr 1; abel
      _ ≤ ‖gz θ₂ z₂ - gz θ₂ z₁‖ + ‖gz θ₂ z₁ - gz θ₁ z₁‖ := norm_add_le _ _
      _ ≤ _ := by rw [this] at a1; rw [a3] at a2; linarith
  have hcs : inner ℝ (gz θ₂ z₂ - gz θ₁ z₁) (z₂ - z₁) ≤ ‖gz θ₂ z₂ - gz θ₁ z₁‖ * D := by
    have := real_inner_le_norm (gz θ₂ z₂ - gz θ₁ z₁) (z₂ - z₁)
    rwa [hD'] at this
  have hD0 : 0 ≤ D := norm_nonneg _
  rcases hD0.eq_or_lt with h0 | hpos
  · rw [← h0]; simp; positivity
  · have : γ * D ^ 2 ≤ (Lzz * D + Lzθ * ‖θ₁ - θ₂‖) * D :=
      hsum.trans (hcs.trans (mul_le_mul_of_nonneg_right hn hD0))
    nlinarith

lemma cdiff {d m : ℕ} (Z : Set (CertDRO.SGD.Data m)) (Θ : Set (CertDRO.SGD.Param d))
    (ℓ : CertDRO.SGD.Param d → CertDRO.SGD.Data m → ℝ)
    (c : CertDRO.SGD.Data m → CertDRO.SGD.Data m → ℝ) (T : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m)
    (γ Lc Mℓ : ℝ) (hγ : 0 < γ) (hA : CertDRO.SGD.AssumptionA Z c)
    (hT : IsTransportMap Θ Z ℓ c γ T)
    (hcase : CaseI Z c Lc ∨ CaseII Θ Z ℓ γ Lc Mℓ)
    (z : CertDRO.SGD.Data m) (hz : z ∈ Z) (θ₁ : CertDRO.SGD.Param d) (h1 : θ₁ ∈ Θ) (θ₂ : CertDRO.SGD.Param d) (h2 : θ₂ ∈ Θ) :
    |c (T θ₁ z) z - c (T θ₂ z) z| ≤ Lc * ‖T θ₁ z - T θ₂ z‖ := by
  obtain ⟨hz1, hm1⟩ := hT θ₁ h1 z hz
  obtain ⟨hz2, hm2⟩ := hT θ₂ h2 z hz
  rcases hcase with hI | hII
  · exact hI.lip_fst _ hz1 _ hz2 z hz
  · have a1 := hm1 _ hz2
    have a2 := hm2 _ hz1
    have b1 := hII.lip θ₁ h1 _ hz1 _ hz2
    have b2 := hII.lip θ₂ h2 _ hz1 _ hz2
    rw [abs_le] at b1 b2 ⊢
    constructor
    · by_contra hneg; push_neg at hneg
      nlinarith [hII.nonneg, norm_nonneg (T θ₁ z - T θ₂ z)]
    · by_contra hneg; push_neg at hneg
      nlinarith [hII.nonneg, norm_nonneg (T θ₁ z - T θ₂ z)]


lemma cbound {d m : ℕ} (Z : Set (CertDRO.SGD.Data m)) (Θ : Set (CertDRO.SGD.Param d))
    (ℓ : CertDRO.SGD.Param d → CertDRO.SGD.Data m → ℝ)
    (c : CertDRO.SGD.Data m → CertDRO.SGD.Data m → ℝ) (T : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m)
    (γ Lc Mℓ Mz K : ℝ) (hγ : 0 < γ) (hZbdd : ∀ z ∈ Z, ‖z‖ ≤ Mz)
    (hA : CertDRO.SGD.AssumptionA Z c) (hT : IsTransportMap Θ Z ℓ c γ T)
    (hcase : (CaseI Z c Lc ∧ K = 2 * Lc * Mz) ∨ (CaseII Θ Z ℓ γ Lc Mℓ ∧ K = Mℓ / γ))
    (z : CertDRO.SGD.Data m) (hz : z ∈ Z) (θ : CertDRO.SGD.Param d) (hθ : θ ∈ Θ) :
    |c (T θ z) z| ≤ K := by
  obtain ⟨hz1, hm1⟩ := hT θ hθ z hz
  rcases hcase with ⟨hI, hK⟩ | ⟨hII, hK⟩
  · have h := hI.lip_fst _ hz1 z hz z hz
    rw [hA.diag z hz, sub_zero] at h
    have h2 : ‖T θ z - z‖ ≤ 2 * Mz := by
      calc ‖T θ z - z‖ ≤ ‖T θ z‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ Mz + Mz := add_le_add (hZbdd _ hz1) (hZbdd _ hz)
        _ = 2 * Mz := by ring
    rw [hK]
    calc |c (T θ z) z| ≤ Lc * ‖T θ z - z‖ := h
      _ ≤ Lc * (2 * Mz) := mul_le_mul_of_nonneg_left h2 hI.nonneg
      _ = _ := by ring
  · have h := hm1 z hz
    rw [hA.diag z hz, mul_zero, sub_zero] at h
    have h0 := hA.nonneg _ hz1 z hz
    have hr := hII.range θ hθ _ hz1
    have hr' := hII.range θ hθ z hz
    rw [abs_of_nonneg h0, hK, le_div_iff₀ hγ]
    nlinarith

lemma emp_lip {d m n : ℕ} (c : CertDRO.SGD.Data m → CertDRO.SGD.Data m → ℝ)
    (T : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m)
    (ω : Fin n → CertDRO.SGD.Data m) (θ₁ θ₂ : CertDRO.SGD.Param d) (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (h : ∀ i, |c (T θ₁ (ω i)) (ω i) - c (T θ₂ (ω i)) (ω i)| ≤ Λ) :
    |empLevel T c ω θ₁ - empLevel T c ω θ₂| ≤ Λ := by
  unfold empLevel
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
  have h1 : |∑ i, (c (T θ₁ (ω i)) (ω i) - c (T θ₂ (ω i)) (ω i))| ≤ n * Λ := by
    calc _ ≤ ∑ i, |c (T θ₁ (ω i)) (ω i) - c (T θ₂ (ω i)) (ω i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, Λ := Finset.sum_le_sum (fun i _ => h i)
      _ = n * Λ := by simp
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)⁻¹)]
  rcases Nat.eq_zero_or_pos n with h0 | hp
  · subst h0; simpa using hΛ
  · have hn : (0:ℝ) < n := by exact_mod_cast hp
    calc (n:ℝ)⁻¹ * _ ≤ (n:ℝ)⁻¹ * (n * Λ) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Λ := by field_simp

lemma pop_lip {d m : ℕ} (Z : Set (CertDRO.SGD.Data m)) (c : CertDRO.SGD.Data m → CertDRO.SGD.Data m → ℝ)
    (T : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m)
    (P₀ : Measure (CertDRO.SGD.Data m)) [IsProbabilityMeasure P₀] (hP₀ : P₀ Zᶜ = 0)
    (θ₁ θ₂ : CertDRO.SGD.Param d) (Λ B : ℝ)
    (m1 : AEMeasurable (fun z => c (T θ₁ z) z) P₀) (m2 : AEMeasurable (fun z => c (T θ₂ z) z) P₀)
    (b1 : ∀ z ∈ Z, |c (T θ₁ z) z| ≤ B) (b2 : ∀ z ∈ Z, |c (T θ₂ z) z| ≤ B)
    (h : ∀ z ∈ Z, |c (T θ₁ z) z - c (T θ₂ z) z| ≤ Λ) :
    |popLevel T c P₀ θ₁ - popLevel T c P₀ θ₂| ≤ Λ := by
  have hae : ∀ᵐ z ∂P₀, z ∈ Z := by
    rw [ae_iff]; exact hP₀
  have i1 : Integrable (fun z => c (T θ₁ z) z) P₀ :=
    Integrable.of_bound m1.aestronglyMeasurable B (by filter_upwards [hae] with z hz; simpa using b1 z hz)
  have i2 : Integrable (fun z => c (T θ₂ z) z) P₀ :=
    Integrable.of_bound m2.aestronglyMeasurable B (by filter_upwards [hae] with z hz; simpa using b2 z hz)
  unfold popLevel
  rw [← integral_sub i1 i2]
  have := norm_integral_le_of_norm_le_const (μ := P₀) (f := fun z => c (T θ₁ z) z - c (T θ₂ z) z) (C := Λ)
    (by filter_upwards [hae] with z hz; simpa using h z hz)
  simpa using this


theorem lem5 {d m : ℕ} (Z : Set (CertDRO.SGD.Data m)) (hZ : Convex ℝ Z) (Θ : Set (CertDRO.SGD.Param d))
    (ℓ : CertDRO.SGD.Param d → CertDRO.SGD.Data m → ℝ) (gθ : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Param d)
    (gz : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m) (c : CertDRO.SGD.Data m → CertDRO.SGD.Data m → ℝ) (T : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m)
    (Lθθ Lzz Lθz Lzθ γ Lc Mℓ : ℝ)
    (hA : CertDRO.SGD.AssumptionA Z c) (hB : AssumptionB Θ Z ℓ gθ gz Lθθ Lzz Lθz Lzθ)
    (hγ : Lzz < γ) (hT : IsTransportMap Θ Z ℓ c γ T)
    (hcase : CaseI Z c Lc ∨ CaseII Θ Z ℓ γ Lc Mℓ) :
    ∀ z ∈ Z, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
      |c (T θ₁ z) z - c (T θ₂ z) z| ≤ Lc * Lzθ / (γ - Lzz) * ‖θ₁ - θ₂‖ := by
  intro z hz θ₁ h1 θ₂ h2
  obtain ⟨hLθθ, hLzz, _, hLzθ⟩ := hB.nonneg
  have hγp : 0 < γ := by linarith
  have hc := cdiff Z Θ ℓ c T γ Lc Mℓ hγp hA hT hcase z hz θ₁ h1 θ₂ h2
  have hs := stab Z Θ ℓ gθ gz c T Lθθ Lzz Lθz Lzθ γ hA hB hγ hT z hz θ₁ h1 θ₂ h2
  have hLc : 0 ≤ Lc := by rcases hcase with h | h; exact h.nonneg; exact h.nonneg
  have hg : 0 < γ - Lzz := by linarith
  have : ‖T θ₁ z - T θ₂ z‖ ≤ Lzθ / (γ - Lzz) * ‖θ₁ - θ₂‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hg]; linarith
  calc _ ≤ Lc * ‖T θ₁ z - T θ₂ z‖ := hc
    _ ≤ Lc * (Lzθ / (γ - Lzz) * ‖θ₁ - θ₂‖) := mul_le_mul_of_nonneg_left this hLc
    _ = _ := by ring





theorem devlip {d m n : ℕ} (Z : Set (CertDRO.SGD.Data m)) (hZ : Convex ℝ Z) (Θ : Set (CertDRO.SGD.Param d))
    (ℓ : CertDRO.SGD.Param d → CertDRO.SGD.Data m → ℝ) (gθ : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Param d)
    (gz : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m) (c : CertDRO.SGD.Data m → CertDRO.SGD.Data m → ℝ) (T : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m)
    (P₀ : Measure (CertDRO.SGD.Data m)) [IsProbabilityMeasure P₀]
    (Lθθ Lzz Lθz Lzθ γ Lc Mℓ Mz : ℝ)
    (hZbdd : ∀ z ∈ Z, ‖z‖ ≤ Mz)
    (hA : CertDRO.SGD.AssumptionA Z c) (hB : AssumptionB Θ Z ℓ gθ gz Lθθ Lzz Lθz Lzθ)
    (hγ : Lzz < γ) (hT : IsTransportMap Θ Z ℓ c γ T)
    (hcase : CaseI Z c Lc ∨ CaseII Θ Z ℓ γ Lc Mℓ)
    (hP₀ : P₀ Zᶜ = 0) (hmeas : ∀ θ ∈ Θ, AEMeasurable (fun z => c (T θ z) z) P₀)
    (ω : Fin n → CertDRO.SGD.Data m) (hω : ∀ i, ω i ∈ Z) :
    ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
      |deviation T c P₀ ω θ₁ - deviation T c P₀ ω θ₂| ≤
        2 * Lc * Lzθ / (γ - Lzz) * ‖θ₁ - θ₂‖ := by
  intro θ₁ h1 θ₂ h2
  obtain ⟨_, hLzz, _, hLzθ⟩ := hB.nonneg
  have hγp : 0 < γ := by linarith
  have hg : 0 < γ - Lzz := by linarith
  have hLc : 0 ≤ Lc := by rcases hcase with h | h; exact h.nonneg; exact h.nonneg
  obtain ⟨K, hKc⟩ : ∃ K, (CaseI Z c Lc ∧ K = 2 * Lc * Mz) ∨ (CaseII Θ Z ℓ γ Lc Mℓ ∧ K = Mℓ / γ) := by
    rcases hcase with h | h
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨h, rfl⟩⟩
  set Λ := Lc * Lzθ / (γ - Lzz) * ‖θ₁ - θ₂‖ with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hl5 := lem5 Z hZ Θ ℓ gθ gz c T Lθθ Lzz Lθz Lzθ γ Lc Mℓ hA hB hγ hT hcase
  have he := emp_lip c T ω θ₁ θ₂ Λ hΛ0 (fun i => hl5 _ (hω i) θ₁ h1 θ₂ h2)
  have hp := pop_lip Z c T P₀ hP₀ θ₁ θ₂ Λ K (hmeas θ₁ h1) (hmeas θ₂ h2)
    (fun z hz => cbound Z Θ ℓ c T γ Lc Mℓ Mz K hγp hZbdd hA hT hKc z hz θ₁ h1)
    (fun z hz => cbound Z Θ ℓ c T γ Lc Mℓ Mz K hγp hZbdd hA hT hKc z hz θ₂ h2)
    (fun z hz => hl5 z hz θ₁ h1 θ₂ h2)
  unfold deviation
  have h3 : |(empLevel T c ω θ₁ - popLevel T c P₀ θ₁) - (empLevel T c ω θ₂ - popLevel T c P₀ θ₂)| ≤ 2 * Λ := by
    have : (empLevel T c ω θ₁ - popLevel T c P₀ θ₁) - (empLevel T c ω θ₂ - popLevel T c P₀ θ₂)
      = (empLevel T c ω θ₁ - empLevel T c ω θ₂) - (popLevel T c P₀ θ₁ - popLevel T c P₀ θ₂) := by ring
    rw [this]
    calc _ ≤ |empLevel T c ω θ₁ - empLevel T c ω θ₂| + |popLevel T c P₀ θ₁ - popLevel T c P₀ θ₂| := abs_sub _ _
      _ ≤ Λ + Λ := add_le_add he hp
      _ = 2 * Λ := by ring
  calc _ ≤ _ := abs_abs_sub_abs_le_abs_sub _ _
    _ ≤ 2 * Λ := h3
    _ = _ := by rw [hΛ]; ring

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

theorem solution {d m n : ℕ} (Z : Set (CertDRO.SGD.Data m)) (hZ : Convex ℝ Z) (Θ : Set (CertDRO.SGD.Param d))
    (ℓ : CertDRO.SGD.Param d → CertDRO.SGD.Data m → ℝ) (gθ : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Param d)
    (gz : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m) (c : CertDRO.SGD.Data m → CertDRO.SGD.Data m → ℝ) (T : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m)
    (P₀ : Measure (CertDRO.SGD.Data m)) [IsProbabilityMeasure P₀]
    (Lθθ Lzz Lθz Lzθ γ Lc Mℓ Mz K t : ℝ)
    (hZbdd : ∀ z ∈ Z, ‖z‖ ≤ Mz)
    (hA : CertDRO.SGD.AssumptionA Z c) (hB : AssumptionB Θ Z ℓ gθ gz Lθθ Lzz Lθz Lzθ)
    (hγ : Lzz < γ) (hLc : 0 < Lc) (hLzθ : 0 < Lzθ) (ht : 0 < t)
    (hT : IsTransportMap Θ Z ℓ c γ T)
    (hP₀ : P₀ Zᶜ = 0) (hmeas : ∀ θ ∈ Θ, AEMeasurable (fun z => c (T θ z) z) P₀)
    (hcase : (CaseI Z c Lc ∧ K = 2 * Lc * Mz) ∨ (CaseII Θ Z ℓ γ Lc Mℓ ∧ K = Mℓ / γ)) :
    (Measure.pi fun _ : Fin n => P₀) {ω | t ≤ ⨆ θ : Θ, deviation T c P₀ ω θ} ≤
      2 * (Metric.coveringNumber (Real.toNNReal ((γ - Lzz) * t / (4 * Lc * Lzθ))) Θ : ENNReal) *
        ENNReal.ofReal (Real.exp (-(n : ℝ) * t ^ 2 / (8 * K ^ 2))) := by
  obtain ⟨_, hLzz, _, _⟩ := hB.nonneg
  have hγp : 0 < γ := by linarith
  have hg : 0 < γ - Lzz := by linarith
  set ε : NNReal := Real.toNNReal ((γ - Lzz) * t / (4 * Lc * Lzθ)) with hε
  have hεpos : 0 < (γ - Lzz) * t / (4 * Lc * Lzθ) := by positivity
  have hεR : (ε : ℝ) = (γ - Lzz) * t / (4 * Lc * Lzθ) := Real.coe_toNNReal _ hεpos.le
  set Λ : ℝ := 2 * Lc * Lzθ / (γ - Lzz) with hΛ
  have hΛε : Λ * ε = t / 2 := by
    rw [hεR, hΛ]; field_simp; ring
  have hΛ0 : 0 ≤ Λ := by positivity
  have hexpp : (0:ℝ) < Real.exp (-(n : ℝ) * t ^ 2 / (8 * K ^ 2)) := Real.exp_pos _
  by_cases hN : Metric.coveringNumber ε Θ = ⊤
  · rw [hN]
    have : (0:ENNReal) < ENNReal.ofReal (Real.exp (-(n : ℝ) * t ^ 2 / (8 * K ^ 2))) := ENNReal.ofReal_pos.mpr hexpp
    rw [ENat.toENNReal_top, ENNReal.mul_top (by norm_num), ENNReal.top_mul this.ne']
    exact le_top
  set C := Metric.minimalCover ε Θ with hC
  have hCsub : C ⊆ Θ := Metric.minimalCover_subset
  have hCfin : C.Finite := Metric.finite_minimalCover
  have hCcov := Metric.isCover_minimalCover hN
  have hCenc : C.encard = Metric.coveringNumber ε Θ := Metric.encard_minimalCover hN
  set S := hCfin.toFinset with hS
  have hcard : (Metric.coveringNumber ε Θ : ENNReal) = (S.card : ENNReal) := by
    rw [← hCenc, hCfin.encard_eq_coe_toFinset_card]; simp; rfl
  rw [hcard]
  -- pointwise bound
  have hbd : ∀ θ ∈ Θ, ∀ z ∈ Z, |c (T θ z) z| ≤ K := fun θ hθ z hz =>
    cbound Z Θ ℓ c T γ Lc Mℓ Mz K hγp hZbdd hA hT hcase z hz θ hθ
  have hcaseI : CaseI Z c Lc ∨ CaseII Θ Z ℓ γ Lc Mℓ := by
    rcases hcase with h | h; exact Or.inl h.1; exact Or.inr h.1
  set μ : Measure (Fin n → CertDRO.SGD.Data m) := Measure.pi fun _ : Fin n => P₀ with hμ
  have hev : ∀ i : Fin n, MeasurePreserving (fun ω : Fin n → CertDRO.SGD.Data m => ω i) μ P₀ :=
    fun i => measurePreserving_eval (fun _ : Fin n => P₀) i
  have hbad : μ {ω : Fin n → CertDRO.SGD.Data m | ∃ j, ω j ∉ Z} = 0 := by
    have : {ω : Fin n → CertDRO.SGD.Data m | ∃ j, ω j ∉ Z} = ⋃ j, (fun ω : Fin n → CertDRO.SGD.Data m => ω j) ⁻¹' Zᶜ := by
      ext ω; simp
    rw [this]
    refine measure_iUnion_null (fun j => ?_)
    exact (hev j).quasiMeasurePreserving.preimage_null hP₀
  have hsub : {ω : Fin n → CertDRO.SGD.Data m | t ≤ ⨆ θ : Θ, deviation T c P₀ ω θ} ⊆
      (⋃ θ ∈ S, {ω : Fin n → CertDRO.SGD.Data m | t / 2 ≤ deviation T c P₀ ω θ}) ∪ {ω : Fin n → CertDRO.SGD.Data m | ∃ j, ω j ∉ Z} := by
    intro ω hω
    by_cases hωZ : ∃ j, ω j ∉ Z
    · exact Or.inr hωZ
    left
    push Not at hωZ
    simp only [Set.mem_setOf_eq] at hω
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_le] at hcon
    -- hcon : ∀ θ ∈ S, dev θ < t/2
    by_cases hΘ : Θ = ∅
    · subst hΘ
      have : (⨆ θ : (∅ : Set (CertDRO.SGD.Param d)), deviation T c P₀ ω θ) = 0 := by
        haveI : IsEmpty (∅ : Set (CertDRO.SGD.Param d)) := inferInstance
        exact Real.iSup_of_isEmpty _
      linarith
    have hΘne : Θ.Nonempty := Set.nonempty_iff_ne_empty.mpr hΘ
    haveI : Nonempty Θ := hΘne.to_subtype
    have hCne : C.Nonempty := hCcov.nonempty hΘne
    have hSne : S.Nonempty := by
      obtain ⟨x, hx⟩ := hCne
      exact ⟨x, by simpa [hS] using hx⟩
    set M := S.sup' hSne (fun θ => deviation T c P₀ ω θ) with hM
    have hMlt : M < t / 2 := by
      rw [hM, Finset.sup'_lt_iff]
      intro θ hθ; exact hcon θ hθ
    have hbound : ∀ θ : Θ, deviation T c P₀ ω θ ≤ M + t / 2 := by
      intro θ
      have hcov := (Metric.isCover_iff_subset_iUnion_closedEBall.mp hCcov) θ.2
      simp only [Set.mem_iUnion] at hcov
      obtain ⟨y, hy, hyd⟩ := hcov
      have hyS : y ∈ S := by simpa [hS] using hy
      have hdist : ‖(θ : CertDRO.SGD.Param d) - y‖ ≤ ε := by
        have : edist (θ : CertDRO.SGD.Param d) y ≤ ε := hyd
        rw [edist_le_coe] at this
        have h2 : dist (θ : CertDRO.SGD.Param d) y ≤ ε := by exact_mod_cast this
        simpa [dist_eq_norm] using h2
      have hl := devlip Z hZ Θ ℓ gθ gz c T P₀ Lθθ Lzz Lθz Lzθ γ Lc Mℓ Mz hZbdd hA hB hγ hT
        (by rcases hcase with h | h; exact Or.inl h.1; exact Or.inr h.1) hP₀ hmeas ω hωZ θ θ.2 y (hCsub hy)
      have h1 : deviation T c P₀ ω θ - deviation T c P₀ ω y ≤ Λ * ε := by
        have := (abs_le.mp hl).2
        calc _ ≤ 2 * Lc * Lzθ / (γ - Lzz) * ‖(θ : CertDRO.SGD.Param d) - y‖ := this
          _ ≤ Λ * ε := mul_le_mul_of_nonneg_left hdist hΛ0
      have h2 : deviation T c P₀ ω y ≤ M := Finset.le_sup' (fun θ => deviation T c P₀ ω θ) hyS
      linarith
    have : (⨆ θ : Θ, deviation T c P₀ ω θ) ≤ M + t / 2 := ciSup_le hbound
    linarith
  calc μ {ω : Fin n → CertDRO.SGD.Data m | t ≤ ⨆ θ : Θ, deviation T c P₀ ω θ}
      ≤ μ ((⋃ θ ∈ S, {ω : Fin n → CertDRO.SGD.Data m | t / 2 ≤ deviation T c P₀ ω θ}) ∪ {ω : Fin n → CertDRO.SGD.Data m | ∃ j, ω j ∉ Z}) := measure_mono hsub
    _ ≤ μ (⋃ θ ∈ S, {ω : Fin n → CertDRO.SGD.Data m | t / 2 ≤ deviation T c P₀ ω θ}) + μ {ω : Fin n → CertDRO.SGD.Data m | ∃ j, ω j ∉ Z} := measure_union_le _ _
    _ = μ (⋃ θ ∈ S, {ω : Fin n → CertDRO.SGD.Data m | t / 2 ≤ deviation T c P₀ ω θ}) := by rw [hbad, add_zero]
    _ ≤ ∑ θ ∈ S, μ {ω : Fin n → CertDRO.SGD.Data m | t / 2 ≤ deviation T c P₀ ω θ} := measure_biUnion_finset_le _ _
    _ ≤ ∑ θ ∈ S, 2 * ENNReal.ofReal (Real.exp (-(n : ℝ) * t ^ 2 / (8 * K ^ 2))) := by
      apply Finset.sum_le_sum
      intro θ hθ
      have hθΘ : θ ∈ Θ := hCsub (by simpa [hS] using hθ)
      exact hoeff_fixed (n := n) P₀ (fun z => c (T θ z) z) (hmeas θ hθΘ) K t ht
        (by
          have hae : ∀ᵐ z ∂P₀, z ∈ Z := by rw [ae_iff]; exact hP₀
          filter_upwards [hae] with z hz using hbd θ hθΘ z hz)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
