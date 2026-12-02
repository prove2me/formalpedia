-- Prove2me | solution 1 for UnitaryProducts.PaperProof.ex_gap_adapted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:41:54.076327+00:00
-- url     : https://prove2.me/submissions/e1c6e467-c02a-4c98-b012-3cd98f9b8ffd

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_9c.hex_25.Def_UnitaryProducts_PaperProof_GapAdapted
public import Theorems.hex_10.hex_a9.Thm_UnitaryProducts_PaperProof_interp_gap_lipschitz
public import Theorems.hex_33.hex_5b.Thm_UnitaryProducts_PaperProof_gapInterp_width
public import Theorems.hex_52.hex_75.Thm_UnitaryProducts_PaperProof_interp_gap_le_two
public import Theorems.hex_a4.hex_1b.Thm_UnitaryProducts_PaperProof_gap_normalization_pos
public import Theorems.hex_5c.hex_f3.Thm_UnitaryProducts_PaperProof_gap_schedule_endpoint
public import Theorems.hex_8e.hex_fc.Thm_UnitaryProducts_PaperProof_gap_schedule_derivative
public import Theorems.hex_5a.hex_20.Thm_UnitaryProducts_PaperProof_gap_derivative_supNorm_le
public import Theorems.hex_5f.hex_ef.Thm_UnitaryProducts_PaperProof_gap_derivative_lipschitz
public import Theorems.hex_c8.hex_5e.Thm_UnitaryProducts_PaperProof_gap_derivative_endpoints
public import Theorems.hex_38.hex_c9.Thm_UnitaryProducts_PaperProof_ex_unit_transfer_bounds
public import Theorems.hex_47.hex_25.Thm_UnitaryProducts_Paper_hasSampleWidth_iff
public import Theorems.hex_24.hex_19.Thm_UnitaryProducts_Paper_walkCubic_sample
public import Theorems.hex_6d.hex_a2.Thm_UnitaryProducts_commute_specProj
public import Theorems.hex_72.hex_2f.Thm_UnitaryProducts_continuousOn_of_norm_sub_le
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_59.hex_05.Thm_UnitaryProducts_isStarProjection_specProj
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Real Set Matrix MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin (d + 1)) (𝕜 := ℂ)
namespace UnitaryProducts.PaperProof
theorem _root_.solution (H₀ H₁ : 𝕄) (h₀ : H₀.IsHermitian) (h₁ : H₁.IsHermitian)
    (hn₀ : ‖H₀‖ ≤ 1) (hn₁ : ‖H₁‖ ≤ 1)
    (Γ : ℝ → ℝ) (hΓ : ∀ x ∈ Icc (0 : ℝ) 1, IsLeastGap H₀ H₁ h₀ h₁ x (Γ x))
    (Γstar : ℝ) (hΓstar : 0 < Γstar) (hΓlow : ∀ x ∈ Icc (0 : ℝ) 1, Γstar ≤ Γ x)
    (p : ℝ) (hp : 1 < p) (u : ℝ → ℝ) (hu0 : u 0 = 0)
    (hurange : MapsTo u (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1))
    (hu : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt u ((∫ x in (0 : ℝ)..1, Γ x ^ (-p)) * Γ (u s) ^ p) (Icc 0 1) s) :
    let cp := ∫ x in (0 : ℝ)..1, Γ x ^ (-p)
    let H := fun s ↦ gapInterp H₀ H₁ (u s)
    let Hd := fun s ↦ (cp * Γ (u s) ^ p) • (H₁ - H₀)
    u 1 = 1 ∧ H 0 = H₀ ∧ H 1 = H₁ ∧
    (IsTimeDepHamiltonian H) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s) ∧
    DifferentiableOn ℝ H (Icc (0 : ℝ) 1) ∧
    ContinuousOn Hd (Icc (0 : ℝ) 1) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, derivWithin H (Icc (0 : ℝ) 1) s = Hd s) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ i k,
      |(gapInterp_hermitian h₀ h₁ (u s)).eigenvalues i -
        (gapInterp_hermitian h₀ h₁ (u s)).eigenvalues k| ≤ 2) ∧
    (2 : ℝ) < 2 * π ∧
    ‖Hd 0‖ + ‖Hd 1‖ = cp * ‖H₁ - H₀‖ * (Γ 0 ^ p + Γ 1 ^ p) ∧
    unitSupNorm Hd ≤ 2 ^ p * cp * ‖H₁ - H₀‖ ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Hd t - Hd s‖ ≤ p * 4 ^ p * cp ^ 2 * ‖H₁ - H₀‖ ^ 2 * |t - s|) ∧
    (let P := specProj h₀ {h₀.eigenvalues₀ ⟨Fin.last d, by simp⟩}
     let Q := specProj h₁ {h₁.eigenvalues₀ ⟨Fin.last d, by simp⟩}
     IsStarProjection P ∧ IsStarProjection Q ∧ Commute P (H 0) ∧ Commute Q (H 1) ∧
     ∀ (U : ℝ → 𝕄) (T k : ℕ), 0 < T →
       IsEvolution (fun t ↦ H (t / T)) U 0 T →
       ∀ (C : NNReal) (δ : ℝ), 0 < δ → ‖(1 - Q) * U T * P‖ ≤ (C : ℝ) / T →
       let σ := ⨆ s : Icc (0 : ℝ) 1, ⨆ i : Fin (d + 1),
         (Finset.univ.filter fun j ↦ truncHerm k (H s) i j ≠ H s i j).card
       2 * ((C : ℝ) + hamiltonianEnergy 2
         (p * 4 ^ p * cp ^ 2 * ‖H₁ - H₀‖ ^ 2) H) / δ ≤ T →
       Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹ ≤ δ / (2 * T) →
       ‖(1 - Q) * (unitProduct (fun s ↦ scalarEntryMap (truncBits k) (H s)) T).1 * P‖ ≤ δ) := by
  intro cp H Hd
  let D := H₁ - H₀
  have hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < Γ x := fun x hx ↦ hΓstar.trans_le (hΓlow x hx)
  have hbounds : ∀ x ∈ Icc (0 : ℝ) 1, Γ x ∈ Icc (0 : ℝ) 2 :=
    fun x hx ↦ ⟨(hpos x hx).le, interp_gap_le_two h₀ h₁ hn₀ hn₁ hx (hΓ x hx)⟩
  have hΓlip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |Γ x - Γ y| ≤ 2 * ‖D‖ * |x - y| :=
    fun x hx y hy ↦ interp_gap_lipschitz h₀ h₁ Γ hΓstar hΓ hΓlow hx hy
  have hΓcont : ContinuousOn Γ (Icc (0 : ℝ) 1) := continuousOn_of_norm_sub_le
    (fun x hx y hy ↦ by simpa only [Real.norm_eq_abs] using hΓlip y hy x hx)
  have hcp : 0 ≤ cp := (gap_normalization_pos hΓcont hpos p).le
  have hu1 : u 1 = 1 := gap_schedule_endpoint hΓcont hpos hu0 hurange hu
  have hH0 : H 0 = H₀ := by simp [H, gapInterp, hu0]
  have hH1 : H 1 = H₁ := by simp [H, gapInterp, hu1]
  have hH : IsTimeDepHamiltonian H :=
    fun s _ ↦ gapInterp_hermitian h₀ h₁ (u s)
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s :=
    fun s hs ↦ gap_schedule_derivative H₀ H₁ (hu s hs)
  have hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Hd t - Hd s‖ ≤ p * 4 ^ p * cp ^ 2 * ‖D‖ ^ 2 * |t - s| :=
    fun s hs t ht ↦ gap_derivative_lipschitz D hp.le hcp hbounds hΓlip hurange hu hs ht
  have hc : DifferentiableOn ℝ H (Icc (0 : ℝ) 1) :=
    fun s hs ↦ (hd s hs).differentiableWithinAt
  have hdc : ContinuousOn Hd (Icc (0 : ℝ) 1) := continuousOn_of_norm_sub_le hlip
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1, derivWithin H (Icc (0 : ℝ) 1) s = Hd s :=
    fun s hs ↦ (hd s hs).derivWithin ((uniqueDiffOn_Icc (by norm_num)) s hs)
  have hwidth : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i k,
      |(gapInterp_hermitian h₀ h₁ (u s)).eigenvalues i -
        (gapInterp_hermitian h₀ h₁ (u s)).eigenvalues k| ≤ 2 :=
    fun s hs i k ↦ gapInterp_width h₀ h₁ hn₀ hn₁ (hurange hs) i k
  have hends : ‖Hd 0‖ + ‖Hd 1‖ = cp * ‖D‖ * (Γ 0 ^ p + Γ 1 ^ p) :=
    gap_derivative_endpoints D hcp (hpos 0 (by norm_num)).le (hpos 1 (by norm_num)).le hu0 hu1
  have hsup : unitSupNorm Hd ≤ 2 ^ p * cp * ‖D‖ :=
    gap_derivative_supNorm_le D (by linarith) hcp hbounds hurange
  have hnonresonant : (2 : ℝ) < 2 * π := by linarith [pi_gt_three]
  refine ⟨hu1, hH0, hH1, hH, hd, hc, hdc, hderiv, hwidth,
    hnonresonant, hends, hsup, hlip, ?_⟩
  let P := specProj h₀ {h₀.eigenvalues₀ ⟨Fin.last d, by simp⟩}
  let Q := specProj h₁ {h₁.eigenvalues₀ ⟨Fin.last d, by simp⟩}
  have hP : IsStarProjection P := isStarProjection_specProj h₀ _
  have hQ : IsStarProjection Q := isStarProjection_specProj h₁ _
  have hPc : Commute P (H 0) := by rw [hH0]; exact commute_specProj h₀ _
  have hQc : Commute Q (H 1) := by rw [hH1]; exact commute_specProj h₁ _
  refine ⟨hP, hQ, hPc, hQc, ?_⟩
  intro U T k hT hU C δ hδ hcont
  have hderivLip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖derivWithin H (Icc (0 : ℝ) 1) t - derivWithin H (Icc (0 : ℝ) 1) s‖ ≤
        p * 4 ^ p * cp ^ 2 * ‖H₁ - H₀‖ ^ 2 * |t - s| := by
    intro s hs t ht
    rw [hderiv s hs, hderiv t ht]
    exact hlip s hs t ht
  have hsampleWidth : ∀ j : ℕ, ∀ hj : j ≤ T, ∀ i q,
      |(hH _ (walkCubic_sample hj)).eigenvalues i -
        (hH _ (walkCubic_sample hj)).eigenvalues q| ≤ 2 :=
    fun j hj i q ↦ hwidth _ (walkCubic_sample hj) i q
  exact ex_unit_transfer_bounds 2 hnonresonant H U T k hT hH
    (p * 4 ^ p * cp ^ 2 * ‖H₁ - H₀‖ ^ 2)
    ⟨fun s hs ↦ (hc s hs).hasDerivWithinAt, hderivLip⟩
    ((hasSampleWidth_iff hH).2 hsampleWidth) hU
    P Q hP hQ hPc hQc C δ hδ hcont
end UnitaryProducts.PaperProof
