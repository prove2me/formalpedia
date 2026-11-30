-- Prove2me | solution 1 for GlobalTheory.FactorDegreeZero.factor_degree_zero_normal_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:33:25.76696+00:00
-- url     : https://prove2.me/submissions/f1c04149-be30-41fa-9feb-900e709e1c83

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_cc.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingHolomorphicExpLogConvexStatement
import Definitions.hex_85.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplierExponentialHolomorphicLocalStatement
import Definitions.hex_59.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleHolomorphicCoboundaryLocalStatement
import Definitions.hex_db.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicCocycleTranslationCoboundaryStatement
import Definitions.hex_89.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorOfAutomorphyLogarithm
import Theorems.hex_9c.hex_71.Thm_GlobalTheory_FactorDegreeZero_transl_inr
import Theorems.hex_88.hex_00.Thm_GlobalTheory_FactorDegreeZero_transl_transl
import Theorems.hex_81.hex_59.Thm_GlobalTheory_FactorDegreeZero_transl_comm
import Theorems.hex_20.hex_39.Thm_GlobalTheory_FactorDegreeZero_transl_shift
import Theorems.hex_7e.hex_67.Thm_GlobalTheory_FactorDegreeZero_transl_mem
import Theorems.hex_92.hex_1b.Thm_GlobalTheory_FactorDegreeZero_single_mem_stdLat
import Theorems.hex_18.hex_9f.Thm_GlobalTheory_FactorDegreeZero_differentiableOn_transl
import Theorems.hex_57.hex_95.Thm_GlobalTheory_FactorDegreeZero_eq_of_eq_on_basis
import Theorems.hex_80.hex_1a.Thm_GlobalTheory_T_cocycle_holomorphic_coboundary_local
import Theorems.hex_2d.hex_62.Thm_GlobalTheory_T_multiplier_exponential_holomorphic_local
import Theorems.hex_75.hex_aa.Thm_GlobalTheory_T_nonvanishing_holomorphic_exp_log_convex
import Theorems.hex_c4.hex_52.Thm_GlobalTheory_T_periodic_cocycle_translation_coboundary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FactorDegreeZero
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.FactorDegreeZero
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ (u : Fl g → Pt E g → ℂ), IsFactor B τ (stdLat g) u → (∀ b ∈ B, ∃ f : Fl g → (Fin g → ℂ) → ℂ, (∀ l ∈ stdLat g, Differentiable ℂ (f l) ∧ ∀ z, u l (b, z) = Complex.exp (2 * π * Complex.I * f l z)) ∧ ∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, ∀ z, f l (z + per (τ b) l') + f l' z - f l' (z + per (τ b) l) - f l z = 0) → ∀ b₀ ∈ B, ∃ U : Set E, IsOpen U ∧ b₀ ∈ U ∧ U ⊆ B ∧ IsPreconnected U ∧ ∃ s : Fl g → E → ℂ, (∀ l ∈ stdLat g, ContinuousOn (s l) U) ∧ (∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, ∀ b ∈ U, s (l + l') b = s l b + s l' b) ∧ ∃ φ : Pt E g → ℂ, IsBundleIso U τ (stdLat g) (fun l P => Complex.exp (2 * π * Complex.I * s l P.1)) u φ := by
  intro g E _ _ _ B τ hτ u hu hdeg b₀ hb₀
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hτ.1 b₀ hb₀
  have hcov0 : cov (Metric.ball b₀ r₀) g ⊆ cov B g := Set.prod_mono hball le_rfl
  have hV : IsOpen (cov (Metric.ball b₀ r₀) g) := Metric.isOpen_ball.prod isOpen_univ
  have hVc : Convex ℝ (cov (Metric.ball b₀ r₀) g) := (convex_ball b₀ r₀).prod convex_univ
  have hlog : ∀ i : Fin g ⊕ Fin g, ∃ A : Pt E g → ℂ, DifferentiableOn ℂ A (cov (Metric.ball b₀ r₀) g) ∧
      ∀ P ∈ cov (Metric.ball b₀ r₀) g, u (Pi.single i 1) P = Complex.exp (A P) := fun i =>
    GlobalTheory.T.nonvanishing_holomorphic_exp_log_convex hV hVc _ ((hu.1 _ (single_mem_stdLat i)).1.mono hcov0)
      (fun P hP => (hu.1 _ (single_mem_stdLat i)).2 P (hcov0 hP))
  choose A hAd hAe using hlog
  have hc : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  obtain ⟨a, ha_def⟩ : ∃ a : Fin g ⊕ Fin g → Pt E g → ℂ, a = fun i P => A i P * (2 * π * Complex.I)⁻¹ :=
    ⟨_, rfl⟩
  have hae : ∀ i, ∀ P ∈ cov (Metric.ball b₀ r₀) g,
      u (Pi.single i 1) P = Complex.exp (2 * π * Complex.I * a i P) := by
    intro i P hP
    rw [hAe i P hP, ha_def]
    congr 1
    field_simp
  have had : ∀ i, DifferentiableOn ℂ (a i) (cov (Metric.ball b₀ r₀) g) := fun i => by
    rw [ha_def]
    exact (hAd i).mul_const _
  have hcomm := GlobalTheory.T.multiplier_exponential_holomorphic_local (τ := τ) u a hae (fun i => (had i).continuousOn)
    (fun b hb => hdeg b (hball hb))

  obtain ⟨r₁, hr₁, hb1, ψ₁, hψ₁d, hψ₁⟩ := GlobalTheory.T.cocycle_holomorphic_coboundary_local (U := Metric.ball b₀ r₀) Metric.isOpen_ball
    (fun k => a (Sum.inr k)) (fun k => had _)
    (fun k j P hP => by simpa only [transl_inr] using hcomm (Sum.inr k) (Sum.inr j) P hP)
    b₀ (Metric.mem_ball_self hr₀)
  have h10 : cov (Metric.ball b₀ r₁) g ⊆ cov (Metric.ball b₀ r₀) g := Set.prod_mono hb1 le_rfl
  have hτ1 : IsPeriodMap (Metric.ball b₀ r₁) τ := ⟨Metric.isOpen_ball,
    fun i j => (hτ.2.1 i j).mono (hb1.trans hball), fun b hb => hτ.2.2 b (hball (hb1 hb))⟩

  obtain ⟨a', ha'⟩ : ∃ a' : Fin g → Pt E g → ℂ, a' = fun k P =>
      a (Sum.inl k) P - (ψ₁ (transl τ (Pi.single (Sum.inl k) 1) P) - ψ₁ P) := ⟨_, rfl⟩
  have ha'd : ∀ k, DifferentiableOn ℂ (a' k) (cov (Metric.ball b₀ r₁) g) := fun k => by
    rw [ha']
    exact ((had _).mono h10).sub ((hψ₁d.comp (differentiableOn_transl hτ1.2.1 _)
      (fun P hP => transl_mem τ _ hP)).sub hψ₁d)
  have ha'per : ∀ k j, ∀ P ∈ cov (Metric.ball b₀ r₁) g, a' k (P.1, P.2 + Pi.single j 1) = a' k P := by
    intro k j P hP
    have h1 := hcomm (Sum.inl k) (Sum.inr j) P (h10 hP)
    rw [transl_inr] at h1
    have h2 := hψ₁ j (transl τ (Pi.single (Sum.inl k) 1) P) (transl_mem τ _ hP)
    have h3 := hψ₁ j P hP
    have h4 := transl_shift τ (Pi.single (Sum.inl k) 1) P (Pi.single j 1)
    rw [ha']
    dsimp only
    rw [h4]
    linear_combination h1 - h2 + h3
  have ha'comm : ∀ k j, ∀ P ∈ cov (Metric.ball b₀ r₁) g,
      a' k (transl τ (Pi.single (Sum.inl j) 1) P) + a' j P =
      a' j (transl τ (Pi.single (Sum.inl k) 1) P) + a' k P := by
    intro k j P hP
    have h1 := hcomm (Sum.inl k) (Sum.inl j) P (h10 hP)
    have h2 := transl_comm τ (Pi.single (Sum.inl k) 1) (Pi.single (Sum.inl j) 1) P
    rw [ha']
    dsimp only
    rw [h2]
    linear_combination h1
  obtain ⟨r₂, hr₂, hb2, ψ₂, s', hψ₂d, hψ₂per, hs'c, hψ₂⟩ :=
    GlobalTheory.T.periodic_cocycle_translation_coboundary hτ1 a' ha'd ha'per ha'comm b₀ (Metric.mem_ball_self hr₁)
  have h21 : cov (Metric.ball b₀ r₂) g ⊆ cov (Metric.ball b₀ r₁) g := Set.prod_mono hb2 le_rfl
  obtain ⟨s, hs⟩ : ∃ s : Fl g → E → ℂ, s = fun l b => ∑ k, (l (Sum.inl k) : ℂ) * s' k b := ⟨_, rfl⟩
  have hsadd : ∀ l l' b, s (l + l') b = s l b + s l' b := by
    intro l l' b
    simp only [hs, Pi.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
  obtain ⟨φ, hφ⟩ : ∃ φ : Pt E g → ℂ, φ = fun P => Complex.exp (2 * π * Complex.I * (ψ₁ P + ψ₂ P)) :=
    ⟨_, rfl⟩
  have hφd : DifferentiableOn ℂ φ (cov (Metric.ball b₀ r₂) g) := by
    rw [hφ]
    exact (((hψ₁d.mono h21).add hψ₂d).const_mul _).cexp
  have hφ0 : ∀ P, φ P ≠ 0 := fun P => by rw [hφ]; exact Complex.exp_ne_zero _
  refine ⟨Metric.ball b₀ r₂, Metric.isOpen_ball, Metric.mem_ball_self hr₂,
    (hb2.trans hb1).trans hball, (convex_ball b₀ r₂).isPreconnected, s, ?_, ?_, φ, hφd,
    fun P _ => hφ0 P, ?_⟩
  · intro l _
    rw [hs]
    exact continuousOn_finset_sum _ fun k _ => continuousOn_const.mul (hs'c k)
  · intro l _ l' _ b _
    exact hsadd l l' b

  obtain ⟨j, hj⟩ : ∃ j : Fl g → Pt E g → ℂ, j = fun l P =>
      φ (transl τ l P) * Complex.exp (2 * π * Complex.I * s l P.1) * (φ P)⁻¹ := ⟨_, rfl⟩
  have hjc : ∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, ∀ P ∈ cov (Metric.ball b₀ r₂) g,
      j (l + l') P = j l (transl τ l' P) * j l' P := by
    intro l _ l' _ P _
    rw [hj]
    dsimp only
    rw [transl_transl, hsadd, mul_add, Complex.exp_add]
    have : (transl τ l' P).1 = P.1 := rfl
    rw [this]
    field_simp [hφ0]
  have hj0 : ∀ l ∈ stdLat g, ∀ P ∈ cov (Metric.ball b₀ r₂) g, j l P ≠ 0 := by
    intro l _ P _
    rw [hj]
    exact mul_ne_zero (mul_ne_zero (hφ0 _) (Complex.exp_ne_zero _)) (inv_ne_zero (hφ0 _))
  have hgen : ∀ i, ∀ P ∈ cov (Metric.ball b₀ r₂) g, j (Pi.single i 1) P = u (Pi.single i 1) P := by
    intro i P hP
    rw [hae i P (h10 (h21 hP)), hj]
    dsimp only
    rw [mul_inv_eq_iff_eq_mul₀ (hφ0 P)]
    rcases i with k | k
    · have hsk : s (Pi.single (Sum.inl k) 1) P.1 = s' k P.1 := by
        rw [hs]
        dsimp only
        rw [Finset.sum_eq_single k (fun m _ hm => by simp [Pi.single_apply, hm]) (by simp)]
        simp
      have h2 := hψ₂ k P hP
      rw [ha'] at h2
      dsimp only at h2
      rw [hsk, hφ]
      dsimp only
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      linear_combination (2 * π * Complex.I) * h2
    · have hsk : s (Pi.single (Sum.inr k) 1) P.1 = 0 := by
        rw [hs]
        simp [Pi.single_apply]
      rw [hsk, transl_inr]
      have h1 := hψ₁ k P (h21 hP)
      have h2 := hψ₂per k P hP
      rw [hφ]
      dsimp only
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      linear_combination (2 * π * Complex.I) * (h1 + h2)
  have hu' : ∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, ∀ P ∈ cov (Metric.ball b₀ r₂) g,
      u (l + l') P = u l (transl τ l' P) * u l' P := fun l hl l' hl' P hP =>
    hu.2 l hl l' hl' P (hcov0 (h10 (h21 hP)))
  have hu0 : ∀ l ∈ stdLat g, ∀ P ∈ cov (Metric.ball b₀ r₂) g, u l P ≠ 0 := fun l hl P hP =>
    (hu.1 l hl).2 P (hcov0 (h10 (h21 hP)))
  have heq := eq_of_eq_on_basis j u hjc hj0 hu' hu0 hgen
  intro l hl P hP
  have h := heq l hl P hP
  rw [hj] at h
  dsimp only at h
  rw [← h]
  field_simp [hφ0]
end GlobalTheory.FactorDegreeZero
