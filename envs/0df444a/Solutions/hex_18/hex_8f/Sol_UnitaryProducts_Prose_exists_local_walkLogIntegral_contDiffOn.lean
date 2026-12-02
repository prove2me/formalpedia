-- Prove2me | solution 1 for UnitaryProducts.Prose.exists_local_walkLogIntegral_contDiffOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:42:40.56057+00:00
-- url     : https://prove2.me/submissions/0e9a7fdc-3400-45e8-b6a8-cd1d7808fcc8

module
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Topology.MetricSpace.Thickening
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
public import Theorems.hex_29.hex_56.Thm_UnitaryProducts_Prose_walkLogIntegral_contDiffOn_of_contDiffOn
public import Theorems.hex_1d.hex_ca.Thm_UnitaryProducts_Prose_isUnit_walkLogChord_of_centered
public import Theorems.hex_e0.hex_7d.Thm_UnitaryProducts_Prose_eventually_window_in_principal_turn
public import Theorems.hex_77.hex_f9.Thm_UnitaryProducts_Prose_evol_sub_scalar_one
public import Theorems.hex_7a.hex_e1.Thm_UnitaryProducts_Prose_norm_center_lt_pi_of_open_turn
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
public import Theorems.hex_a7.hex_84.Thm_UnitaryProducts_walkLogIntegral_evol
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator Pointwise
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {H W : ℝ → 𝕄} {a : ℝ → ℝ} {w : ℝ}
    (hw : w < 2 * π) (ha : ContinuousOn a (Icc (0 : ℝ) 1))
    (hc : ContDiffOn ℝ 2 W (Icc (0 : ℝ) 1))
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (he : ∀ s ∈ Icc (0 : ℝ) 1, evol (H s) 1 = W s)
    (hwindow : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) i,
      (hH s hs).eigenvalues i ∈ Icc (a s) (a s + w))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) :
    ∃ δ > 0,
      let K := Icc (max 0 (s₀ - δ)) (min 1 (s₀ + δ))
      let μ := a s₀ + w / 2
      let V := fun s ↦ Complex.exp (I * (μ : ℂ)) • W s
      let D := derivWithin V K
      let E := derivWithin D K
      let F := fun s ↦ (μ : ℂ) • (1 : 𝕄) + I • walkLogIntegral (V s)
      K ∈ 𝓝[Icc (0 : ℝ) 1] s₀ ∧ s₀ ∈ K ∧
      ContDiffOn ℝ 2 F K ∧ EqOn H F K ∧
      ContinuousOn (fun s ↦ I • walkLogSecondIntegral (V s) (D s) (E s)) K ∧
      (∀ s ∈ K, HasDerivWithinAt F (I • walkLogFirstIntegral (V s) (D s)) K s) ∧
      (∀ s ∈ K, HasDerivWithinAt (fun t ↦ I • walkLogFirstIntegral (V t) (D t))
        (I • walkLogSecondIntegral (V s) (D s) (E s)) K s) := by
  have hev := eventually_window_in_principal_turn (ha s₀ hs₀)
    (show 0 < 2 * π - w by linarith)
  simp only [sub_sub_cancel] at hev
  obtain ⟨ρ, hρ, heρ⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let δ := ρ / 2
  have hδ : 0 < δ := half_pos hρ
  let l := max 0 (s₀ - δ)
  let r := min 1 (s₀ + δ)
  let K := Icc l r
  let μ := a s₀ + w / 2
  let V := fun s ↦ Complex.exp (I * (μ : ℂ)) • W s
  have hlr : l < r := by
    dsimp [l, r]
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    constructor <;> constructor <;> linarith [hs₀.1, hs₀.2]
  have hsub : K ⊆ Icc (0 : ℝ) 1 := fun s hs ↦
    ⟨(le_max_left _ _).trans hs.1, hs.2.trans (min_le_left _ _)⟩
  have hdist (s : ℝ) (hs : s ∈ K) : dist s s₀ < ρ := by
    rw [Real.dist_eq, abs_lt]
    have hl := (le_max_right _ _).trans hs.1
    have hr := hs.2.trans (min_le_right _ _)
    dsimp [δ] at hl hr
    constructor <;> linarith
  have hnorm (s : ℝ) (hs : s ∈ K) : ‖H s - (μ : ℂ) • 1‖ < π := by
    have ht := (heρ ⟨hdist s hs, hsub hs⟩).2
    have hn := norm_center_lt_pi_of_open_turn (hH s (hsub hs)) (α := μ - π) (by
      intro i
      have hh := ht _ (hwindow s (hsub hs) i)
      dsimp [μ]
      constructor <;> linarith [hh.1, hh.2])
    simpa only [sub_add_cancel] using hn
  have hherm (s : ℝ) (hs : s ∈ K) : (H s - (μ : ℂ) • 1).IsHermitian := by
    apply (hH s (hsub hs)).sub
    change star ((μ : ℂ) • (1 : 𝕄)) = (μ : ℂ) • 1
    simp only [star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
  have hevol (s : ℝ) (hs : s ∈ K) : evol (H s - (μ : ℂ) • 1) 1 = V s := by
    rw [evol_sub_scalar_one, he s (hsub hs)]
  have hu : ∀ s ∈ K, ∀ u ∈ Icc (0 : ℝ) 1, IsUnit (1 + u • (V s - 1)) := by
    intro s hs u hu
    rw [← hevol s hs]
    exact isUnit_walkLogChord_of_centered (hherm s hs) (hnorm s hs) hu
  have hcV : ContDiffOn ℝ 2 V K := (hc.mono hsub).const_smul _
  obtain ⟨hF, hcont, hd, hdd⟩ := walkLogIntegral_contDiffOn_of_contDiffOn hlr hcV hu
  have hmem : K ∈ 𝓝[Icc (0 : ℝ) 1] s₀ := by
    apply mem_of_superset (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith : s₀ - δ < s₀)
        (by linarith : s₀ < s₀ + δ))))
    intro s hs
    exact ⟨max_le hs.1.1 hs.2.1, le_min hs.1.2 hs.2.2⟩
  refine ⟨δ, hδ, hmem, ?_, contDiffOn_const.add (hF.const_smul I), ?_,
    hcont.const_smul I, ?_, ?_⟩
  · exact ⟨max_le hs₀.1 (by linarith), le_min hs₀.2 (by linarith)⟩
  · intro s hs
    have hi := walkLogIntegral_evol (hherm s hs) (hnorm s hs)
    rw [hevol s hs] at hi
    change H s = (μ : ℂ) • 1 + I • walkLogIntegral (V s)
    rw [hi, smul_smul]
    have hI : I * (-I) = (1 : ℂ) := by simp
    rw [hI, one_smul]
    abel
  · intro s hs
    exact ((hd s hs).const_smul I).const_add _
  · intro s hs
    exact (hdd s hs).const_smul I
end UnitaryProducts.Prose
