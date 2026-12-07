-- Prove2me | solution 1 for FiniteEnergyPlane.disk_sobolevNorm_two_le_dbar
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-06T12:01:04.939019+00:00
-- url     : https://prove2.me/submissions/6596d89c-c7ec-4453-9767-284b213bd316

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting
import Mathlib
import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Theorems.hex_27.hex_02.Thm_FiniteEnergyPlane_disk_riemannHilbert_estimate
import Theorems.hex_72.hex_58.Thm_FiniteEnergyPlane_hasLoopWind_mul
import Theorems.hex_cf.hex_4b.Thm_FiniteEnergyPlane_hasLoopWind_ccwLoop_zpow
import Theorems.hex_fe.hex_71.Thm_FiniteEnergyPlane_norm_le_of_symm_of_norm_dbar_le
import Theorems.hex_4f.hex_29.Thm_FiniteEnergyPlane_dbar_fderiv_apply
import Theorems.hex_c5.hex_5f.Thm_FiniteEnergyPlane_fderivWithin_mobius_sub_mem



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem krc_eLpNorm_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (p : ℝ≥0∞) (C : ℝ≥0) (f : ℂ → E) (g : ℂ → F)
    (h : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ C * ‖g z‖) :
    eLpNorm f p (volume.restrict (ball 0 1)) ≤ C * eLpNorm g p (volume.restrict (ball 0 1)) := by
  have h' := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (ae_restrict_of_forall_mem (μ := volume) measurableSet_ball h) p
  simpa using h'

theorem krc_bound {E : Type*} [NormedAddCommGroup E] (T : ℂ → E)
    (hT : ContinuousOn T (closedBall 0 1)) : ∃ C : ℝ≥0, ∀ z ∈ closedBall (0 : ℂ) 1, ‖T z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hT
  exact ⟨C.toNNReal, fun z hz => (hC z hz).trans (Real.le_coe_toNNReal C)⟩

theorem krc_eLpNorm_add_le {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    (p : ℝ≥0∞) (hp : 1 ≤ p) (f₁ f₂ : ℂ → E)
    (h₁ : ContinuousOn f₁ (ball 0 1)) (h₂ : ContinuousOn f₂ (ball 0 1)) :
    eLpNorm (fun z => f₁ z + f₂ z) p (volume.restrict (ball 0 1)) ≤
      eLpNorm f₁ p (volume.restrict (ball 0 1)) + eLpNorm f₂ p (volume.restrict (ball 0 1)) :=
  eLpNorm_add_le (h₁.aestronglyMeasurable measurableSet_ball)
    (h₂.aestronglyMeasurable measurableSet_ball) hp

theorem krc_eLpNorm_congr {E : Type*} [NormedAddCommGroup E] (p : ℝ≥0∞) (f g : ℂ → E)
    (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) :
    eLpNorm f p (volume.restrict (ball 0 1)) = eLpNorm g p (volume.restrict (ball 0 1)) :=
  eLpNorm_congr_ae (ae_restrict_of_forall_mem measurableSet_ball h)


end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem e_cd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {s : Set E} (n : ℕ) (h : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ n f s :=
  h.of_le (by exact_mod_cast le_top)

theorem e_add_le {u v Z : ℝ≥0∞} {c d : ℝ≥0} (hu : u ≤ c * Z) (hv : v ≤ d * Z) :
    u + v ≤ ((c + d : ℝ≥0) : ℝ≥0∞) * Z := by
  rw [ENNReal.coe_add, add_mul]; exact add_le_add hu hv

theorem e_mul_le {u Z : ℝ≥0∞} {c : ℝ≥0} (k : ℝ≥0) (hu : u ≤ c * Z) :
    (k : ℝ≥0∞) * u ≤ ((k * c : ℝ≥0) : ℝ≥0∞) * Z := by
  rw [ENNReal.coe_mul, mul_assoc]; gcongr

theorem e_sobolevNorm_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ≥0∞)
    (U : Set ℂ) (f : ℂ → E) :
    DbarRegularity.sobolevNorm 1 p U f =
      eLpNorm f p (volume.restrict U) + eLpNorm (fun z => fderiv ℝ f z) p (volume.restrict U) := by
  unfold DbarRegularity.sobolevNorm
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  congr 1
  · exact eLpNorm_congr_norm_ae (Eventually.of_forall fun z => norm_iteratedFDeriv_zero)
  · exact eLpNorm_congr_norm_ae (Eventually.of_forall fun z => norm_iteratedFDeriv_one _)

theorem e_eLpNorm_le_sobolevNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    (p : ℝ≥0∞) (U : Set ℂ) (f : ℂ → E) :
    eLpNorm f p (volume.restrict U) ≤ DbarRegularity.sobolevNorm k p U f := by
  unfold DbarRegularity.sobolevNorm
  calc eLpNorm f p (volume.restrict U)
      = eLpNorm (iteratedFDeriv ℝ 0 f) p (volume.restrict U) :=
        (eLpNorm_congr_norm_ae (Eventually.of_forall fun z => norm_iteratedFDeriv_zero)).symm
    _ ≤ _ := Finset.single_le_sum (f := fun j => eLpNorm (iteratedFDeriv ℝ j f) p (volume.restrict U))
        (fun _ _ => zero_le') (Finset.mem_range.2 (Nat.succ_pos k))

theorem e_sobolevNorm_one_le_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ≥0∞) (U : Set ℂ) (f : ℂ → E) :
    DbarRegularity.sobolevNorm 1 p U f ≤ DbarRegularity.sobolevNorm 2 p U f := by
  unfold DbarRegularity.sobolevNorm
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by norm_num))

theorem e_dbar_contDiffOn (w : ℂ → ℂ) (hw : ContDiffOn ℝ ∞ w (closedBall 0 1)) :
    ContDiffOn ℝ ∞ (fun z => ds w z + Complex.I * dt w z) (ball 0 1) := by
  have hf : ContDiffOn ℝ ∞ (fderiv ℝ w) (ball 0 1) :=
    (hw.mono ball_subset_closedBall).fderiv_of_isOpen isOpen_ball (by simp)
  exact (hf.clm_apply contDiffOn_const).add (contDiffOn_const.mul (hf.clm_apply contDiffOn_const))

theorem e_hasLoopWind_const (c : ℂ) (hc : c ≠ 0) : HasLoopWind (fun _ => c) ((0 : ℕ) : ℤ) := by
  refine ⟨continuous_const, fun _ => rfl, fun _ => hc, fun _ => Complex.arg c, continuous_const,
    fun _ => ?_, by simp⟩
  exact (Complex.norm_mul_exp_arg_mul_I c).symm

theorem e_uniqueDiffOn : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
  uniqueDiffOn_convex (convex_closedBall 0 1) (by
    rw [interior_closedBall (0 : ℂ) one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)

theorem e_norm_ccwLoop (t : ℝ) : ‖ccwLoop 1 t‖ = 1 := by
  unfold ccwLoop
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I]; simp

theorem e_ccwLoop_mem (t : ℝ) : ccwLoop 1 t ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall, dist_zero_right, e_norm_ccwLoop]

theorem e_ccwLoop_ne (t : ℝ) : ccwLoop 1 t ≠ 0 := by
  intro h; have := e_norm_ccwLoop t; rw [h, norm_zero] at this; exact zero_ne_one this

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- `L^p` bookkeeping: a pointwise bound by three weighted norms gives the same bound for the
`L^p(ball 0 1)` norms (`1 ≤ p`). -/
theorem es_lp3 {E E₁ E₂ E₃ : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] [NormedAddCommGroup E₃] (p : ℝ≥0∞) (hp : 1 ≤ p) (a b c : ℝ≥0)
    (f : ℂ → E) (g₁ : ℂ → E₁) (g₂ : ℂ → E₂) (g₃ : ℂ → E₃)
    (h₁ : AEStronglyMeasurable g₁ (volume.restrict (ball (0 : ℂ) 1)))
    (h₂ : AEStronglyMeasurable g₂ (volume.restrict (ball (0 : ℂ) 1)))
    (h₃ : AEStronglyMeasurable g₃ (volume.restrict (ball (0 : ℂ) 1)))
    (h : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ a * ‖g₁ z‖ + b * ‖g₂ z‖ + c * ‖g₃ z‖) :
    eLpNorm f p (volume.restrict (ball 0 1)) ≤
      a * eLpNorm g₁ p (volume.restrict (ball 0 1)) + b * eLpNorm g₂ p (volume.restrict (ball 0 1)) +
        c * eLpNorm g₃ p (volume.restrict (ball 0 1)) := by
  set μ := volume.restrict (ball (0 : ℂ) 1)
  have m₁ : AEStronglyMeasurable (fun z => (a : ℝ) * ‖g₁ z‖) μ := h₁.norm.const_mul _
  have m₂ : AEStronglyMeasurable (fun z => (b : ℝ) * ‖g₂ z‖) μ := h₂.norm.const_mul _
  have m₃ : AEStronglyMeasurable (fun z => (c : ℝ) * ‖g₃ z‖) μ := h₃.norm.const_mul _
  have hle : eLpNorm f p μ ≤
      eLpNorm (fun z => (a : ℝ) * ‖g₁ z‖ + (b : ℝ) * ‖g₂ z‖ + (c : ℝ) * ‖g₃ z‖) p μ := by
    refine eLpNorm_mono_ae ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall
      fun z hz => ?_))
    refine (h z hz).trans (le_of_eq ?_)
    rw [Real.norm_of_nonneg (by positivity)]
  have e₁ : eLpNorm (fun z => (a : ℝ) * ‖g₁ z‖) p μ = a * eLpNorm g₁ p μ := by
    rw [show (fun z => (a : ℝ) * ‖g₁ z‖) = (a : ℝ) • (fun z => ‖g₁ z‖) from rfl,
      eLpNorm_const_smul, eLpNorm_norm]; simp
  have e₂ : eLpNorm (fun z => (b : ℝ) * ‖g₂ z‖) p μ = b * eLpNorm g₂ p μ := by
    rw [show (fun z => (b : ℝ) * ‖g₂ z‖) = (b : ℝ) • (fun z => ‖g₂ z‖) from rfl,
      eLpNorm_const_smul, eLpNorm_norm]; simp
  have e₃ : eLpNorm (fun z => (c : ℝ) * ‖g₃ z‖) p μ = c * eLpNorm g₃ p μ := by
    rw [show (fun z => (c : ℝ) * ‖g₃ z‖) = (c : ℝ) • (fun z => ‖g₃ z‖) from rfl,
      eLpNorm_const_smul, eLpNorm_norm]; simp
  refine hle.trans ?_
  refine (eLpNorm_add_le (m₁.add m₂) m₃ hp).trans ?_
  rw [← e₁, ← e₂, ← e₃]
  gcongr
  exact eLpNorm_add_le m₁ m₂ hp

/-- Bookkeeping: combining three bounds `A ≤ α X`, `B ≤ β X`, `C ≤ γ X`. -/
theorem es_comb3 {A B C X : ℝ≥0∞} {α β γ : ℝ≥0} (a b c : ℝ≥0) (hA : A ≤ α * X) (hB : B ≤ β * X)
    (hC : C ≤ γ * X) :
    (a : ℝ≥0∞) * A + b * B + c * C ≤ ((a * α + b * β + c * γ : ℝ≥0) : ℝ≥0∞) * X := by
  calc (a : ℝ≥0∞) * A + b * B + c * C ≤ a * (α * X) + b * (β * X) + c * (γ * X) := by gcongr
    _ = _ := by push_cast; ring

theorem es_contDiff_zpow (k : ℤ) : ContDiff ℝ ∞ (fun t => ccwLoop 1 t ^ k) := by
  have hc : ContDiff ℝ ∞ (ccwLoop 1) := by
    unfold ccwLoop
    have h1 : ContDiff ℝ ∞ (fun t : ℝ => ((2 * π * t : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
    exact contDiff_const.mul (ContDiff.cexp (h1.mul (contDiff_const (c := Complex.I))))
  have hne : ∀ t, ccwLoop 1 t ≠ 0 := fun t => by simp [ccwLoop, Complex.exp_ne_zero]
  rcases k with n | n
  · simpa [zpow_natCast] using hc.pow n
  · simp only [zpow_negSucc]
    exact (hc.pow (n + 1)).inv fun t => pow_ne_zero _ (hne t)

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem es_norm_iteratedFDeriv_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) (z : ℂ) : ‖iteratedFDeriv ℝ 2 f z‖ = ‖fderiv ℝ (fderiv ℝ f) z‖ :=
  (norm_iteratedFDeriv_fderiv (n := 1)).symm.trans (norm_iteratedFDeriv_one _)

theorem es_eLpNorm_congr_norm {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : ℂ → E) (g : ℂ → F) (h : ∀ z, ‖f z‖ = ‖g z‖) (p : ℝ≥0∞) (μ : Measure ℂ) :
    eLpNorm f p μ = eLpNorm g p μ := by
  rw [← eLpNorm_norm f, ← eLpNorm_norm g]
  congr 1
  funext z
  exact h z

/-- `sobolevNorm 2` as the sum of the `L^p` norms of `f`, `Df` and `D²f`. -/
theorem es_sobolevNorm_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ≥0∞)
    (U : Set ℂ) (f : ℂ → E) :
    DbarRegularity.sobolevNorm 2 p U f =
      eLpNorm f p (volume.restrict U) + eLpNorm (fun z => fderiv ℝ f z) p (volume.restrict U) +
        eLpNorm (fun z => fderiv ℝ (fderiv ℝ f) z) p (volume.restrict U) := by
  unfold DbarRegularity.sobolevNorm
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    es_eLpNorm_congr_norm (iteratedFDeriv ℝ 0 f) f (fun z => norm_iteratedFDeriv_zero),
    es_eLpNorm_congr_norm (iteratedFDeriv ℝ 1 f) (fun z => fderiv ℝ f z)
      (fun z => norm_iteratedFDeriv_one _),
    es_eLpNorm_congr_norm (iteratedFDeriv ℝ 2 f) (fun z => fderiv ℝ (fderiv ℝ f) z)
      (es_norm_iteratedFDeriv_two f)]

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real ComplexConjugate

set_option maxHeartbeats 1000000 in
theorem disk_sobolevNorm_two_le_dbar_aux (c : ℂ) (hc : c ≠ 0) (k : ℤ) (p : ℝ≥0∞) (hp : 1 < p)
    (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ w : ℂ → ℂ, ContDiffOn ℝ ∞ w (closedBall 0 1) →
      (∀ t : ℝ, ∃ s : ℝ, w (ccwLoop 1 t) = s • (c * ccwLoop 1 t ^ k)) →
      DbarRegularity.sobolevNorm 2 p (ball 0 1) w ≤
        C * (DbarRegularity.sobolevNorm 1 p (ball 0 1) (fun z => ds w z + Complex.I * dt w z) +
          eLpNorm w p (volume.restrict (ball 0 1))) := by
  set D : Set ℂ := closedBall 0 1 with hD
  set μ : Measure ℂ := volume.restrict (ball (0 : ℂ) 1) with hμ
  have hp1 : (1 : ℝ≥0∞) ≤ p := hp.le
  have hpeq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp'.ne
  have hpr : (1 : ℝ) < p.toReal := by
    have h := ENNReal.toReal_strict_mono hp'.ne hp
    simpa using h
  have hBD : ball (0 : ℂ) 1 ⊆ D := ball_subset_closedBall
  have hnD : ∀ x ∈ ball (0 : ℂ) 1, D ∈ 𝓝 x := fun x hx =>
    mem_of_superset (isOpen_ball.mem_nhds hx) hBD
  have hmeas : ∀ {E : Type} [NormedAddCommGroup E] [SecondCountableTopology E] (f : ℂ → E),
      ContinuousOn f (ball 0 1) → AEStronglyMeasurable f μ :=
    fun f hf => hf.aestronglyMeasurable measurableSet_ball
  -- the `W^{1,p}` estimate for the loop `c γ^k`
  have hwind : HasLoopWind (fun t => c * ccwLoop 1 t ^ k) k := by
    have := hasLoopWind_mul (e_hasLoopWind_const c hc) (hasLoopWind_ccwLoop_zpow k)
    simpa using this
  obtain ⟨C0, hC0⟩ := disk_riemannHilbert_estimate p.toReal hpr (fun t => c * ccwLoop 1 t ^ k)
    (contDiff_const.mul (es_contDiff_zpow k)) k hwind
  rw [hpeq] at hC0
  have hconj : ContDiff ℝ ∞ (fun z : ℂ => conj z) := by
    have h : (fun z : ℂ => conj z) = ⇑Complex.conjCLE := by funext z; simp
    rw [h]; exact Complex.conjCLE.contDiff
  -- the right-hand side
  set X : (ℂ → ℂ) → ℝ≥0∞ := fun w =>
    eLpNorm (fun z => ds w z + Complex.I * dt w z) p μ +
      eLpNorm (fun z => fderiv ℝ (fun x => ds w x + Complex.I * dt w x) z) p μ + eLpNorm w p μ
    with hXdef
  -- common facts about a smooth `w`
  have hreg : ∀ w : ℂ → ℂ, ContDiffOn ℝ ∞ w D →
      ContDiffOn ℝ ∞ w (ball 0 1) ∧ ContDiffOn ℝ ∞ (fderiv ℝ w) (ball 0 1) ∧
        ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ w)) (ball 0 1) ∧
        ContDiffOn ℝ ∞ (fun x => ds w x + Complex.I * dt w x) (ball 0 1) ∧
        ContDiffOn ℝ ∞ (fderiv ℝ (fun x => ds w x + Complex.I * dt w x)) (ball 0 1) := by
    intro w hw
    have h0 : ContDiffOn ℝ ∞ w (ball 0 1) := hw.mono hBD
    have h1 : ContDiffOn ℝ ∞ (fderiv ℝ w) (ball 0 1) := h0.fderiv_of_isOpen isOpen_ball (by simp)
    have h2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ w)) (ball 0 1) :=
      h1.fderiv_of_isOpen isOpen_ball (by simp)
    have h3 := e_dbar_contDiffOn w hw
    exact ⟨h0, h1, h2, h3, h3.fderiv_of_isOpen isOpen_ball (by simp)⟩
  have hW1 : ∀ w : ℂ → ℂ, ContDiffOn ℝ ∞ w D →
      (∀ t : ℝ, ∃ s : ℝ, w (ccwLoop 1 t) = s • (c * ccwLoop 1 t ^ k)) →
      eLpNorm (fun z => fderiv ℝ w z) p μ ≤ C0 * X w := by
    intro w hw hbc
    refine (hC0 w (e_cd 1 hw) hbc).trans ?_
    gcongr
    simp only [hXdef]
    calc _ ≤ eLpNorm (fun z => ds w z + Complex.I * dt w z) p μ +
          eLpNorm (fun z => fderiv ℝ (fun x => ds w x + Complex.I * dt w x) z) p μ +
          eLpNorm w p μ := by gcongr; exact le_add_right le_rfl
      _ = _ := rfl
  have hXg : ∀ w : ℂ → ℂ, eLpNorm (fun z => ds w z + Complex.I * dt w z) p μ ≤ (1 : ℝ≥0) * X w := by
    intro w; rw [ENNReal.coe_one, one_mul, hXdef]; exact le_add_right (le_add_right le_rfl)
  have hXd : ∀ w : ℂ → ℂ, eLpNorm (fun z => fderiv ℝ (fun x => ds w x + Complex.I * dt w x) z) p μ
      ≤ (1 : ℝ≥0) * X w := by
    intro w; rw [ENNReal.coe_one, one_mul, hXdef]; exact le_add_right (le_add_left le_rfl)
  have hXw : ∀ w : ℂ → ℂ, eLpNorm w p μ ≤ (1 : ℝ≥0) * X w := by
    intro w; rw [ENNReal.coe_one, one_mul, hXdef]; exact le_add_left le_rfl
  -- the second derivative along `a - ā z²`
  have perA : ∀ a : ℂ, ∃ Ka : ℝ≥0, ∀ w : ℂ → ℂ, ContDiffOn ℝ ∞ w D →
      (∀ t : ℝ, ∃ s : ℝ, w (ccwLoop 1 t) = s • (c * ccwLoop 1 t ^ k)) →
      eLpNorm (fun z => fderiv ℝ (fderiv ℝ w) z (a - conj a * z ^ 2)) p μ ≤ Ka * X w := by
    intro a
    set V : ℂ → ℂ := fun z => a - conj a * z ^ 2 with hVdef
    set q : ℂ → ℂ := fun z => (k : ℂ) * (a * conj z - conj a * z) with hqdef
    have hVs : ContDiff ℝ ∞ V := contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))
    have hqs : ContDiff ℝ ∞ q :=
      contDiff_const.mul ((contDiff_const.mul hconj).sub (contDiff_const.mul contDiff_id))
    obtain ⟨K1, hK1⟩ := krc_bound V hVs.continuous.continuousOn
    obtain ⟨K2, hK2⟩ := krc_bound (fderiv ℝ V) (hVs.continuous_fderiv (by simp)).continuousOn
    obtain ⟨K3, hK3⟩ := krc_bound q hqs.continuous.continuousOn
    obtain ⟨K4, hK4⟩ := krc_bound (fderiv ℝ q) (hqs.continuous_fderiv (by simp)).continuousOn
    set K : ℝ≥0 := K1 + K2 + K3 + K4 with hKdef
    have hKV : ∀ z ∈ D, ‖V z‖ ≤ K := fun z hz => (hK1 z hz).trans (by
      simp only [hKdef, NNReal.coe_add]; linarith [K2.2, K3.2, K4.2])
    have hKdV : ∀ z ∈ D, ‖fderiv ℝ V z‖ ≤ K := fun z hz => (hK2 z hz).trans (by
      simp only [hKdef, NNReal.coe_add]; linarith [K1.2, K3.2, K4.2])
    have hKq : ∀ z ∈ D, ‖q z‖ ≤ K := fun z hz => (hK3 z hz).trans (by
      simp only [hKdef, NNReal.coe_add]; linarith [K1.2, K2.2, K4.2])
    have hKdq : ∀ z ∈ D, ‖fderiv ℝ q z‖ ≤ K := fun z hz => (hK4 z hz).trans (by
      simp only [hKdef, NNReal.coe_add]; linarith [K1.2, K2.2, K3.2])
    set Ku : ℝ≥0 := K * C0 + K * 1 + 0 * 1 with hKu
    set Kd : ℝ≥0 := K * 1 + (4 * K) * C0 + (2 * K) * 1 with hKd
    refine ⟨1 * (C0 * (Kd + Ku)) + (2 * K) * C0 + K * 1, fun w hw hbc => ?_⟩
    obtain ⟨hw0, hw1, hw2, hwg, hwdg⟩ := hreg w hw
    set u : ℂ → ℂ := fun z => fderivWithin ℝ w D z (V z) - q z * w z with hudef
    set u' : ℂ → ℂ := fun z => fderiv ℝ w z (V z) - q z * w z with hu'def
    have hu'c : ContDiffOn ℝ ∞ u' (ball 0 1) :=
      (hw1.clm_apply hVs.contDiffOn).sub (hqs.contDiffOn.mul hw0)
    have hDu'c : ContDiffOn ℝ ∞ (fderiv ℝ u') (ball 0 1) :=
      hu'c.fderiv_of_isOpen isOpen_ball (by simp)
    have hueq : ∀ z ∈ ball (0 : ℂ) 1, u =ᶠ[𝓝 z] u' := by
      intro z hz
      filter_upwards [isOpen_ball.mem_nhds hz] with x hx
      simp only [hudef, hu'def, fderivWithin_of_mem_nhds (hnD x hx)]
    -- pointwise calculus at `z ∈ D`
    have hpt : ∀ z ∈ ball (0 : ℂ) 1,
        ‖u' z‖ ≤ (K : ℝ) * ‖fderiv ℝ w z‖ + (K : ℝ) * ‖w z‖ +
          ((0 : ℝ≥0) : ℝ) * ‖ds w z + Complex.I * dt w z‖ ∧
        ‖ds u' z + Complex.I * dt u' z‖ ≤
          (K : ℝ) * ‖fderiv ℝ (fun x => ds w x + Complex.I * dt w x) z‖ +
            ((4 * K : ℝ≥0) : ℝ) * ‖fderiv ℝ w z‖ + ((2 * K : ℝ≥0) : ℝ) * ‖w z‖ ∧
        ‖fderiv ℝ (fderiv ℝ w) z (V z)‖ ≤
          ((1 : ℝ≥0) : ℝ) * ‖fderiv ℝ u' z‖ + ((2 * K : ℝ≥0) : ℝ) * ‖fderiv ℝ w z‖ +
            (K : ℝ) * ‖w z‖ := by
      intro z hz
      have hzD : z ∈ D := hBD hz
      have hwz : ContDiffAt ℝ ∞ w z := hw0.contDiffAt (isOpen_ball.mem_nhds hz)
      have hw2z : ContDiffAt ℝ 2 w z := hwz.of_le (by norm_cast)
      have hdf : DifferentiableAt ℝ (fderiv ℝ w) z :=
        (hw2z.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hsym : IsSymmSndFDerivAt ℝ w z := hw2z.isSymmSndFDerivAt (by simp [minSmoothness])
      have hVd : DifferentiableAt ℝ V z := hVs.differentiable (by simp) z
      have hqd : DifferentiableAt ℝ q z := hqs.differentiable (by simp) z
      have hwd : DifferentiableAt ℝ w z := hwz.differentiableAt (by simp)
      set B := fderiv ℝ (fderiv ℝ w) z with hBdef
      have hA : HasFDerivAt (fun x => fderiv ℝ w x (V x))
          ((fderiv ℝ w z).comp (fderiv ℝ V z) + B.flip (V z)) z :=
        hdf.hasFDerivAt.clm_apply hVd.hasFDerivAt
      have hQ : HasFDerivAt (fun x => q x * w x)
          (q z • fderiv ℝ w z + w z • fderiv ℝ q z) z :=
        hqd.hasFDerivAt.mul hwd.hasFDerivAt
      have hU : HasFDerivAt u'
          (((fderiv ℝ w z).comp (fderiv ℝ V z) + B.flip (V z)) -
            (q z • fderiv ℝ w z + w z • fderiv ℝ q z)) z := hA.sub hQ
      have hV' := hKV z hzD
      have hdV' := hKdV z hzD
      have hq' := hKq z hzD
      have hdq' := hKdq z hzD
      have hQn : ‖q z • fderiv ℝ w z + w z • fderiv ℝ q z‖ ≤ K * ‖fderiv ℝ w z‖ + K * ‖w z‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul]
        have := norm_nonneg (fderiv ℝ w z); have := norm_nonneg (w z)
        have := norm_nonneg (fderiv ℝ q z)
        nlinarith
      refine ⟨?_, ?_, ?_⟩
      · -- `u'`
        show ‖fderiv ℝ w z (V z) - q z * w z‖ ≤ _
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul]
        have e1 := (fderiv ℝ w z).le_opNorm (V z)
        have e2 := mul_le_mul_of_nonneg_left hV' (norm_nonneg (fderiv ℝ w z))
        have e3 := mul_le_mul_of_nonneg_right hq' (norm_nonneg (w z))
        push_cast
        linear_combination e1 + e2 + e3
      · -- `∂̄u'`
        have hDB := dbar_fderiv_apply w V z hw2z hVd
        have hds : ds u' z + Complex.I * dt u' z =
            (ds (fun x => fderiv ℝ w x (V x)) z + Complex.I * dt (fun x => fderiv ℝ w x (V x)) z) -
              ((q z • fderiv ℝ w z + w z • fderiv ℝ q z) 1 +
                Complex.I * (q z • fderiv ℝ w z + w z • fderiv ℝ q z) Complex.I) := by
          simp only [ds, dt, hU.fderiv, hA.fderiv, ContinuousLinearMap.sub_apply]
          ring
        rw [hds, hDB]
        set Dg := fderiv ℝ (fun x => ds w x + Complex.I * dt w x) z
        set Q := q z • fderiv ℝ w z + w z • fderiv ℝ q z
        have e1 : ‖Dg (V z)‖ ≤ ‖Dg‖ * K := (Dg.le_opNorm _).trans (by gcongr)
        have e2 : ‖fderiv ℝ w z (fderiv ℝ V z 1)‖ ≤ ‖fderiv ℝ w z‖ * K := by
          refine ((fderiv ℝ w z).le_opNorm _).trans ?_
          gcongr
          exact ((fderiv ℝ V z).le_opNorm 1).trans (by simpa using hdV')
        have e3 : ‖fderiv ℝ w z (fderiv ℝ V z Complex.I)‖ ≤ ‖fderiv ℝ w z‖ * K := by
          refine ((fderiv ℝ w z).le_opNorm _).trans ?_
          gcongr
          exact ((fderiv ℝ V z).le_opNorm _).trans (by simpa using hdV')
        have e4 : ‖Q 1‖ ≤ ‖Q‖ := by simpa using Q.le_opNorm 1
        have e5 : ‖Q Complex.I‖ ≤ ‖Q‖ := by simpa using Q.le_opNorm Complex.I
        have hI : ‖Complex.I‖ = 1 := Complex.norm_I
        calc _ ≤ ‖Dg (V z) + (fderiv ℝ w z (fderiv ℝ V z 1) +
                Complex.I * fderiv ℝ w z (fderiv ℝ V z Complex.I))‖ +
              ‖Q 1 + Complex.I * Q Complex.I‖ := norm_sub_le _ _
          _ ≤ (‖Dg (V z)‖ + (‖fderiv ℝ w z (fderiv ℝ V z 1)‖ +
                ‖fderiv ℝ w z (fderiv ℝ V z Complex.I)‖)) + (‖Q 1‖ + ‖Q Complex.I‖) := by
              gcongr
              · refine (norm_add_le _ _).trans ?_
                gcongr
                refine (norm_add_le _ _).trans ?_
                rw [norm_mul, hI, one_mul]
              · refine (norm_add_le _ _).trans ?_
                rw [norm_mul, hI, one_mul]
          _ ≤ (‖Dg‖ * K + (‖fderiv ℝ w z‖ * K + ‖fderiv ℝ w z‖ * K)) + (‖Q‖ + ‖Q‖) := by
              gcongr
          _ ≤ _ := by
              push_cast
              linear_combination 2 * hQn
      · -- the second derivative along `V`
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        have hv : B (V z) v = fderiv ℝ u' z v - fderiv ℝ w z (fderiv ℝ V z v) +
            (q z • fderiv ℝ w z + w z • fderiv ℝ q z) v := by
          rw [hsym (V z) v, hU.fderiv]
          simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
          ring
        rw [hv]
        have e1 := (fderiv ℝ u' z).le_opNorm v
        have e2 : ‖fderiv ℝ w z (fderiv ℝ V z v)‖ ≤ ‖fderiv ℝ w z‖ * (K * ‖v‖) := by
          refine ((fderiv ℝ w z).le_opNorm _).trans ?_
          gcongr
          exact ((fderiv ℝ V z).le_opNorm v).trans (by gcongr)
        have e3 : ‖(q z • fderiv ℝ w z + w z • fderiv ℝ q z) v‖ ≤
            (K * ‖fderiv ℝ w z‖ + K * ‖w z‖) * ‖v‖ :=
          (ContinuousLinearMap.le_opNorm _ v).trans (by gcongr)
        have := norm_nonneg v; have := norm_nonneg (fderiv ℝ w z)
        calc _ ≤ ‖fderiv ℝ u' z v - fderiv ℝ w z (fderiv ℝ V z v)‖ +
              ‖(q z • fderiv ℝ w z + w z • fderiv ℝ q z) v‖ := norm_add_le _ _
          _ ≤ (‖fderiv ℝ u' z v‖ + ‖fderiv ℝ w z (fderiv ℝ V z v)‖) +
              ‖(q z • fderiv ℝ w z + w z • fderiv ℝ q z) v‖ := by gcongr; exact norm_sub_le _ _
          _ ≤ _ := by push_cast; linear_combination e1 + e2 + e3
    -- `L^p` bounds
    have Wu : eLpNorm u' p μ ≤ ((K * C0 + K * 1 + 0 * 1 : ℝ≥0) : ℝ≥0∞) * X w :=
      (es_lp3 p hp1 K K 0 u' (fderiv ℝ w) w (fun z => ds w z + Complex.I * dt w z)
        (hmeas _ hw1.continuousOn) (hmeas _ hw0.continuousOn) (hmeas _ hwg.continuousOn)
        fun z hz => (hpt z hz).1).trans
        (es_comb3 K K 0 (hW1 w hw hbc) (hXw w) (hXg w))
    have Wd : eLpNorm (fun z => ds u' z + Complex.I * dt u' z) p μ ≤
        ((K * 1 + (4 * K) * C0 + (2 * K) * 1 : ℝ≥0) : ℝ≥0∞) * X w :=
      (es_lp3 p hp1 K (4 * K) (2 * K) _ _ (fderiv ℝ w) w
        (hmeas _ hwdg.continuousOn) (hmeas _ hw1.continuousOn) (hmeas _ hw0.continuousOn)
        fun z hz => (hpt z hz).2.1).trans
        (es_comb3 K (4 * K) (2 * K) (hXd w) (hW1 w hw hbc) (hXw w))
    have hucd : ContDiffOn ℝ 1 u D := by
      have h1 : ContDiffOn ℝ ∞ (fun z => fderivWithin ℝ w D z) D :=
        hw.fderivWithin e_uniqueDiffOn (by simp)
      exact e_cd 1 ((h1.clm_apply hVs.contDiffOn).sub (hqs.contDiffOn.mul hw))
    have hubc := fderivWithin_mobius_sub_mem c hc k a w (e_cd 1 hw) hbc
    have WDu0 := hC0 u hucd hubc
    have c1 : eLpNorm (fun z => fderiv ℝ u z) p μ = eLpNorm (fun z => fderiv ℝ u' z) p μ :=
      krc_eLpNorm_congr p _ _ fun z hz => (hueq z hz).fderiv_eq
    have c2 : eLpNorm (fun z => ds u z + Complex.I * dt u z) p μ =
        eLpNorm (fun z => ds u' z + Complex.I * dt u' z) p μ :=
      krc_eLpNorm_congr p _ _ fun z hz => by simp only [ds, dt, (hueq z hz).fderiv_eq]
    have c3 : eLpNorm u p μ = eLpNorm u' p μ :=
      krc_eLpNorm_congr p _ _ fun z hz => (hueq z hz).eq_of_nhds
    rw [c1, c2, c3] at WDu0
    have WDu : eLpNorm (fun z => fderiv ℝ u' z) p μ ≤ ((C0 * (Kd + Ku) : ℝ≥0) : ℝ≥0∞) * X w :=
      WDu0.trans (e_mul_le C0 (e_add_le Wd Wu))
    exact (es_lp3 p hp1 1 (2 * K) K _ (fderiv ℝ u') (fderiv ℝ w) w
        (hmeas _ hDu'c.continuousOn) (hmeas _ hw1.continuousOn) (hmeas _ hw0.continuousOn)
        fun z hz => (hpt z hz).2.2).trans
      (es_comb3 1 (2 * K) K WDu (hW1 w hw hbc) (hXw w))
  obtain ⟨K1, hK1⟩ := perA 1
  obtain ⟨KI, hKI⟩ := perA Complex.I
  refine ⟨1 * 1 + 1 * C0 + 1 * (2 * K1 + 2 * KI + 2 * 1), fun w hw hbc => ?_⟩
  obtain ⟨hw0, hw1, hw2, hwg, hwdg⟩ := hreg w hw
  -- pointwise: the full second derivative
  have hB : ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ (fderiv ℝ w) z‖ ≤
      ((2 : ℝ≥0) : ℝ) * ‖fderiv ℝ (fderiv ℝ w) z (1 - conj 1 * z ^ 2)‖ +
        ((2 : ℝ≥0) : ℝ) * ‖fderiv ℝ (fderiv ℝ w) z (Complex.I - conj Complex.I * z ^ 2)‖ +
        ((2 : ℝ≥0) : ℝ) * ‖fderiv ℝ (fun x => ds w x + Complex.I * dt w x) z‖ := by
    intro z hz
    have hwz : ContDiffAt ℝ ∞ w z := hw0.contDiffAt (isOpen_ball.mem_nhds hz)
    have hw2z : ContDiffAt ℝ 2 w z := hwz.of_le (by norm_cast)
    have hdf : DifferentiableAt ℝ (fderiv ℝ w) z :=
      (hw2z.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hsym : IsSymmSndFDerivAt ℝ w z := hw2z.isSymmSndFDerivAt (by simp [minSmoothness])
    set B := fderiv ℝ (fderiv ℝ w) z with hBdef
    have h1 : HasFDerivAt (fun x => fderiv ℝ w x 1) (B.flip 1) z := by
      have := hdf.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℂ) z)
      simpa using this
    have hI : HasFDerivAt (fun x => fderiv ℝ w x Complex.I) (B.flip Complex.I) z := by
      have := hdf.hasFDerivAt.clm_apply (hasFDerivAt_const Complex.I z)
      simpa using this
    have hD : HasFDerivAt (fun x => ds w x + Complex.I * dt w x)
        (B.flip 1 + Complex.I • B.flip Complex.I) z :=
      h1.add (hI.const_mul Complex.I)
    set Dg := fderiv ℝ (fun x => ds w x + Complex.I * dt w x) z with hDg
    have hM : ∀ v, ‖B v 1 + Complex.I * B v Complex.I‖ ≤ ‖Dg‖ * ‖v‖ := by
      intro v
      have : Dg v = B v 1 + Complex.I * B v Complex.I := by
        rw [hDg, hD.fderiv]; simp
      rw [← this]; exact Dg.le_opNorm v
    set V1 := (1 : ℂ) - conj 1 * z ^ 2
    set VI := Complex.I - conj Complex.I * z ^ 2
    have hsum : (2 : ℝ) ≤ ‖V1‖ + ‖VI‖ := by
      have h2 : (2 : ℂ) = V1 - Complex.I * VI := by
        simp only [V1, VI, map_one, Complex.conj_I]
        linear_combination (1 + z ^ 2) * Complex.I_sq
      have := norm_sub_le V1 (Complex.I * VI)
      rw [← h2, norm_mul, Complex.norm_I, one_mul] at this
      simpa using this
    have hBsym : ∀ v u, B v u = B u v := fun v u => hsym v u
    have key : ∀ ζ : ℂ, 1 ≤ ‖ζ‖ → ‖B‖ ≤ 2 * ‖B ζ‖ + 2 * ‖Dg‖ := by
      intro ζ hζ
      have hζ0 : ζ ≠ 0 := by intro h; rw [h, norm_zero] at hζ; linarith
      have := norm_le_of_symm_of_norm_dbar_le B hBsym ζ hζ0 ‖Dg‖ hM
      have hd : ‖B ζ‖ / ‖ζ‖ ≤ ‖B ζ‖ := div_le_self (norm_nonneg _) hζ
      linarith
    have n1 := norm_nonneg (B V1); have n2 := norm_nonneg (B VI)
    push_cast
    rcases le_or_gt 1 ‖V1‖ with h | h
    · have := key V1 h; linarith
    · have := key VI (by linarith); linarith
  have hV1c : Continuous (fun z : ℂ => (1 : ℂ) - conj 1 * z ^ 2) :=
    continuous_const.sub (continuous_const.mul (continuous_id.pow 2))
  have hVIc : Continuous (fun z : ℂ => Complex.I - conj Complex.I * z ^ 2) :=
    continuous_const.sub (continuous_const.mul (continuous_id.pow 2))
  have WB : eLpNorm (fun z => fderiv ℝ (fderiv ℝ w) z) p μ ≤
      ((2 * K1 + 2 * KI + 2 * 1 : ℝ≥0) : ℝ≥0∞) * X w :=
    (es_lp3 p hp1 2 2 2 (fun z => fderiv ℝ (fderiv ℝ w) z)
      (fun z => fderiv ℝ (fderiv ℝ w) z (1 - conj 1 * z ^ 2))
      (fun z => fderiv ℝ (fderiv ℝ w) z (Complex.I - conj Complex.I * z ^ 2))
      (fun z => fderiv ℝ (fun x => ds w x + Complex.I * dt w x) z)
      (hmeas _ (hw2.continuousOn.clm_apply hV1c.continuousOn))
      (hmeas _ (hw2.continuousOn.clm_apply hVIc.continuousOn)) (hmeas _ hwdg.continuousOn)
      hB).trans
      (es_comb3 2 2 2 (hK1 w hw hbc) (hKI w hw hbc) (hXd w))
  -- assemble
  have hS2 : DbarRegularity.sobolevNorm 2 p (ball 0 1) w =
      eLpNorm w p μ + eLpNorm (fun z => fderiv ℝ w z) p μ +
        eLpNorm (fun z => fderiv ℝ (fderiv ℝ w) z) p μ :=
    es_sobolevNorm_two p (ball 0 1) w
  have hX : X w = DbarRegularity.sobolevNorm 1 p (ball 0 1) (fun z => ds w z + Complex.I * dt w z) +
      eLpNorm w p μ := by
    rw [e_sobolevNorm_one]
  rw [hS2, ← hX]
  have hfin := es_comb3 1 1 1 (hXw w) (hW1 w hw hbc) WB
  simp only [ENNReal.coe_one, one_mul] at hfin ⊢
  exact hfin

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (c : ℂ) (hc : c ≠ 0) (k : ℤ) (p : ℝ≥0∞) (hp : 1 < p)
    (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ w : ℂ → ℂ, ContDiffOn ℝ ∞ w (closedBall 0 1) →
      (∀ t : ℝ, ∃ s : ℝ, w (ccwLoop 1 t) = s • (c * ccwLoop 1 t ^ k)) →
      DbarRegularity.sobolevNorm 2 p (ball 0 1) w ≤
        C * (DbarRegularity.sobolevNorm 1 p (ball 0 1) (fun z => ds w z + Complex.I * dt w z) +
          eLpNorm w p (volume.restrict (ball 0 1))) :=
  disk_sobolevNorm_two_le_dbar_aux c hc k p hp hp'
