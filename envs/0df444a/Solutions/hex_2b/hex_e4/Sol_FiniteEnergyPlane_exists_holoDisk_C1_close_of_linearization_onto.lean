-- Prove2me | solution 1 for FiniteEnergyPlane.exists_holoDisk_C1_close_of_linearization_onto
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T10:58:15.09974+00:00
-- url     : https://prove2.me/submissions/d2ddc246-3312-40cd-a47c-6a9bb4b6480a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_6c.hex_3c.Thm_FiniteEnergyPlane_exists_boundary_chart_of_isEmbeddedHoloDisk
import Theorems.hex_74.hex_e0.Thm_FiniteEnergyPlane_exists_linearization_rightInverse_sobolevNorm_le
import Theorems.hex_33.hex_ee.Thm_FiniteEnergyPlane_exists_dbarJ_chart_residual_estimates
import Theorems.hex_46.hex_60.Thm_FiniteEnergyPlane_exists_holo_chart_section_of_geometric_residuals
import Theorems.hex_da.hex_f5.Thm_DbarRegularity_sobolevNorm_add_le
import Theorems.hex_67.hex_c8.Thm_DbarRegularity_sobolevNorm_zero



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem holoA_norm_ccwLoop (t : ℝ) : ‖ccwLoop 1 t‖ = 1 := by
  unfold ccwLoop
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I]
  simp

/-- ENNReal bookkeeping of one chord step. -/
theorem holoA_step_bound (KQ CR A εn : ℝ≥0) (n : ℕ) (x y : ℝ≥0∞)
    (hx : x + 2 * CR * A * 2⁻¹ ^ n ≤ 2 * CR * A) (hy : y ≤ CR * A * 2⁻¹ ^ n)
    (hsmall : KQ * (εn + 3 * CR * A) * CR ≤ 2⁻¹) :
    (KQ : ℝ≥0∞) * (εn + x + y) * y ≤ A * 2⁻¹ ^ (n + 1) := by
  have hx' : x ≤ 2 * CR * A := le_trans le_self_add hx
  have hpow : (2⁻¹ : ℝ≥0∞) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hy' : y ≤ CR * A := hy.trans (by
    calc (CR : ℝ≥0∞) * A * 2⁻¹ ^ n ≤ CR * A * 1 := by gcongr
      _ = CR * A := mul_one _)
  have h1 : (KQ : ℝ≥0∞) * (εn + x + y) * y ≤
      (KQ : ℝ≥0∞) * ((εn : ℝ≥0∞) + 2 * CR * A + CR * A) * (CR * A * 2⁻¹ ^ n) := by
    gcongr
  have h2 : ((KQ : ℝ≥0∞) * ((εn : ℝ≥0∞) + 2 * CR * A + CR * A) * CR) ≤ 2⁻¹ := by
    have : ((KQ * (εn + 3 * CR * A) * CR : ℝ≥0) : ℝ≥0∞) ≤ ((2⁻¹ : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.coe_le_coe.2 hsmall
    convert this using 1
    · push_cast; ring
    · simp
  calc (KQ : ℝ≥0∞) * (εn + x + y) * y
      ≤ (KQ : ℝ≥0∞) * ((εn : ℝ≥0∞) + 2 * CR * A + CR * A) * (CR * A * 2⁻¹ ^ n) := h1
    _ = ((KQ : ℝ≥0∞) * ((εn : ℝ≥0∞) + 2 * CR * A + CR * A) * CR) * (A * 2⁻¹ ^ n) := by ring
    _ ≤ 2⁻¹ * (A * 2⁻¹ ^ n) := by gcongr
    _ = A * 2⁻¹ ^ (n + 1) := by ring

theorem holoA_sum_bound (CR A : ℝ≥0) (n : ℕ) (x y : ℝ≥0∞)
    (hx : x + 2 * CR * A * 2⁻¹ ^ n ≤ 2 * CR * A) (hy : y ≤ CR * A * 2⁻¹ ^ n) :
    x + y + 2 * CR * A * 2⁻¹ ^ (n + 1) ≤ 2 * CR * A := by
  calc x + y + 2 * CR * A * 2⁻¹ ^ (n + 1)
      ≤ x + CR * A * 2⁻¹ ^ n + 2 * CR * A * 2⁻¹ ^ (n + 1) := by gcongr
    _ = x + 2 * CR * A * 2⁻¹ ^ n := by
        rw [pow_succ]
        have : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
        calc x + CR * A * 2⁻¹ ^ n + 2 * CR * A * (2⁻¹ ^ n * 2⁻¹)
            = x + CR * A * 2⁻¹ ^ n + (2 * 2⁻¹) * (CR * A * 2⁻¹ ^ n) := by ring
          _ = x + 2 * CR * A * 2⁻¹ ^ n := by rw [this, one_mul]; ring
    _ ≤ 2 * CR * A := hx

theorem holoA_bound (KS X δ y : ℝ) (hKS : 0 ≤ KS) (hX : 0 ≤ X) (h : (2 * KS + 2) * X ≤ δ)
    (hy : y ≤ X) : KS * y ≤ δ := by
  nlinarith [mul_le_mul_of_nonneg_left hy hKS]

theorem holoA_bound2 (KS X δ y w : ℝ) (hKS : 0 ≤ KS) (hX : 0 ≤ X) (h : (2 * KS + 2) * X ≤ δ)
    (hy : y ≤ X) (hw : w ≤ X) : KS * (y + w) ≤ δ := by
  have : y + w ≤ 2 * X := by linarith
  nlinarith [mul_le_mul_of_nonneg_left this hKS]

theorem holoA_continuous_ccwLoop : Continuous (ccwLoop 1) := by
  unfold ccwLoop; fun_prop

theorem exists_holoDisk_C1_close_of_linearization_onto_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀)
    (honto : ∀ f : ℂ → V 1, ContDiffOn ℝ ∞ f (closedBall 0 1) →
      ∃ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) ∧
        (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0 = f z)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J → IsXiClose H k ε J J₀ →
        ∃ (u : ℂ → V 1) (c : ℝ → ℂ), ContDiffOn ℝ ∞ u (closedBall 0 1) ∧
          JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u ∧ Continuous c ∧
          (∀ t, c t ∈ ball (0 : ℂ) 1 ∧ u (ccwLoop 1 t) = e (c t) ∧ ‖c t - c₀ t‖ ≤ δ) ∧
          ∀ z ∈ closedBall (0 : ℂ) 1, ‖u z - u₀ z‖ ≤ δ ∧
            ‖fderivWithin ℝ u (closedBall 0 1) z - fderivWithin ℝ u₀ (closedBall 0 1) z‖ ≤ δ := by
  obtain ⟨r, KS, Φ, γ, hr, hKS, hΦ, hΦ0, hγc, hγK, hΦbd, hcomp⟩ :=
    exists_boundary_chart_of_isEmbeddedHoloDisk H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) < ⊤ := by norm_num
  obtain ⟨CR, hR⟩ := exists_linearization_rightInverse_sobolevNorm_le H hH e ρ he z₀ hz₀ J₀ hJ₀
    u₀ hu₀ c₀ hc₀ honto 3 hp hp'
  obtain ⟨k, r₁, CQ, KQ, hr₁, hQ⟩ := exists_dbarJ_chart_residual_estimates H hH e ρ he z₀ hz₀ J₀
    hJ₀ u₀ hu₀ c₀ hc₀ r hr Φ hΦ hΦ0 3 hp hp'
  have hΦbd' : ∀ t, ∀ v ∈ Set.range (fderiv ℝ e (c₀ t)), ‖v‖ < r →
      Φ (ccwLoop 1 t, v) ∈ e '' ball 0 1 := by
    intro t v hv hvr
    obtain ⟨h1, h2⟩ := hΦbd t v hv hvr
    exact ⟨γ t v, h1, h2.symm⟩
  obtain ⟨M, a₀, ha₀, hC⟩ := exists_holo_chart_section_of_geometric_residuals H hH e ρ he z₀ hz₀
    J₀ hJ₀ u₀ hu₀ c₀ hc₀ r hr Φ hΦ hΦ0 hΦbd' 3 hp hp'
  -- constants
  set m : ℝ := min 1 (min (a₀ : ℝ) (min (δ / (2 * KS + 2)) (min (r / 2) (min (1 / 2) (r₁ : ℝ)))))
    with hm
  have ha₀' : (0 : ℝ) < a₀ := by exact_mod_cast ha₀
  have hr₁' : (0 : ℝ) < r₁ := by exact_mod_cast hr₁
  have hm0 : 0 < m := by
    refine lt_min one_pos (lt_min ha₀' (lt_min (div_pos hδ (by linarith)) (lt_min (by linarith)
      (lt_min (by norm_num) hr₁'))))
  have hm1 : m ≤ 1 := min_le_left _ _
  have hma : m ≤ a₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hmδ : m ≤ δ / (2 * KS + 2) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hmr : m ≤ r / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hmh : m ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hmr₁ : m ≤ r₁ := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  set B : ℝ := ((CR : ℝ) + 1) * CQ with hB
  have hB0 : 0 ≤ B := by positivity
  set S : ℝ := B + B * (|M| + 1) + KQ * CR * (1 + 3 * CR * CQ) + 2 * CR * CQ with hS
  have hS0 : 0 ≤ S := by positivity
  set ε : ℝ := m / (1 + S) with hεdef
  have hε : 0 < ε := div_pos hm0 (by linarith)
  have key : ∀ X : ℝ, 0 ≤ X → X ≤ S → ε * X ≤ m := by
    intro X hX0 hXS
    rw [hεdef, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [hm0.le]
  have hεm : ε ≤ m := div_le_self hm0.le (by linarith)
  have hε1 : ε ≤ 1 := hεm.trans hm1
  have t1 : 0 ≤ B * (|M| + 1) := by positivity
  have t2 : 0 ≤ (KQ : ℝ) * CR * (1 + 3 * CR * CQ) := by positivity
  have t3 : 0 ≤ (2 : ℝ) * CR * CQ := by positivity
  have kB : ε * B ≤ m := key B hB0 (by linarith)
  have kBM : ε * (B * (|M| + 1)) ≤ m := key _ t1 (by linarith)
  have kQ : ε * (KQ * CR * (1 + 3 * CR * CQ)) ≤ m := key _ t2 (by linarith)
  have kR : ε * (2 * CR * CQ) ≤ m := key _ t3 (by linarith)
  refine ⟨k, ε, hε, fun J hJ hclose => ?_⟩
  obtain ⟨⟨g₀, hg₀s, hg₀eq, hg₀n⟩, hQ2⟩ := hQ ε hε hε1 J hJ hclose
  set εn : ℝ≥0 := ε.toNNReal with hεn
  have hεn' : (εn : ℝ) = ε := Real.coe_toNNReal _ hε.le
  set A : ℝ≥0 := CQ * εn with hA
  have hA' : (A : ℝ) = CQ * ε := by rw [hA, NNReal.coe_mul, hεn']
  have hsmall : KQ * (εn + 3 * CR * A) * CR ≤ 2⁻¹ := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [hεn', hA']
    have : (KQ : ℝ) * (ε + 3 * CR * (CQ * ε)) * CR = ε * (KQ * CR * (1 + 3 * CR * CQ)) := by ring
    rw [this]; linarith
  have h2CRA : (2 * CR * A : ℝ≥0∞) ≤ r₁ := by
    have : (2 * CR * A : ℝ≥0) ≤ r₁ := by
      rw [← NNReal.coe_le_coe]; push_cast; rw [hA']
      have : (2 : ℝ) * CR * (CQ * ε) = ε * (2 * CR * CQ) := by ring
      rw [this]; linarith
    exact_mod_cast this
  -- choice functions
  have hR' : ∀ g : ℂ → V 1, ∃ η : ℂ → V 1, ContDiffOn ℝ ∞ g (closedBall 0 1) →
      (ContDiffOn ℝ ∞ η (closedBall 0 1) ∧
        (∀ t, η (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
        (∀ z ∈ ball (0 : ℂ) 1,
          deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • η) z) 0 = g z) ∧
        DbarRegularity.sobolevNorm 2 3 (ball 0 1) η ≤
          CR * DbarRegularity.sobolevNorm 1 3 (ball 0 1) g) := by
    intro g
    by_cases hg : ContDiffOn ℝ ∞ g (closedBall 0 1)
    · obtain ⟨η, h⟩ := hR g hg
      exact ⟨η, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hg⟩
  choose ηOf hηOf using hR'
  have hQ' : ∀ ξ η : ℂ → V 1, ∃ g' : ℂ → V 1,
      (ContDiffOn ℝ ∞ ξ (closedBall 0 1) ∧ ContDiffOn ℝ ∞ η (closedBall 0 1) ∧
        DbarRegularity.sobolevNorm 2 3 (ball 0 1) ξ ≤ r₁ ∧
        DbarRegularity.sobolevNorm 2 3 (ball 0 1) η ≤ r₁ ∧
        (∀ z ∈ ball (0 : ℂ) 1,
          deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • η) z) 0 +
            JHolomorphic.dbarJ (Jtilde H J) (fun w => Φ (w, ξ w)) z = 0)) →
      (ContDiffOn ℝ ∞ g' (closedBall 0 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1,
          g' z + JHolomorphic.dbarJ (Jtilde H J) (fun w => Φ (w, ξ w + η w)) z = 0) ∧
        DbarRegularity.sobolevNorm 1 3 (ball 0 1) g' ≤
          KQ * (ENNReal.ofReal ε + DbarRegularity.sobolevNorm 2 3 (ball 0 1) ξ +
            DbarRegularity.sobolevNorm 2 3 (ball 0 1) η) *
            DbarRegularity.sobolevNorm 2 3 (ball 0 1) η) := by
    intro ξ η
    by_cases h : ContDiffOn ℝ ∞ ξ (closedBall 0 1) ∧ ContDiffOn ℝ ∞ η (closedBall 0 1) ∧
        DbarRegularity.sobolevNorm 2 3 (ball 0 1) ξ ≤ r₁ ∧
        DbarRegularity.sobolevNorm 2 3 (ball 0 1) η ≤ r₁ ∧
        (∀ z ∈ ball (0 : ℂ) 1,
          deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • η) z) 0 +
            JHolomorphic.dbarJ (Jtilde H J) (fun w => Φ (w, ξ w)) z = 0)
    · obtain ⟨g', hg'⟩ := hQ2 ξ η h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
      exact ⟨g', fun _ => hg'⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose gNext hgNext using hQ'
  let seq : ℕ → (ℂ → V 1) × (ℂ → V 1) := fun n =>
    Nat.rec (motive := fun _ => (ℂ → V 1) × (ℂ → V 1)) ((0 : ℂ → V 1), g₀)
      (fun _ s => (s.1 + ηOf s.2, gNext s.1 (ηOf s.2))) n
  have seq_zero : seq 0 = ((0 : ℂ → V 1), g₀) := rfl
  have seq_succ : ∀ n, seq (n + 1) =
      ((seq n).1 + ηOf (seq n).2, gNext (seq n).1 (ηOf (seq n).2)) := fun n => rfl
  have h2inf : ((2 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    first | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top
  have N2zero : DbarRegularity.sobolevNorm 2 3 (ball 0 1) (0 : ℂ → V 1) = 0 :=
    DbarRegularity.sobolevNorm_zero 2 3 _
  have inv : ∀ n, ContDiffOn ℝ ∞ (seq n).1 (closedBall 0 1) ∧
      ContDiffOn ℝ ∞ (seq n).2 (closedBall 0 1) ∧
      (∀ t, (seq n).1 (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        (seq n).2 z + JHolomorphic.dbarJ (Jtilde H J) (fun w => Φ (w, (seq n).1 w)) z = 0) ∧
      DbarRegularity.sobolevNorm 1 3 (ball 0 1) (seq n).2 ≤ A * 2⁻¹ ^ n ∧
      DbarRegularity.sobolevNorm 2 3 (ball 0 1) (seq n).1 + 2 * CR * A * 2⁻¹ ^ n ≤ 2 * CR * A := by
    intro n
    induction n with
    | zero =>
      rw [seq_zero]
      refine ⟨contDiffOn_const, hg₀s, fun t => ⟨0, by simp⟩, fun z hz => ?_, ?_, ?_⟩
      · simpa only [Pi.zero_apply] using hg₀eq z hz
      · simp only [pow_zero, mul_one]
        refine hg₀n.trans (le_of_eq ?_)
        rw [hA, ENNReal.ofReal, ← hεn]; push_cast; rfl
      · simp [N2zero]
    | succ n ih =>
      obtain ⟨hξs, hgs, hξt, hgeq, hgn, hξn⟩ := ih
      obtain ⟨hηs, hηt, hηL, hηn⟩ := hηOf (seq n).2 hgs
      have hy : DbarRegularity.sobolevNorm 2 3 (ball 0 1) (ηOf (seq n).2) ≤ CR * A * 2⁻¹ ^ n := by
        refine hηn.trans ?_
        rw [mul_assoc]; gcongr
      have hpow : (2⁻¹ : ℝ≥0∞) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hξr : DbarRegularity.sobolevNorm 2 3 (ball 0 1) (seq n).1 ≤ r₁ :=
        (le_self_add.trans hξn).trans h2CRA
      have hηr : DbarRegularity.sobolevNorm 2 3 (ball 0 1) (ηOf (seq n).2) ≤ r₁ := by
        refine (hy.trans ?_).trans h2CRA
        calc (CR : ℝ≥0∞) * A * 2⁻¹ ^ n ≤ CR * A * 1 := by gcongr
          _ = 1 * (CR * A) := by ring
          _ ≤ 2 * (CR * A) := by gcongr; norm_num
          _ = 2 * CR * A := by ring
      obtain ⟨hg's, hg'eq, hg'n⟩ := hgNext (seq n).1 (ηOf (seq n).2)
        ⟨hξs, hηs, hξr, hηr, fun z hz => by rw [hηL z hz]; exact hgeq z hz⟩
      rw [seq_succ]
      refine ⟨hξs.add hηs, hg's, fun t => ?_, fun z hz => hg'eq z hz, ?_, ?_⟩
      · obtain ⟨a, ha⟩ := hξt t
        obtain ⟨b, hb⟩ := hηt t
        exact ⟨a + b, by simp [map_add, ha, hb]⟩
      · refine hg'n.trans ?_
        have := holoA_step_bound KQ CR A εn n _ _ hξn hy hsmall
        simpa [ENNReal.ofReal, hεn] using this
      · have hadd := DbarRegularity.sobolevNorm_add_le 2 3 (by norm_num) (ball 0 1) isOpen_ball
          (seq n).1 (ηOf (seq n).2) ((hξs.mono ball_subset_closedBall).of_le h2inf)
          ((hηs.mono ball_subset_closedBall).of_le h2inf)
        calc DbarRegularity.sobolevNorm 2 3 (ball 0 1) ((seq n).1 + ηOf (seq n).2) +
              2 * CR * A * 2⁻¹ ^ (n + 1)
            ≤ DbarRegularity.sobolevNorm 2 3 (ball 0 1) (seq n).1 +
              DbarRegularity.sobolevNorm 2 3 (ball 0 1) (ηOf (seq n).2) +
              2 * CR * A * 2⁻¹ ^ (n + 1) := by gcongr
          _ ≤ 2 * CR * A := holoA_sum_bound CR A n _ _ hξn hy
  -- apply the closure child
  set a : ℝ≥0 := (CR + 1) * A with ha
  have ha' : (a : ℝ) = ε * B := by rw [ha, NNReal.coe_mul, hA', hB]; push_cast; ring
  have haa₀ : a ≤ a₀ := by
    rw [← NNReal.coe_le_coe, ha']; linarith
  have hAa : (A : ℝ≥0∞) ≤ a := by
    have : A ≤ a := by rw [ha]; exact le_mul_of_one_le_left (by positivity) (by simp)
    exact_mod_cast this
  have hCRAa : ((CR : ℝ≥0∞) * A) ≤ a := by
    have : CR * A ≤ a := by rw [ha]; gcongr; simp
    exact_mod_cast this
  obtain ⟨ξ', hξ's, hξ't, hξ'b, hhol⟩ := hC J hJ (fun n => (seq n).1) a haa₀ rfl
    (fun n => (inv n).1) (fun n => (inv n).2.2.1)
    (fun n => by
      show DbarRegularity.sobolevNorm 2 3 (ball 0 1) ((seq (n + 1)).1 - (seq n).1) ≤ _
      rw [seq_succ]
      simp only [add_sub_cancel_left]
      obtain ⟨_, hηs, _, hηn⟩ := hηOf (seq n).2 (inv n).2.1
      refine hηn.trans ?_
      calc (CR : ℝ≥0∞) * DbarRegularity.sobolevNorm 1 3 (ball 0 1) (seq n).2
          ≤ CR * (A * 2⁻¹ ^ n) := by gcongr; exact (inv n).2.2.2.2.1
        _ = (CR * A) * 2⁻¹ ^ n := by ring
        _ ≤ a * 2⁻¹ ^ n := by gcongr)
    (fun n => ⟨(seq n).2, (inv n).2.1, (inv n).2.2.2.1,
      (inv n).2.2.2.2.1.trans (by gcongr)⟩)
  -- final estimates
  have hX : (|M| + 1) * a ≤ m := by rw [ha']; nlinarith [kBM]
  have hMa : M * a ≤ (|M| + 1) * a := by
    have : (0 : ℝ) ≤ a := a.2
    nlinarith [le_abs_self M]
  have hKSX : (2 * KS + 2) * ((|M| + 1) * a) ≤ δ := by
    have := hX.trans hmδ
    rwa [le_div_iff₀ (by linarith), mul_comm] at this
  have hXnn : (0 : ℝ) ≤ (|M| + 1) * a := by positivity
  have hξ'r : ∀ z ∈ closedBall (0 : ℂ) 1, ‖ξ' z‖ < r := fun z hz => by
    have := (hξ'b z hz).1; linarith
  obtain ⟨hus, hub⟩ := hcomp ξ' hξ's hξ'r
  have hmem : ∀ t, ccwLoop 1 t ∈ closedBall (0 : ℂ) 1 := fun t => by
    rw [mem_closedBall, dist_zero_right, holoA_norm_ccwLoop]
  refine ⟨fun z => Φ (z, ξ' z), fun t => γ t (ξ' (ccwLoop 1 t)), hus, hhol, ?_, fun t => ?_,
    fun z hz => ?_⟩
  · exact hγc.comp (continuous_id.prodMk (hξ's.continuousOn.comp_continuous
      holoA_continuous_ccwLoop hmem))
  · have hv := (hξ'b _ (hmem t)).1
    obtain ⟨h1, h2⟩ := hΦbd t _ (hξ't t) (hξ'r _ (hmem t))
    exact ⟨h1, h2, (hγK t _).trans (holoA_bound KS _ δ _ hKS hXnn hKSX (hv.trans hMa))⟩
  · obtain ⟨hb1, hb2⟩ := hub z hz
    have hv := hξ'b z hz
    exact ⟨hb1.trans (holoA_bound KS _ δ _ hKS hXnn hKSX (hv.1.trans hMa)),
      hb2.trans (holoA_bound2 KS _ δ _ _ hKS hXnn hKSX (hv.1.trans hMa) (hv.2.trans hMa))⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀)
    (honto : ∀ f : ℂ → V 1, ContDiffOn ℝ ∞ f (closedBall 0 1) →
      ∃ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) ∧
        (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0 = f z)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J → IsXiClose H k ε J J₀ →
        ∃ (u : ℂ → V 1) (c : ℝ → ℂ), ContDiffOn ℝ ∞ u (closedBall 0 1) ∧
          JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u ∧ Continuous c ∧
          (∀ t, c t ∈ ball (0 : ℂ) 1 ∧ u (ccwLoop 1 t) = e (c t) ∧ ‖c t - c₀ t‖ ≤ δ) ∧
          ∀ z ∈ closedBall (0 : ℂ) 1, ‖u z - u₀ z‖ ≤ δ ∧
            ‖fderivWithin ℝ u (closedBall 0 1) z - fderivWithin ℝ u₀ (closedBall 0 1) z‖ ≤ δ :=
  exists_holoDisk_C1_close_of_linearization_onto_aux H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀ honto δ hδ
