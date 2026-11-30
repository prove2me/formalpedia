-- Prove2me | Definitions.hex_e3.hex_2c.Def_ImpulseGames_IG_C3
-- name    : ImpulseGames_IG_C3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T07:43:23.078019+00:00
-- url     : https://prove2.me/theorems/e32cfe44-a5cf-50e4-9c1f-fd331b7187b2
-- title:
--   Impulse games: Dynkin formula between stopping times for C² compactly supported functions
-- statement:
--   Dynkin's formula between stopping times for compactly supported $C^2$ functions, in the setting of the verification theorem for nonzero-sum impulse games.
--
--   Let $Y$ solve $dY = b(Y)\,dt + \sigma(Y)\,dW$ (with Lipschitz coefficients) on a stochastic interval, and let $\rho \ge 0$. Let $\alpha \le \beta \le T$ be stopping times, $A \in \mathcal F_\alpha$, and let $u$ be $C^2$ with compact support. Then
--
--   $$
--   \mathbb E\Bigl[1_A\Bigl(e^{-\rho\beta}u(Y_\beta) - e^{-\rho\alpha}u(Y_\alpha) - \int_\alpha^\beta e^{-\rho s}\bigl(\mathcal A u - \rho u\bigr)(Y_s)\,ds\Bigr)\Bigr] = 0,
--   $$
--
--   where $\mathcal A u = b\cdot\nabla u + \tfrac12\operatorname{tr}(\sigma\sigma^\top D^2u)$ is the generator. The proof uses a second-order Taylor expansion along dyadic grids of stopping times, the increment moment identities of Def_ImpulseGames_IG_C2, Riemann-sum convergence, and localization by exit times of balls.
--
--   **Formalization Note** Imports Def_ImpulseGames_IG_C2.
-- source:
--   Aïd, Basei, Callegaro, Campi, Vargiolu, arXiv:1605.00039v4, proof of Theorem 3.3

import Definitions.hex_09.hex_ff.Def_ImpulseGames_IG_C2

section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open ImpulseGames.Verification

set_option linter.unusedSectionVars false

namespace IG.Dynkin

section taylor
variable {d : ℕ}

noncomputable def G (u : State d → ℝ) (p : Fin d) (y : State d) : ℝ :=
  fderiv ℝ u y (EuclideanSpace.single p 1)
noncomputable def H (u : State d → ℝ) (p q : Fin d) (y : State d) : ℝ :=
  fderiv ℝ (fun z => fderiv ℝ u z) y (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)
noncomputable def rem (u : State d → ℝ) (y h : State d) : ℝ :=
  u (y + h) - u y - ∑ p, G u p y * h p - (1 / 2) * ∑ p, ∑ q, H u p q y * h p * h q

lemma clm_expand {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : State d →L[ℝ] F) (h : State d) :
    L h = ∑ p, h p • L (EuclideanSpace.single p 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr h]
  simp [map_sum, map_smul]

lemma fderiv_expand (u : State d → ℝ) (y h : State d) :
    fderiv ℝ u y h = ∑ p, G u p y * h p := by
  rw [clm_expand]; simp [G, mul_comm]

lemma fderiv2_expand (u : State d → ℝ) (y h : State d) :
    fderiv ℝ (fun z => fderiv ℝ u z) y h h = ∑ p, ∑ q, H u p q y * h p * h q := by
  rw [clm_expand (fderiv ℝ (fun z => fderiv ℝ u z) y) h]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [clm_expand (fderiv ℝ (fun z => fderiv ℝ u z) y (EuclideanSpace.single p 1)) h]
  simp only [smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [H]; ring

lemma rem_le_of (u : State d → ℝ) (hu : ContDiff ℝ 2 u) (y h : State d) (c : ℝ)
    (hc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |fderiv ℝ (fun z => fderiv ℝ u z) (y + t • h) h h -
        fderiv ℝ (fun z => fderiv ℝ u z) y h h| ≤ c) :
    |rem u y h| ≤ c := by
  have hd1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hu1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ u) := hu1.differentiable (by norm_num)
  set D2 := fderiv ℝ (fun z => fderiv ℝ u z) y
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => y + t • h) h t := by
    intro t
    simpa using ((hasDerivAt_id t).smul_const h).const_add y

  have hψ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => fderiv ℝ u (y + t • h) h - fderiv ℝ u y h - t * D2 h h)
      (fderiv ℝ (fun z => fderiv ℝ u z) (y + t • h) h h - D2 h h) t := by
    intro t
    have h1 := (hd2 (y + t • h)).hasFDerivAt.comp_hasDerivAt t (hline t)
    have h1' := h1.clm_apply (hasDerivAt_const t h)
    have h2 := (hasDerivAt_id t).mul_const (D2 h h)
    refine ((h1'.sub_const (fderiv ℝ u y h)).sub h2).congr_deriv ?_
    simp
  have hc0 : 0 ≤ c := le_trans (abs_nonneg _) (hc 0 ⟨le_rfl, zero_le_one⟩)
  have hψb : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (y + t • h) h - fderiv ℝ u y h - t * D2 h h‖ ≤ c * t := by
    intro t ht
    have := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun t : ℝ => fderiv ℝ u (y + t • h) h - fderiv ℝ u y h - t * D2 h h)
      (a := 0) (b := 1) (C := c)
      (fun x _ => (hψ x).hasDerivWithinAt) (fun x hx => by
        rw [Real.norm_eq_abs]; exact hc x ⟨hx.1, hx.2.le⟩) t ht
    simpa using this
  have hφ : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => u (y + t • h) - t * fderiv ℝ u y h - t ^ 2 / 2 * D2 h h)
      (fderiv ℝ u (y + t • h) h - fderiv ℝ u y h - t * D2 h h) t := by
    intro t
    have h1 := (hd1 (y + t • h)).hasFDerivAt.comp_hasDerivAt t (hline t)
    have h2 := (hasDerivAt_id t).mul_const (fderiv ℝ u y h)
    have h3 := ((hasDerivAt_pow 2 t).div_const 2).mul_const (D2 h h)
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    simp
  have := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t : ℝ => u (y + t • h) - t * fderiv ℝ u y h - t ^ 2 / 2 * D2 h h)
    (a := 0) (b := 1) (C := c)
    (fun x _ => (hφ x).hasDerivWithinAt) (fun x hx => by
      calc _ ≤ c * x := hψb x ⟨hx.1, hx.2.le⟩
        _ ≤ c * 1 := by gcongr; exact hx.2.le
        _ = c := by ring) 1 ⟨zero_le_one, le_rfl⟩
  have e : rem u y h = (u (y + (1 : ℝ) • h) - 1 * fderiv ℝ u y h - 1 ^ 2 / 2 * D2 h h) -
      (u (y + (0 : ℝ) • h) - 0 * fderiv ℝ u y h - 0 ^ 2 / 2 * D2 h h) := by
    simp only [rem, one_smul, zero_smul, add_zero, D2, fderiv_expand, fderiv2_expand]; ring
  rw [e, ← Real.norm_eq_abs]; simpa using this

lemma H_cont (u : State d → ℝ) (hu : ContDiff ℝ 2 u) (p q : Fin d) : Continuous (H u p q) := by
  have hD2 : Continuous (fderiv ℝ (fun z => fderiv ℝ u z)) :=
    (hu.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  exact (hD2.clm_apply continuous_const).clm_apply continuous_const

lemma H_supp (u : State d → ℝ) (p q : Fin d) :
    Function.support (H u p q) ⊆ tsupport u := by
  intro z hz
  have hz' : fderiv ℝ (fun z => fderiv ℝ u z) z ≠ 0 := by
    intro h0; apply hz; simp [H, h0]
  have h1 := support_fderiv_subset ℝ (f := fun z => fderiv ℝ u z) hz'
  exact tsupport_fderiv_subset ℝ h1

lemma H_cs (u : State d → ℝ) (hcs : HasCompactSupport u) (p q : Fin d) :
    HasCompactSupport (H u p q) := hcs.mono' (H_supp u p q)

lemma abs_coord_le (h : State d) (p : Fin d) : |h p| ≤ ‖h‖ := by
  have := PiLp.norm_apply_le h p
  simpa [Real.norm_eq_abs] using this

lemma taylor (u : State d → ℝ) (hu : ContDiff ℝ 2 u) (hcs : HasCompactSupport u) :
    (∃ K : ℝ, ∀ y h, |rem u y h| ≤ K * ‖h‖ ^ 2) ∧
    ∀ ε > 0, ∃ δ > 0, ∀ y h, ‖h‖ ≤ δ → |rem u y h| ≤ ε * ‖h‖ ^ 2 := by
  have key : ∀ (y h : State d) (c : ℝ), (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p q,
      |H u p q (y + t • h) - H u p q y| ≤ c) → |rem u y h| ≤ (d : ℝ) ^ 2 * c * ‖h‖ ^ 2 := by
    intro y h c hc
    apply rem_le_of u hu y h
    intro t ht
    rw [fderiv2_expand, fderiv2_expand, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ p, |∑ q, H u p q (y + t • h) * h p * h q - ∑ q, H u p q y * h p * h q| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : Fin d, ∑ q : Fin d, c * ‖h‖ ^ 2 := by
          gcongr with p _
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
          rw [← sub_mul, ← sub_mul, abs_mul, abs_mul]
          have h1 := abs_coord_le h p
          have h2 := abs_coord_le h q
          have h3 := hc t ht p q
          have hc0 : 0 ≤ c := le_trans (abs_nonneg _) h3
          calc _ ≤ c * ‖h‖ * ‖h‖ :=
                mul_le_mul (mul_le_mul h3 h1 (abs_nonneg _) hc0) h2 (abs_nonneg _)
                  (mul_nonneg hc0 (norm_nonneg _))
            _ = c * ‖h‖ ^ 2 := by ring
      _ = (d : ℝ) ^ 2 * c * ‖h‖ ^ 2 := by simp; ring
  have hb : ∀ p q, ∃ C, ∀ z, ‖H u p q z‖ ≤ C := fun p q =>
    (H_cont u hu p q).bounded_above_of_compact_support (H_cs u hcs p q)
  choose C hC using hb
  have hCs : ∃ K₂, ∀ p q z, |H u p q z| ≤ K₂ := by
    refine ⟨∑ p, ∑ q, |C p q|, fun p q z => ?_⟩
    calc |H u p q z| ≤ |C p q| := (by simpa using hC p q z : |H u p q z| ≤ C p q).trans (le_abs_self _)
      _ ≤ ∑ q, |C p q| := Finset.single_le_sum (f := fun q => |C p q|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ q)
      _ ≤ ∑ p, ∑ q, |C p q| := Finset.single_le_sum (f := fun p => ∑ q, |C p q|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p)
  obtain ⟨K₂, hK₂⟩ := hCs
  constructor
  · refine ⟨(d : ℝ) ^ 2 * (2 * K₂), fun y h => key y h _ fun t _ p q => ?_⟩
    calc _ ≤ |H u p q (y + t • h)| + |H u p q y| := abs_sub _ _
      _ ≤ K₂ + K₂ := add_le_add (hK₂ _ _ _) (hK₂ _ _ _)
      _ = 2 * K₂ := by ring
  · intro ε hε
    set Hv : State d → (Fin d → Fin d → ℝ) := fun z p q => H u p q z
    have hHv : Continuous Hv := continuous_pi fun p => continuous_pi fun q => H_cont u hu p q
    have hHvc : HasCompactSupport Hv := by
      apply hcs.mono'
      intro z hz
      have : ∃ p q, H u p q z ≠ 0 := by
        by_contra hcon
        push Not at hcon
        apply hz; funext p q; exact hcon p q
      obtain ⟨p, q, hpq⟩ := this
      exact H_supp u p q hpq
    have huc := hHvc.uniformContinuous_of_continuous hHv
    have hε' : 0 < ε / ((d : ℝ) ^ 2 + 1) := by positivity
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.mp huc _ hε'
    refine ⟨δ / 2, by positivity, fun y h hh => ?_⟩
    have := key y h (ε / ((d : ℝ) ^ 2 + 1)) fun t ht p q => by
      have hd : dist (y + t • h) y < δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        calc t * ‖h‖ ≤ 1 * ‖h‖ := by gcongr; exact ht.2
          _ < δ := by linarith
      have h1 := hδ' hd
      have h2 := (dist_le_pi_dist (Hv (y + t • h)) (Hv y) p).trans_lt h1
      have h3 := (dist_le_pi_dist (Hv (y + t • h) p) (Hv y p) q).trans_lt h2
      rw [Real.dist_eq] at h3; exact h3.le
    refine this.trans ?_
    have : (d : ℝ) ^ 2 * (ε / ((d : ℝ) ^ 2 + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    calc (d : ℝ) ^ 2 * (ε / ((d : ℝ) ^ 2 + 1)) * ‖h‖ ^ 2 ≤ ε * ‖h‖ ^ 2 := by gcongr

end taylor

section riemann

lemma riemann (F : ℝ → ℝ → ℝ → ℝ) (hF : Continuous (fun x : ℝ × ℝ × ℝ => F x.1 x.2.1 x.2.2))
    (a b : ℝ) (η : ℝ) (hη : 0 < η) :
    ∃ δ > 0, ∀ (n : ℕ) (s : ℕ → ℝ), s 0 = a → s n = b → (∀ j < n, s j ≤ s (j + 1)) →
      (∀ j ≤ n, a ≤ s j ∧ s j ≤ b) → (∀ j < n, s (j + 1) - s j ≤ δ) →
      |(∑ j ∈ Finset.range n, ∫ x in s j..s (j + 1), F (s j) (s (j + 1)) x) -
        ∫ x in a..b, F x x x| ≤ η * (b - a) := by
  set K : Set (ℝ × ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc a b ×ˢ Set.Icc a b
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have huc := hK.uniformContinuousOn_of_continuous hF.continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  refine ⟨δ / 2, by positivity, fun n s h0 hn hmono hab hstep => ?_⟩
  have hcF : ∀ y z : ℝ, Continuous (fun x => F y z x) := fun y z =>
    hF.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hcD : Continuous (fun x => F x x x) :=
    hF.comp (continuous_id.prodMk (continuous_id.prodMk continuous_id))
  have hsplit : ∫ x in a..b, F x x x = ∑ j ∈ Finset.range n, ∫ x in s j..s (j + 1), F x x x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun j _ => hcD.intervalIntegrable _ _),
      h0, hn]
  rw [hsplit, ← Finset.sum_sub_distrib]
  have hb : ∀ j ∈ Finset.range n, |(∫ x in s j..s (j + 1), F (s j) (s (j + 1)) x) -
      ∫ x in s j..s (j + 1), F x x x| ≤ η * (s (j + 1) - s j) := by
    intro j hj
    have hj := Finset.mem_range.mp hj
    rw [← intervalIntegral.integral_sub ((hcF _ _).intervalIntegrable _ _)
      (hcD.intervalIntegrable _ _)]
    have hle := hmono j hj
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s j) (b := s (j + 1))
      (C := η) (f := fun x => F (s j) (s (j + 1)) x - F x x x) (fun x hx => by
        rw [Set.uIoc_of_le hle] at hx
        have h1 := hab j hj.le
        have h2 := hab (j + 1) hj
        have hxK : (x, x, x) ∈ K := by
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only <;> linarith [hx.1, hx.2]
        have hsK : (s j, s (j + 1), x) ∈ K := by
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only <;> linarith [hx.1, hx.2]
        have hst := hstep j hj
        have hd : dist (s j, s (j + 1), x) (x, x, x) < δ := by
          rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
          simp only [sub_self, abs_zero]
          refine max_lt ?_ (max_lt ?_ ?_)
          · rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
          · rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
          · exact hδ
        have := hδ' _ hsK _ hxK hd
        rw [Real.dist_eq] at this
        rw [Real.norm_eq_abs]; exact this.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] at this
    exact this
  calc _ ≤ ∑ j ∈ Finset.range n, |(∫ x in s j..s (j + 1), F (s j) (s (j + 1)) x) -
        ∫ x in s j..s (j + 1), F x x x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range n, η * (s (j + 1) - s j) := Finset.sum_le_sum hb
    _ = η * (b - a) := by rw [← Finset.mul_sum, Finset.sum_range_sub s n, h0, hn]

end riemann

section stop
variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {𝔽 : Filtration ℝ≥0 m}

abbrev ST (𝔽 : Filtration ℝ≥0 m) (a : Ω → ℝ≥0) : Prop :=
  IsStoppingTime 𝔽 (fun ω => ((a ω : ℝ≥0) : WithTop ℝ≥0))

lemma st_max {a b : Ω → ℝ≥0} (ha : ST 𝔽 a) (hb : ST 𝔽 b) : ST 𝔽 (fun ω => max (a ω) (b ω)) := by
  have := ha.max hb
  simpa [ST, WithTop.coe_max] using this

lemma st_min {a b : Ω → ℝ≥0} (ha : ST 𝔽 a) (hb : ST 𝔽 b) : ST 𝔽 (fun ω => min (a ω) (b ω)) := by
  have := ha.min hb
  simpa [ST, WithTop.coe_min] using this

lemma st_const (c : ℝ≥0) : ST 𝔽 (fun _ : Ω => c) := isStoppingTime_const 𝔽 c

lemma ms_mono {a b : Ω → ℝ≥0} (ha : ST 𝔽 a) (hb : ST 𝔽 b) (hab : ∀ ω, a ω ≤ b ω) {A : Set Ω}
    (hA : MeasurableSet[ha.measurableSpace] A) : MeasurableSet[hb.measurableSpace] A :=
  IsStoppingTime.measurableSpace_mono ha hb (fun ω => WithTop.coe_le_coe.mpr (hab ω)) A hA

lemma ms_le {a : Ω → ℝ≥0} (ha : ST 𝔽 a) {A : Set Ω}
    (hA : MeasurableSet[ha.measurableSpace] A) : MeasurableSet A :=
  IsStoppingTime.measurableSpace_le ha A hA

lemma meas_coe {a : Ω → ℝ≥0} (ha : ST 𝔽 a) : Measurable[ha.measurableSpace] (fun ω => (a ω : ℝ)) := by
  refine measurable_of_Iic fun x => ?_
  by_cases hx : x < 0
  · convert @MeasurableSet.empty _ ha.measurableSpace
    ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
    exact lt_of_lt_of_le hx (a ω).2
  · push Not at hx
    convert ha.measurableSet_le' x.toNNReal using 1
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, WithTop.coe_le_coe]
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hx]

lemma meas_coe' {a : Ω → ℝ≥0} (ha : ST 𝔽 a) : Measurable (fun ω => (a ω : ℝ)) :=
  (meas_coe ha).mono (IsStoppingTime.measurableSpace_le ha) le_rfl

lemma inter_le {a b : Ω → ℝ≥0} (ha : ST 𝔽 a) (hb : ST 𝔽 b) {A : Set Ω}
    (hA : MeasurableSet[ha.measurableSpace] A) :
    MeasurableSet[hb.measurableSpace] (A ∩ {ω | a ω ≤ b ω}) := by
  have h1 := IsStoppingTime.measurableSet_inter_le ha hb A hA
  have h2 := IsStoppingTime.measurableSpace_mono (ha.min hb) hb (fun ω => min_le_right _ _) _ h1
  have e : {ω | a ω ≤ b ω} =
      {ω | ((a ω : ℝ≥0) : WithTop ℝ≥0) ≤ ((b ω : ℝ≥0) : WithTop ℝ≥0)} := by
    ext ω; simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe]
  rw [e]; exact h2

lemma const_le_ms {b : Ω → ℝ≥0} (hb : ST 𝔽 b) (c : ℝ≥0) (hc : ∀ ω, c ≤ b ω) {A : Set Ω}
    (hA : MeasurableSet[𝔽 c] A) : MeasurableSet[hb.measurableSpace] A :=
  IsStoppingTime.le_measurableSpace_of_const_le hb (fun ω => WithTop.coe_le_coe.mpr (hc ω)) A hA

section meas
variable (hrc : ∀ t : ℝ≥0, 𝔽 t = ⨅ s ∈ Set.Ioi t, 𝔽 s)
    {τ : Ω → ℝ≥0∞} {Y : ℝ≥0 → Ω → State d}
    (hcont : ∀ ω, ContinuousOn (fun s => Y s ω) {s : ℝ≥0 | τ ω ≤ (s : ℝ≥0∞)})
    (hadapt : ∀ s : ℝ≥0,
      Measurable[𝔽 s] (fun ω => if τ ω ≤ (s : ℝ≥0∞) then Y s ω else 0))
include hrc hcont hadapt

lemma sv_vec {σ : Ω → ℝ≥0} (hσ : ST 𝔽 σ) {A : Set Ω}
    (hA : MeasurableSet[hσ.measurableSpace] A) (hτ : ∀ ω ∈ A, τ ω ≤ σ ω) :
    StronglyMeasurable (A.indicator (fun ω => Y (σ ω) ω)) :=
  (IG.stoppedValue_stronglyMeasurable 𝔽 hrc τ Y hcont hadapt σ hσ A hA hτ).mono
    (IsStoppingTime.measurableSpace_le hσ)

lemma sv_meas {σ : Ω → ℝ≥0} (hσ : ST 𝔽 σ) {A : Set Ω}
    (hA : MeasurableSet[hσ.measurableSpace] A) (hτ : ∀ ω ∈ A, τ ω ≤ σ ω)
    (f : State d → ℝ) (hf : Continuous f) :
    StronglyMeasurable[hσ.measurableSpace] (A.indicator (fun ω => f (Y (σ ω) ω))) := by
  have h := IG.stoppedValue_stronglyMeasurable 𝔽 hrc τ Y hcont hadapt σ hσ A hA hτ
  have h2 := (hf.comp_stronglyMeasurable h).indicator hA
  convert h2 using 1
  refine Set.indicator_congr fun ω hω => ?_
  simp [Set.indicator_of_mem hω]

omit m hrc hadapt in
lemma ext_cont (ω : Ω) (a : ℝ≥0) (h : τ ω ≤ a) :
    Continuous (fun u : ℝ => Y (max u.toNNReal a) ω) := by
  refine (hcont ω).comp_continuous (continuous_real_toNNReal.max continuous_const) fun u => ?_
  show τ ω ≤ ((max u.toNNReal a : ℝ≥0) : ℝ≥0∞)
  exact le_trans h (ENNReal.coe_le_coe.mpr (le_max_right _ _))

lemma int_meas {α : Ω → ℝ≥0} (hα : ST 𝔽 α) {A : Set Ω}
    (hA : MeasurableSet[hα.measurableSpace] A) (hτ : ∀ ω ∈ A, τ ω ≤ α ω)
    (f : ℝ → State d → ℝ) (hf : Continuous (fun x : ℝ × State d => f x.1 x.2))
    (a b : Ω → ℝ) (ha : Measurable a) (hb : Measurable b)
    (hab : ∀ ω, a ω ≤ b ω) (hαa : ∀ ω ∈ A, (α ω : ℝ) ≤ a ω) :
    StronglyMeasurable (A.indicator (fun ω => ∫ u in a ω..b ω, f u (Y u.toNNReal ω))) := by
  set Z : ℝ → Ω → ℝ := fun u => A.indicator (fun ω => f u (Y (max u.toNNReal (α ω)) ω))
  have hZm : ∀ u, StronglyMeasurable (Z u) := by
    intro u
    have hσ : ST 𝔽 (fun ω => max u.toNNReal (α ω)) := st_max (st_const _) hα
    have hA' : MeasurableSet[hσ.measurableSpace] A :=
      ms_mono hα hσ (fun ω => le_max_right _ _) hA
    exact (sv_meas hrc hcont hadapt hσ hA'
      (fun ω hω => le_trans (hτ ω hω) (ENNReal.coe_le_coe.mpr (le_max_right _ _))) (f u)
      (hf.comp (continuous_const.prodMk continuous_id))).mono
      (IsStoppingTime.measurableSpace_le hσ)
  have hZc : ∀ ω, Continuous (fun u => Z u ω) := by
    intro ω
    by_cases hω : ω ∈ A
    · simp only [Z, Set.indicator_of_mem hω]
      exact hf.comp (continuous_id.prodMk (ext_cont hcont ω (α ω) (hτ ω hω)))
    · simp only [Z, Set.indicator_of_notMem hω]; exact continuous_const
  have hj : StronglyMeasurable (Function.uncurry Z) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hZc hZm
  set F : Ω × ℝ → ℝ := fun x => {x : Ω × ℝ | a x.1 < x.2 ∧ x.2 ≤ b x.1}.indicator
    (fun x => Z x.2 x.1) x
  have hFm : StronglyMeasurable F := by
    refine StronglyMeasurable.indicator ?_ ?_
    · exact hj.comp_measurable measurable_swap
    · exact (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hb.comp measurable_fst))
  have hI := hFm.integral_prod_right' (ν := (volume : Measure ℝ))
  convert hI using 1
  funext ω
  by_cases hω : ω ∈ A
  · rw [Set.indicator_of_mem hω, intervalIntegral.integral_of_le (hab ω),
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ Set.Ioc (a ω) (b ω)
    · rw [Set.indicator_of_mem hu]
      have hu' : (ω, u) ∈ {x : Ω × ℝ | a x.1 < x.2 ∧ x.2 ≤ b x.1} := hu
      simp only [F, Set.indicator_of_mem hu', Z, Set.indicator_of_mem hω]
      congr 2
      have : (α ω : ℝ) ≤ u := (hαa ω hω).trans hu.1.le
      rw [max_eq_left]
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ((α ω).2.trans this)]; exact this
    · rw [Set.indicator_of_notMem hu]
      have hu' : (ω, u) ∉ {x : Ω × ℝ | a x.1 < x.2 ∧ x.2 ≤ b x.1} := hu
      simp only [F, Set.indicator_of_notMem hu']
  · rw [Set.indicator_of_notMem hω]
    symm
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [F, Z, Set.indicator_of_notMem hω, Set.indicator_zero', Pi.zero_apply]
    by_cases hu : (ω, u) ∈ {x : Ω × ℝ | a x.1 < x.2 ∧ x.2 ≤ b x.1}
    · rw [Set.indicator_of_mem hu]; exact Set.indicator_of_notMem hω _
    · rw [Set.indicator_of_notMem hu]

end meas

end stop

end IG.Dynkin

namespace IG.Dynkin

section gen
variable {d k : ℕ}

lemma gen_eq (b : State d → State d) (σ : State d → Matrix (Fin d) (Fin k) ℝ)
    (u : State d → ℝ) (y : State d) :
    generator b σ u y = ∑ p, G u p y * b y p +
      (1 / 2) * ∑ p, ∑ q, (∑ r, σ y p r * σ y q r) * H u p q y := by
  unfold generator; rw [fderiv_expand]; rfl

lemma G_cont (u : State d → ℝ) (hu : ContDiff ℝ 2 u) (p : Fin d) : Continuous (G u p) :=
  (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const

lemma G_supp (u : State d → ℝ) (p : Fin d) : Function.support (G u p) ⊆ tsupport u := by
  intro z hz
  have hz' : fderiv ℝ u z ≠ 0 := by
    intro h0; apply hz; simp [G, h0]
  exact support_fderiv_subset ℝ hz'

lemma gen_cont (b : State d → State d) (σ : State d → Matrix (Fin d) (Fin k) ℝ)
    (hb : Continuous b) (hσ : ∀ p q, Continuous (fun y => σ y p q))
    (u : State d → ℝ) (hu : ContDiff ℝ 2 u) : Continuous (generator b σ u) := by
  have : generator b σ u = fun y => ∑ p, G u p y * b y p +
      (1 / 2) * ∑ p, ∑ q, (∑ r, σ y p r * σ y q r) * H u p q y := funext (gen_eq b σ u)
  rw [this]
  have hbp : ∀ p, Continuous (fun y => b y p) := fun p =>
    (PiLp.continuous_apply 2 _ p).comp hb
  exact (continuous_finset_sum _ fun p _ => (G_cont u hu p).mul (hbp p)).add
    (continuous_const.mul (continuous_finset_sum _ fun p _ => continuous_finset_sum _ fun q _ =>
      (continuous_finset_sum _ fun r _ => (hσ p r).mul (hσ q r)).mul (H_cont u hu p q)))

lemma gen_supp (b : State d → State d) (σ : State d → Matrix (Fin d) (Fin k) ℝ)
    (u : State d → ℝ) : Function.support (generator b σ u) ⊆ tsupport u := by
  intro z hz
  by_contra hzn
  apply hz
  have hG : ∀ p, G u p z = 0 := fun p => by
    by_contra h; exact hzn (G_supp u p h)
  have hH : ∀ p q, H u p q z = 0 := fun p q => by
    by_contra h; exact hzn (H_supp u p q h)
  rw [gen_eq]; simp [hG, hH]

lemma bdd_of_cs {u f : State d → ℝ} (hf : Continuous f) (hs : Function.support f ⊆ tsupport u)
    (hcs : HasCompactSupport u) : ∃ C, 0 ≤ C ∧ ∀ y, |f y| ≤ C := by
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support (hcs.mono' hs)
  exact ⟨max C 0, le_max_right _ _, fun y => (by simpa using hC y : |f y| ≤ C).trans
    (le_max_left _ _)⟩

end gen

section grid
variable {Ω : Type*} [m : MeasurableSpace Ω] {𝔽 : Filtration ℝ≥0 m}

noncomputable def tg (N : ℕ) (T : ℝ≥0) (j : ℕ) : ℝ≥0 := j * T / 2 ^ N

noncomputable def sg (N : ℕ) (T : ℝ≥0) (α β : Ω → ℝ≥0) (j : ℕ) (ω : Ω) : ℝ≥0 :=
  max (α ω) (min (tg N T j) (β ω))

variable (N : ℕ) (T : ℝ≥0) (α β : Ω → ℝ≥0)

lemma tg_zero : tg N T 0 = 0 := by simp [tg]

lemma tg_last : tg N T (2 ^ N) = T := by
  simp [tg]

lemma tg_mono {j j' : ℕ} (h : j ≤ j') : tg N T j ≤ tg N T j' := by
  unfold tg; gcongr

lemma tg_succ (j : ℕ) : (tg N T (j + 1) : ℝ) = tg N T j + (T : ℝ) / 2 ^ N := by
  simp [tg]; ring

lemma sg_zero (ω : Ω) : sg N T α β 0 ω = α ω := by
  simp [sg, tg_zero]

lemma sg_last (hαβ : ∀ ω, α ω ≤ β ω) (hβT : ∀ ω, β ω ≤ T) (ω : Ω) :
    sg N T α β (2 ^ N) ω = β ω := by
  simp [sg, tg_last, min_eq_right (hβT ω), hαβ ω]

lemma sg_mono {j j' : ℕ} (h : j ≤ j') (ω : Ω) : sg N T α β j ω ≤ sg N T α β j' ω := by
  unfold sg; gcongr; exact tg_mono N T h

lemma sg_ge (j : ℕ) (ω : Ω) : α ω ≤ sg N T α β j ω := le_max_left _ _

lemma sg_le (hαβ : ∀ ω, α ω ≤ β ω) (j : ℕ) (ω : Ω) : sg N T α β j ω ≤ β ω :=
  max_le (hαβ ω) (min_le_right _ _)

lemma sg_step (j : ℕ) (ω : Ω) :
    (sg N T α β (j + 1) ω : ℝ) - sg N T α β j ω ≤ (T : ℝ) / 2 ^ N := by
  have h := tg_succ N T j
  have : (0 : ℝ) ≤ T / 2 ^ N := by positivity
  unfold sg
  simp only [NNReal.coe_max, NNReal.coe_min]
  rcases le_total (tg N T (j + 1) : ℝ) (β ω) with h1 | h1 <;>
  rcases le_total (tg N T j : ℝ) (β ω) with h2 | h2 <;>
  simp only [min_eq_left, min_eq_right, h1, h2] <;>
  rcases le_total (α ω : ℝ) (tg N T j) with h3 | h3 <;>
  rcases le_total (α ω : ℝ) (tg N T (j + 1)) with h4 | h4 <;>
  rcases le_total (α ω : ℝ) (β ω) with h5 | h5 <;>
  simp only [max_eq_left, max_eq_right, h3, h4, h5] <;> linarith

lemma sg_st (hα : ST 𝔽 α) (hβ : ST 𝔽 β) (j : ℕ) : ST 𝔽 (sg N T α β j) :=
  st_max hα (st_min (st_const _) hβ)

end grid

end IG.Dynkin

namespace IG.Dynkin

section ball
variable {d : ℕ}

lemma bound_on_ball {ι : Type*} [Fintype ι] (f : ι → State d → ℝ) (hf : ∀ i, Continuous (f i))
    (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ i y, ‖y‖ ≤ R → |f i y| ≤ C := by
  have hK : IsCompact (Metric.closedBall (0 : State d) R) := isCompact_closedBall _ _
  have h := fun i => hK.exists_bound_of_continuousOn (hf i).continuousOn
  choose C hC using h
  refine ⟨∑ i, |C i|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun i y hy => ?_⟩
  have hy' : y ∈ Metric.closedBall (0 : State d) R := by simpa using hy
  calc |f i y| ≤ |C i| := (by simpa using hC i y hy' : |f i y| ≤ C i).trans (le_abs_self _)
    _ ≤ ∑ i, |C i| := Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ i)

end ball

section drift
variable {d : ℕ} {Ω : Type*} {b : State d → State d} {τ : Ω → ℝ≥0∞} {Y : ℝ≥0 → Ω → State d}

lemma drift_ii (hb : Continuous b)
    (hcont : ∀ ω, ContinuousOn (fun s => Y s ω) {s : ℝ≥0 | τ ω ≤ (s : ℝ≥0∞)})
    (ω : Ω) (hτ : τ ω ≠ ⊤) (p : Fin d) (x y : ℝ) :
    IntervalIntegrable (fun u : ℝ => if τ ω < ENNReal.ofReal u then b (Y u.toNNReal ω) p else 0)
      volume x y := by
  set τ' := (τ ω).toNNReal
  have hτ' : τ ω ≤ τ' := by simp [τ', ENNReal.coe_toNNReal hτ]
  set g : ℝ → ℝ := fun u => b (Y (max u.toNNReal τ') ω) p
  have hg : Continuous g := (PiLp.continuous_apply 2 _ p).comp (hb.comp (ext_cont hcont ω τ' hτ'))
  have heq : (fun u : ℝ => if τ ω < ENNReal.ofReal u then b (Y u.toNNReal ω) p else 0) =
      (Set.Ioi ((τ ω).toReal)).indicator g := by
    funext u
    by_cases hu : (τ ω).toReal < u
    · have h1 : τ ω < ENNReal.ofReal u := (ENNReal.lt_ofReal_iff_toReal_lt hτ).mpr hu
      rw [if_pos h1, Set.indicator_of_mem (Set.mem_Ioi.mpr hu)]
      have hm : max u.toNNReal τ' = u.toNNReal := by
        rw [max_eq_left]
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (ENNReal.toReal_nonneg.trans hu.le)]
        exact hu.le
      simp only [g, hm]
    · have h1 : ¬ τ ω < ENNReal.ofReal u := fun h =>
        hu ((ENNReal.lt_ofReal_iff_toReal_lt hτ).mp h)
      rw [if_neg h1, Set.indicator_of_notMem (by simpa using hu)]
  rw [heq, intervalIntegrable_iff]
  exact ((hg.integrableOn_Icc (a := min x y) (b := max x y)).mono_set
    Set.uIoc_subset_uIcc).indicator measurableSet_Ioi

lemma drift_diff (hb : Continuous b)
    (hcont : ∀ ω, ContinuousOn (fun s => Y s ω) {s : ℝ≥0 | τ ω ≤ (s : ℝ≥0∞)})
    (ω : Ω) (a c : ℝ≥0) (hτ : τ ω ≤ a) (hac : a ≤ c) (p : Fin d) :
    driftInt b τ Y c ω p - driftInt b τ Y a ω p = ∫ u in (a : ℝ)..(c : ℝ), b (Y u.toNNReal ω) p := by
  have hτ' : τ ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hτ
  unfold driftInt
  rw [intervalIntegral.integral_interval_sub_left (drift_ii hb hcont ω hτ' p _ _)
    (drift_ii hb hcont ω hτ' p _ _)]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu => ?_)
  rw [Set.uIoc_of_le (by exact_mod_cast hac)] at hu
  have : τ ω < ENNReal.ofReal u := by
    refine lt_of_le_of_lt hτ ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (a.2) hu.1)).mpr hu.1
  rw [if_pos this]

end drift

lemma exp_le (ρ : ℝ) (T : ℝ≥0) (s : ℝ) (hs0 : 0 ≤ s) (hsT : s ≤ T) :
    Real.exp (-ρ * s) ≤ Real.exp (|ρ| * T) := by
  apply Real.exp_le_exp.mpr
  have h1 : -ρ * s ≤ |ρ| * s := by
    have := neg_abs_le ρ
    nlinarith
  have h2 : |ρ| * s ≤ |ρ| * T := mul_le_mul_of_nonneg_left hsT (abs_nonneg _)
  linarith

section interval
variable {d k : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
variable {P : Measure Ω} {𝔽 : Filtration ℝ≥0 m} {W : ℝ≥0 → Ω → (Fin k → ℝ)}
  {b : State d → State d} {σ : State d → Matrix (Fin d) (Fin k) ℝ}
  {τ : Ω → ℝ≥0∞} {ζ : Ω → State d} {Y : ℝ≥0 → Ω → State d}

noncomputable def dM (b : State d → State d) (τ : Ω → ℝ≥0∞) (ζ : Ω → State d)
    (Y : ℝ≥0 → Ω → State d) (a c : Ω → ℝ≥0) (p : Fin d) (ω : Ω) : ℝ :=
  mart b τ ζ Y (c ω) ω p - mart b τ ζ Y (a ω) ω p

noncomputable def Ia (σ : State d → Matrix (Fin d) (Fin k) ℝ) (Y : ℝ≥0 → Ω → State d)
    (a c : Ω → ℝ≥0) (p q : Fin d) (ω : Ω) : ℝ :=
  ∫ u in (a ω : ℝ)..(c ω : ℝ), ∑ r, σ (Y u.toNNReal ω) p r * σ (Y u.toNNReal ω) q r

lemma sig_cont (hbσ : ∃ K : ℝ≥0, LipschitzWith K b ∧ ∀ p q, LipschitzWith K (fun y => σ y p q))
    (p : Fin d) (q : Fin k) : Continuous (fun y => σ y p q) := by
  obtain ⟨K, -, h⟩ := hbσ; exact (h p q).continuous

lemma b_cont (hbσ : ∃ K : ℝ≥0, LipschitzWith K b ∧ ∀ p q, LipschitzWith K (fun y => σ y p q)) :
    Continuous b := by
  obtain ⟨K, h, -⟩ := hbσ; exact h.continuous

lemma Ia_bound {a c : Ω → ℝ≥0} {A : Set Ω} (hac : ∀ ω, a ω ≤ c ω) (R Cs : ℝ)
    (hR : ∀ ω ∈ A, ∀ s : ℝ≥0, a ω ≤ s → s ≤ c ω → ‖Y s ω‖ ≤ R)
    (hCs : ∀ y : State d, ‖y‖ ≤ R → ∀ p q, |σ y p q| ≤ Cs) (p q : Fin d) (ω : Ω) (hω : ω ∈ A) :
    |Ia σ Y a c p q ω| ≤ k * Cs ^ 2 * ((c ω : ℝ) - a ω) := by
  unfold Ia
  have hle : (a ω : ℝ) ≤ c ω := by exact_mod_cast hac ω
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (a ω : ℝ)) (b := (c ω : ℝ))
    (C := k * Cs ^ 2) (f := fun u => ∑ r, σ (Y u.toNNReal ω) p r * σ (Y u.toNNReal ω) q r)
    (fun u hu => by
      rw [Set.uIoc_of_le hle] at hu
      have hu0 : (0 : ℝ) ≤ u := (a ω).2.trans hu.1.le
      have hY : ‖Y u.toNNReal ω‖ ≤ R := hR ω hω _
        (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu0]; exact hu.1.le)
        (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu0]; exact hu.2)
      rw [Real.norm_eq_abs]
      calc _ ≤ ∑ r : Fin k, |σ (Y u.toNNReal ω) p r * σ (Y u.toNNReal ω) q r| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r : Fin k, Cs ^ 2 := by
            gcongr with r
            rw [abs_mul, sq]
            exact mul_le_mul (hCs _ hY p r) (hCs _ hY q r) (abs_nonneg _)
              ((abs_nonneg _).trans (hCs _ hY p r))
        _ = k * Cs ^ 2 := by simp)
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] at this

lemma Ia_nonneg {a c : Ω → ℝ≥0} (hac : ∀ ω, a ω ≤ c ω) (p : Fin d) (ω : Ω) :
    0 ≤ Ia σ Y a c p p ω := by
  unfold Ia
  exact intervalIntegral.integral_nonneg (by exact_mod_cast hac ω)
    fun u _ => Finset.sum_nonneg fun r _ => mul_self_nonneg _

variable (hW : IsBrownianBasis P 𝔽 W)
  (hbσ : ∃ K : ℝ≥0, LipschitzWith K b ∧ ∀ p q, LipschitzWith K (fun y => σ y p q))
  (hY : SolvesFrom P 𝔽 W b σ τ ζ Y)
  {a c : Ω → ℝ≥0} (ha : ST 𝔽 a) (hc : ST 𝔽 c) (hac : ∀ ω, a ω ≤ c ω) (T : ℝ≥0)
  (hcT : ∀ ω, c ω ≤ T)
  {A : Set Ω} (hA : MeasurableSet[ha.measurableSpace] A) (hτA : ∀ ω ∈ A, τ ω ≤ a ω)
  (R Cs : ℝ) (hR : ∀ ω ∈ A, ∀ s : ℝ≥0, a ω ≤ s → s ≤ c ω → ‖Y s ω‖ ≤ R)
  (hCs : ∀ y : State d, ‖y‖ ≤ R → ∀ p q, |σ y p q| ≤ Cs)
include hW hbσ hY ha hc hac hcT hA hτA hR hCs

lemma dM_memLp (p : Fin d) : MemLp (A.indicator (dM b τ ζ Y a c p)) 4 P :=
  ((IG.incr_props P 𝔽 W hW b σ hbσ τ ζ Y hY a c ha hc hac T hcT A hA hτA R Cs hR hCs
    (fun _ => 0) stronglyMeasurable_const ⟨0, fun _ => by simp⟩).1 p)

lemma g_meas (ρ : ℝ) (f : State d → ℝ) (hf : Continuous f) :
    StronglyMeasurable[ha.measurableSpace]
      (fun ω => Real.exp (-ρ * a ω) * f (A.indicator (fun ω => Y (a ω) ω) ω)) := by
  refine StronglyMeasurable.mul ?_ ?_
  · exact (Real.continuous_exp.measurable.comp ((meas_coe ha).const_mul (-ρ))).stronglyMeasurable
  · exact hf.comp_stronglyMeasurable
      (IG.stoppedValue_stronglyMeasurable 𝔽 hW.2.1.1 τ Y hY.1 hY.2.1 a ha A hA hτA)

lemma g_bdd (ρ : ℝ) (f : State d → ℝ) (C : ℝ) (hC : ∀ y, |f y| ≤ C) :
    ∀ ω, |Real.exp (-ρ * a ω) * f (A.indicator (fun ω => Y (a ω) ω) ω)| ≤
      Real.exp (|ρ| * T) * C := by
  intro ω
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (exp_le ρ T _ (a ω).2 (by exact_mod_cast (hac ω).trans (hcT ω))) (hC _)
    (abs_nonneg _) (Real.exp_pos _).le

lemma M1_zero (u : State d → ℝ) (hu : ContDiff ℝ 2 u) (hcs : HasCompactSupport u) (ρ : ℝ) :
    Integrable (A.indicator (fun ω => Real.exp (-ρ * a ω) *
      ∑ p, G u p (Y (a ω) ω) * dM b τ ζ Y a c p ω)) P ∧
    ∫ ω, A.indicator (fun ω => Real.exp (-ρ * a ω) *
      ∑ p, G u p (Y (a ω) ω) * dM b τ ζ Y a c p ω) ω ∂P = 0 := by
  have := hW.1
  set g : Fin d → Ω → ℝ := fun p ω =>
    Real.exp (-ρ * a ω) * G u p (A.indicator (fun ω => Y (a ω) ω) ω)
  have hg : ∀ p, StronglyMeasurable[ha.measurableSpace] (g p) := fun p =>
    g_meas hW hbσ hY ha hc hac T hcT hA hτA R Cs hR hCs ρ _ (G_cont u hu p)
  have hgb : ∀ p, ∃ C, ∀ ω, |g p ω| ≤ C := fun p => by
    obtain ⟨C, -, hC⟩ := bdd_of_cs (G_cont u hu p) (G_supp u p) hcs
    exact ⟨_, g_bdd hW hbσ hY ha hc hac T hcT hA hτA R Cs hR hCs ρ _ C hC⟩
  have heq : A.indicator (fun ω => Real.exp (-ρ * a ω) *
      ∑ p, G u p (Y (a ω) ω) * dM b τ ζ Y a c p ω) =
      fun ω => ∑ p, g p ω * A.indicator (dM b τ ζ Y a c p) ω := by
    funext ω
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω, g, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    · simp [Set.indicator_of_notMem hω]
  have hint : ∀ p, Integrable (fun ω => g p ω * A.indicator (dM b τ ζ Y a c p) ω) P := by
    intro p
    obtain ⟨C, hC⟩ := hgb p
    exact ((dM_memLp hW hbσ hY ha hc hac T hcT hA hτA R Cs hR hCs p).integrable
      (by norm_num)).bdd_mul ((hg p).mono (IsStoppingTime.measurableSpace_le ha)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)
  rw [heq]
  refine ⟨integrable_finsetSum _ fun p _ => hint p, ?_⟩
  rw [integral_finsetSum _ fun p _ => hint p]
  refine Finset.sum_eq_zero fun p _ => ?_
  exact (IG.incr_props P 𝔽 W hW b σ hbσ τ ζ Y hY a c ha hc hac T hcT A hA hτA R Cs hR hCs
    (g p) (hg p) (hgb p)).2.1 p

lemma Ia_sm (p q : Fin d) : StronglyMeasurable (A.indicator (Ia σ Y a c p q)) := by
  have := int_meas hW.2.1.1 hY.1 hY.2.1 ha hA hτA
    (fun _ y => ∑ r, σ y p r * σ y q r)
    (continuous_finsetSum _ fun r _ =>
      ((sig_cont hbσ p r).comp continuous_snd).mul ((sig_cont hbσ q r).comp continuous_snd))
    (fun ω => (a ω : ℝ)) (fun ω => (c ω : ℝ)) (meas_coe' ha) (meas_coe' hc)
    (fun ω => by exact_mod_cast hac ω) (fun ω _ => le_rfl)
  exact this

lemma Ia_int (p q : Fin d) : Integrable (A.indicator (Ia σ Y a c p q)) P := by
  have := hW.1
  refine Integrable.of_bound (Ia_sm hW hbσ hY ha hc hac T hcT hA hτA R Cs hR hCs p q).aestronglyMeasurable
    (k * Cs ^ 2 * T) (Eventually.of_forall fun ω => ?_)
  have hCs0 : 0 ≤ k * Cs ^ 2 := by positivity
  by_cases hω : ω ∈ A
  · rw [Set.indicator_of_mem hω, Real.norm_eq_abs]
    refine (Ia_bound hac R Cs hR hCs p q ω hω).trans ?_
    gcongr
    have h1 : (c ω : ℝ) ≤ T := by exact_mod_cast hcT ω
    have h2 : (0 : ℝ) ≤ a ω := (a ω).2
    linarith
  · rw [Set.indicator_of_notMem hω, norm_zero]; positivity

lemma M2_zero (u : State d → ℝ) (hu : ContDiff ℝ 2 u) (hcs : HasCompactSupport u) (ρ : ℝ) :
    Integrable (A.indicator (fun ω => Real.exp (-ρ * a ω) * ((1 / 2) * ∑ p, ∑ q,
      H u p q (Y (a ω) ω) * (dM b τ ζ Y a c p ω * dM b τ ζ Y a c q ω - Ia σ Y a c p q ω)))) P ∧
    ∫ ω, A.indicator (fun ω => Real.exp (-ρ * a ω) * ((1 / 2) * ∑ p, ∑ q,
      H u p q (Y (a ω) ω) * (dM b τ ζ Y a c p ω * dM b τ ζ Y a c q ω - Ia σ Y a c p q ω))) ω ∂P
      = 0 := by
  have := hW.1
  set g : Fin d → Fin d → Ω → ℝ := fun p q ω =>
    Real.exp (-ρ * a ω) * ((1 / 2) * H u p q (A.indicator (fun ω => Y (a ω) ω) ω))
  have hg : ∀ p q, StronglyMeasurable[ha.measurableSpace] (g p q) := fun p q =>
    g_meas hW hbσ hY ha hc hac T hcT hA hτA R Cs hR hCs ρ _
      (continuous_const.mul (H_cont u hu p q))
  have hgb : ∀ p q, ∃ C, ∀ ω, |g p q ω| ≤ C := fun p q => by
    obtain ⟨C, -, hC⟩ := bdd_of_cs (H_cont u hu p q) (H_supp u p q) hcs
    refine ⟨_, g_bdd hW hbσ hY ha hc hac T hcT hA hτA R Cs hR hCs ρ (fun y => (1 / 2) * H u p q y)
      ((1 / 2) * C) ?_⟩
    intro y; rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left (hC y) (by norm_num)
  set x : Fin d → Ω → ℝ := fun p => A.indicator (dM b τ ζ Y a c p)
  have heq : A.indicator (fun ω => Real.exp (-ρ * a ω) * ((1 / 2) * ∑ p, ∑ q,
      H u p q (Y (a ω) ω) * (dM b τ ζ Y a c p ω * dM b τ ζ Y a c q ω - Ia σ Y a c p q ω))) =
      fun ω => ∑ p, ∑ q, (g p q ω * x p ω * x q ω -
        g p q ω * A.indicator (Ia σ Y a c p q) ω) := by
    funext ω
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω, g, x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    · simp [Set.indicator_of_notMem hω, x]
  have hx2 : ∀ p, MemLp (x p) 2 P := fun p =>
    (dM_memLp hW hbσ hY ha hc hac T hcT hA hτA R Cs hR hCs p).mono_exponent (by norm_num)
  have hint1 : ∀ p q, Integrable (fun ω => g p q ω * x p ω * x q ω) P := by
    intro p q
    obtain ⟨C, hC⟩ := hgb p q
    have h12 : Integrable (fun ω => x p ω * x q ω) P := (hx2 p).integrable_mul (hx2 q)
    have := h12.bdd_mul ((hg p q).mono (IsStoppingTime.measurableSpace_le ha)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)
    simpa only [mul_assoc] using this
  have hint2 : ∀ p q, Integrable (fun ω => g p q ω * A.indicator (Ia σ Y a c p q) ω) P := by
    intro p q
    obtain ⟨C, hC⟩ := hgb p q
    exact (Ia_int hW hbσ hY ha hc hac T hcT hA hτA R Cs hR hCs p q).bdd_mul
      ((hg p q).mono (IsStoppingTime.measurableSpace_le ha)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)
  have hint : ∀ p q, Integrable (fun ω => g p q ω * x p ω * x q ω -
      g p q ω * A.indicator (Ia σ Y a c p q) ω) P := fun p q => (hint1 p q).sub (hint2 p q)
  rw [heq]
  refine ⟨integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hint p q, ?_⟩
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hint p q]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [integral_finsetSum _ fun q _ => hint p q]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [integral_sub (hint1 p q) (hint2 p q), sub_eq_zero]
  exact (IG.incr_props P 𝔽 W hW b σ hbσ τ ζ Y hY a c ha hc hac T hcT A hA hτA R Cs hR hCs
    (g p q) (hg p q) (hgb p q)).2.2.1 p q

lemma sq_bound (h : ℝ) (hh0 : 0 ≤ h) (hh : ∀ ω, (c ω : ℝ) - a ω ≤ h) (p : Fin d) :
    ∫ ω, (A.indicator (dM b τ ζ Y a c p) ω) ^ 2 ∂P ≤ k * Cs ^ 2 * h := by
  have := hW.1
  have hD := (IG.incr_props P 𝔽 W hW b σ hbσ τ ζ Y hY a c ha hc hac T hcT A hA hτA R Cs hR hCs
    (fun _ => 1) stronglyMeasurable_const ⟨1, fun _ => by simp⟩).2.2.1 p p
  have e1 : (fun ω => (A.indicator (dM b τ ζ Y a c p) ω) ^ 2) = fun ω => 1 *
      A.indicator (fun ω => mart b τ ζ Y (c ω) ω p - mart b τ ζ Y (a ω) ω p) ω *
      A.indicator (fun ω => mart b τ ζ Y (c ω) ω p - mart b τ ζ Y (a ω) ω p) ω := by
    funext ω; rw [one_mul, sq]; rfl
  rw [e1, hD]
  have e2 : ∫ ω, (fun _ => (1 : ℝ)) ω * A.indicator (fun ω => ∫ u in (a ω : ℝ)..(c ω : ℝ),
      ∑ q, σ (Y u.toNNReal ω) p q * σ (Y u.toNNReal ω) p q) ω ∂P =
      ∫ ω, A.indicator (Ia σ Y a c p p) ω ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω => by simp only [one_mul]; rfl)
  rw [e2]
  have hk : 0 ≤ k * Cs ^ 2 * h := by positivity
  calc ∫ ω, A.indicator (Ia σ Y a c p p) ω ∂P ≤ ∫ _ω, k * Cs ^ 2 * h ∂P := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun ω => ?_) (integrable_const _)
          (Eventually.of_forall fun ω => ?_)
        · by_cases hω : ω ∈ A
          · rw [Set.indicator_of_mem hω]; exact Ia_nonneg hac p ω
          · rw [Set.indicator_of_notMem hω]; exact le_rfl
        · by_cases hω : ω ∈ A
          · simp only [Set.indicator_of_mem hω]
            refine (le_abs_self _).trans ((Ia_bound hac R Cs hR hCs p p ω hω).trans ?_)
            exact mul_le_mul_of_nonneg_left (hh ω) (by positivity)
          · simp only [Set.indicator_of_notMem hω]; exact hk
    _ = k * Cs ^ 2 * h := by simp

omit hcT in
lemma fourth_bound (t₀ h : ℝ≥0) (hwin : ∀ ω, a ω = c ω ∨ (t₀ ≤ a ω ∧ c ω ≤ t₀ + h))
    (p : Fin d) :
    ∫ ω, (A.indicator (dM b τ ζ Y a c p) ω) ^ 4 ∂P ≤ 6 * (k : ℝ) ^ 4 * Cs ^ 4 * (h : ℝ) ^ 2 := by
  set a' : Ω → ℝ≥0 := fun ω => min (max (a ω) t₀) (t₀ + h)
  set c' : Ω → ℝ≥0 := fun ω => min (max (c ω) t₀) (t₀ + h)
  have ha' : ST 𝔽 a' := st_min (st_max ha (st_const t₀)) (st_const _)
  have hc' : ST 𝔽 c' := st_min (st_max hc (st_const t₀)) (st_const _)
  have hac' : ∀ ω, a' ω ≤ c' ω := fun ω => by
    simp only [a', c']; gcongr; exact hac ω
  have ht₀ : ∀ ω, t₀ ≤ a' ω := fun ω => le_min (le_max_right _ _) le_self_add
  set A' : Set Ω := (A ∩ {ω | a ω ≤ a' ω}) ∩ {ω | t₀ < c ω}
  have hA' : MeasurableSet[ha'.measurableSpace] A' := by
    refine (inter_le ha ha' hA).inter ?_
    refine const_le_ms ha' t₀ ht₀ ?_
    have h1 := hc t₀
    have e : {ω | t₀ < c ω} = {ω | ((c ω : ℝ≥0) : WithTop ℝ≥0) ≤ t₀}ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, WithTop.coe_le_coe, not_le]
    rw [e]; exact h1.compl
  have hτA' : ∀ ω ∈ A', τ ω ≤ a' ω := fun ω hω =>
    (hτA ω hω.1.1).trans (ENNReal.coe_le_coe.mpr hω.1.2)
  have hc'c : ∀ ω ∈ A', c' ω ≤ c ω := fun ω hω => by
    have : max (c ω) t₀ = c ω := max_eq_left hω.2.le
    simp only [c', this]; exact min_le_left _ _
  have hR' : ∀ ω ∈ A', ∀ s : ℝ≥0, a' ω ≤ s → s ≤ c' ω → ‖Y s ω‖ ≤ R := fun ω hω s h1 h2 =>
    hR ω hω.1.1 s (hω.1.2.trans h1) (h2.trans (hc'c ω hω))
  have hD := (IG.incr_props P 𝔽 W hW b σ hbσ τ ζ Y hY a' c' ha' hc' hac' (t₀ + h)
    (fun ω => min_le_right _ _) A' hA' hτA' R Cs hR' hCs (fun _ => 0) stronglyMeasurable_const
    ⟨0, fun _ => by simp⟩).2.2.2 t₀ h (fun ω => ⟨ht₀ ω, min_le_right _ _⟩) p
  have heq : (fun ω => (A.indicator (dM b τ ζ Y a c p) ω) ^ 4) = fun ω =>
      (A'.indicator (fun ω => mart b τ ζ Y (c' ω) ω p - mart b τ ζ Y (a' ω) ω p) ω) ^ 4 := by
    funext ω
    by_cases hω : ω ∈ A
    · rcases hwin ω with h1 | ⟨h1, h2⟩
      · have : a' ω = c' ω := by simp only [a', c', h1]
        rw [Set.indicator_of_mem hω]
        simp only [dM, h1, sub_self]
        by_cases hω' : ω ∈ A'
        · rw [Set.indicator_of_mem hω', this, sub_self]
        · rw [Set.indicator_of_notMem hω']
      · by_cases hlt : a ω < c ω
        · have e1 : a' ω = a ω := by
            simp only [a', max_eq_left h1]; exact min_eq_left ((hac ω).trans h2)
          have e2 : c' ω = c ω := by
            simp only [c', max_eq_left (h1.trans (hac ω))]; exact min_eq_left h2
          have hω' : ω ∈ A' := ⟨⟨hω, by simp [e1]⟩, lt_of_le_of_lt h1 hlt⟩
          rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω', e1, e2]; rfl
        · have h3 : a ω = c ω := le_antisymm (hac ω) (not_lt.mp hlt)
          have : a' ω = c' ω := by simp only [a', c', h3]
          rw [Set.indicator_of_mem hω]
          simp only [dM, h3, sub_self]
          by_cases hω' : ω ∈ A'
          · rw [Set.indicator_of_mem hω', this, sub_self]
          · rw [Set.indicator_of_notMem hω']
    · have hω' : ω ∉ A' := fun h => hω h.1.1
      rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω']
  rw [heq]; exact hD

end interval

end IG.Dynkin

namespace IG.Dynkin

section ineq
variable {d : ℕ}

lemma memLp4_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {x : Ω → ℝ} (hx : MemLp x 4 P) :
    Integrable (fun ω => x ω ^ 4) P := by
  have := hx.integrable_norm_rpow (by norm_num) (by norm_num)
  refine this.congr (Eventually.of_forall fun ω => ?_)
  simp only [Real.norm_eq_abs]
  norm_num
  exact Even.pow_abs ⟨2, rfl⟩ _

lemma amgm (ε h x : ℝ) (hε : 0 < ε) : h * |x| ≤ (h ^ 2 / ε + ε * x ^ 2) / 2 := by
  have h1 : 0 ≤ (h - ε * |x|) ^ 2 / ε := by positivity
  have e : (h - ε * |x|) ^ 2 / ε = h ^ 2 / ε + ε * x ^ 2 - 2 * (h * |x|) := by
    field_simp; rw [← sq_abs x]; ring
  linarith

lemma pow4_le (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b), sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg a,
    sq_nonneg b, sq_nonneg (a * b)]

lemma cr_bound (E₀ KH Cb ε h e : ℝ) (hε : 0 < ε) (hKH : 0 ≤ KH) (hCb : 0 ≤ Cb) (hh : 0 ≤ h)
    (he : |e| ≤ E₀) (Hm : Fin d → Fin d → ℝ) (hH : ∀ p q, |Hm p q| ≤ KH) (D x : Fin d → ℝ)
    (hD : ∀ p, |D p| ≤ Cb * h) :
    |e * ((1 / 2) * ∑ p, ∑ q, Hm p q * (D p * D q + D p * x q + x p * D q))| ≤
      E₀ * KH * ((d : ℝ) ^ 2 * (Cb ^ 2 + Cb / ε) * h ^ 2 / 2 + ε * Cb * d * (∑ p, x p ^ 2) / 2) := by
  have hE₀ : 0 ≤ E₀ := (abs_nonneg _).trans he
  have hterm : ∀ p q, |Hm p q * (D p * D q + D p * x q + x p * D q)| ≤
      KH * (Cb ^ 2 * h ^ 2 + Cb * ((h ^ 2 / ε + ε * x q ^ 2) / 2) +
        Cb * ((h ^ 2 / ε + ε * x p ^ 2) / 2)) := by
    intro p q
    rw [abs_mul]
    refine mul_le_mul (hH p q) ?_ (abs_nonneg _) hKH
    have h1 : |D p * D q| ≤ Cb ^ 2 * h ^ 2 := by
      rw [abs_mul]; nlinarith [hD p, hD q, abs_nonneg (D p), abs_nonneg (D q)]
    have h2 : |D p * x q| ≤ Cb * ((h ^ 2 / ε + ε * x q ^ 2) / 2) := by
      rw [abs_mul]
      calc |D p| * |x q| ≤ Cb * h * |x q| := mul_le_mul_of_nonneg_right (hD p) (abs_nonneg _)
        _ = Cb * (h * |x q|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (amgm ε h (x q) hε) hCb
    have h3 : |x p * D q| ≤ Cb * ((h ^ 2 / ε + ε * x p ^ 2) / 2) := by
      rw [abs_mul, mul_comm]
      calc |D q| * |x p| ≤ Cb * h * |x p| := mul_le_mul_of_nonneg_right (hD q) (abs_nonneg _)
        _ = Cb * (h * |x p|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (amgm ε h (x p) hε) hCb
    calc _ ≤ |D p * D q + D p * x q| + |x p * D q| := abs_add_le _ _
      _ ≤ |D p * D q| + |D p * x q| + |x p * D q| := by gcongr; exact abs_add_le _ _
      _ ≤ _ := by linarith
  have hgen : ∀ (a0 b0 : ℝ) (f : Fin d → ℝ),
      ∑ p : Fin d, ∑ q : Fin d, (a0 + b0 * f q + b0 * f p) =
        (d : ℝ) ^ 2 * a0 + 2 * d * b0 * ∑ p, f p := by
    intro a0 b0 f
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hsum : ∑ p : Fin d, ∑ q : Fin d, KH * (Cb ^ 2 * h ^ 2 + Cb * ((h ^ 2 / ε + ε * x q ^ 2) / 2) +
      Cb * ((h ^ 2 / ε + ε * x p ^ 2) / 2)) =
      KH * ((d : ℝ) ^ 2 * (Cb ^ 2 + Cb / ε) * h ^ 2 + ε * Cb * d * (∑ p, x p ^ 2)) := by
    have := hgen (KH * (Cb ^ 2 * h ^ 2 + Cb * (h ^ 2 / ε))) (KH * Cb * ε / 2) (fun p => x p ^ 2)
    rw [show (∑ p : Fin d, ∑ q : Fin d, KH * (Cb ^ 2 * h ^ 2 + Cb * ((h ^ 2 / ε + ε * x q ^ 2) / 2) +
      Cb * ((h ^ 2 / ε + ε * x p ^ 2) / 2))) = ∑ p : Fin d, ∑ q : Fin d,
        (KH * (Cb ^ 2 * h ^ 2 + Cb * (h ^ 2 / ε)) + KH * Cb * ε / 2 * x q ^ 2 +
          KH * Cb * ε / 2 * x p ^ 2) from
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring, this]
    ring
  calc _ = |e| * ((1 / 2) * |∑ p, ∑ q, Hm p q * (D p * D q + D p * x q + x p * D q)|) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ E₀ * ((1 / 2) * ∑ p : Fin d, ∑ q : Fin d, KH * (Cb ^ 2 * h ^ 2 +
          Cb * ((h ^ 2 / ε + ε * x q ^ 2) / 2) + Cb * ((h ^ 2 / ε + ε * x p ^ 2) / 2))) := by
        refine mul_le_mul he (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity) hE₀
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => hterm p q)
    _ = _ := by rw [hsum]; ring

lemma rm_bound (E₀ Cb ε K δ h e r : ℝ) (hε : 0 < ε) (hK : 0 ≤ K) (hδ : 0 < δ) (hCb : 0 ≤ Cb)
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (he : |e| ≤ E₀) (D x : Fin d → ℝ) (hD : ∀ p, |D p| ≤ Cb * h)
    (hr : |r| ≤ ε * (∑ p, (D p + x p) ^ 2) + K / δ ^ 2 * (∑ p, (D p + x p) ^ 2) ^ 2) :
    |e * r| ≤ E₀ * (ε * (2 * d * Cb ^ 2 * h ^ 2 + 2 * ∑ p, x p ^ 2) +
      K / δ ^ 2 * (8 * d ^ 2 * Cb ^ 4 * h ^ 2 + 8 * d * ∑ p, x p ^ 4)) := by
  have hE₀ : 0 ≤ E₀ := (abs_nonneg _).trans he
  have hD2 : ∀ p, D p ^ 2 ≤ Cb ^ 2 * h ^ 2 := fun p => by
    rw [← mul_pow, ← sq_abs (D p)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hD p) 2
  have hD4 : ∀ p, D p ^ 4 ≤ Cb ^ 4 * h ^ 2 := fun p => by
    have h1 : D p ^ 4 = (D p ^ 2) ^ 2 := by ring
    have h2 : (D p ^ 2) ^ 2 ≤ (Cb ^ 2 * h ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) (hD2 p) 2
    have h3 : h ^ 4 ≤ h ^ 2 := pow_le_pow_of_le_one hh hh1 (by norm_num)
    calc D p ^ 4 ≤ (Cb ^ 2 * h ^ 2) ^ 2 := h1 ▸ h2
      _ = Cb ^ 4 * h ^ 4 := by ring
      _ ≤ Cb ^ 4 * h ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
  set S := ∑ p, (D p + x p) ^ 2
  have hS : S ≤ 2 * d * Cb ^ 2 * h ^ 2 + 2 * ∑ p, x p ^ 2 := by
    calc S ≤ ∑ p, (2 * (Cb ^ 2 * h ^ 2) + 2 * x p ^ 2) := Finset.sum_le_sum fun p _ => by
          nlinarith [hD2 p, sq_nonneg (D p - x p)]
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]; ring
  have hS2 : S ^ 2 ≤ 8 * d ^ 2 * Cb ^ 4 * h ^ 2 + 8 * d * ∑ p, x p ^ 4 := by
    calc S ^ 2 ≤ (Finset.univ : Finset (Fin d)).card * ∑ p, ((D p + x p) ^ 2) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ d * ∑ p, (8 * (Cb ^ 4 * h ^ 2) + 8 * x p ^ 4) := by
          rw [Finset.card_univ, Fintype.card_fin]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) (by positivity)
          have := pow4_le (D p) (x p)
          nlinarith [hD4 p]
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]; ring
  rw [abs_mul]
  refine mul_le_mul he (hr.trans ?_) (abs_nonneg _) hE₀
  have hc : 0 ≤ K / δ ^ 2 := by positivity
  gcongr

lemma norm_sq_coord (v : State d) : ‖v‖ ^ 2 = ∑ p, v p ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

lemma taylor_coord (u : State d → ℝ) (hu : ContDiff ℝ 2 u) (hcs : HasCompactSupport u) :
    ∃ K, 0 ≤ K ∧ ∀ ε > 0, ∃ δ > 0, ∀ y v : State d,
      |rem u y v| ≤ ε * (∑ p, v p ^ 2) + K / δ ^ 2 * (∑ p, v p ^ 2) ^ 2 := by
  obtain ⟨⟨K₀, hK₀⟩, hε⟩ := taylor u hu hcs
  refine ⟨max K₀ 0, le_max_right _ _, fun ε hε0 => ?_⟩
  obtain ⟨δ, hδ, hδ'⟩ := hε ε hε0
  refine ⟨δ, hδ, fun y v => ?_⟩
  rw [← norm_sq_coord]
  have hK : 0 ≤ max K₀ 0 := le_max_right _ _
  by_cases hv : ‖v‖ ≤ δ
  · have := hδ' y v hv
    have : 0 ≤ max K₀ 0 / δ ^ 2 * (‖v‖ ^ 2) ^ 2 := by positivity
    linarith
  · push Not at hv
    have h1 := hK₀ y v
    have h2 : K₀ * ‖v‖ ^ 2 ≤ max K₀ 0 * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have h3 : max K₀ 0 * ‖v‖ ^ 2 ≤ max K₀ 0 / δ ^ 2 * (‖v‖ ^ 2) ^ 2 := by
      have hd : δ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ hδ.le hv.le 2
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have : 0 ≤ max K₀ 0 * ‖v‖ ^ 2 := by positivity
      nlinarith
    have : 0 ≤ ε * ‖v‖ ^ 2 := by positivity
    linarith

end ineq

section alg
variable {d : ℕ}

lemma alg (ea ec ua uc I r : ℝ) (G : Fin d → ℝ) (H : Fin d → Fin d → ℝ) (D M : Fin d → ℝ)
    (Ia : Fin d → Fin d → ℝ)
    (hr : r = uc - ua - ∑ p, G p * (D p + M p) -
      (1 / 2) * ∑ p, ∑ q, H p q * (D p + M p) * (D q + M q)) :
    ec * uc - ea * ua - I =
      (ea * (∑ p, G p * D p + (1 / 2) * ∑ p, ∑ q, H p q * Ia p q) + (ec - ea) * uc - I) +
      ea * ∑ p, G p * M p + ea * ((1 / 2) * ∑ p, ∑ q, H p q * (M p * M q - Ia p q)) +
      (ea * ((1 / 2) * ∑ p, ∑ q, H p q * (D p * D q + D p * M q + M p * D q)) + ea * r) := by
  have h1 : ∑ p, G p * (D p + M p) = ∑ p, G p * D p + ∑ p, G p * M p := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ => by ring
  have h2 : ∑ p, ∑ q, H p q * (D p + M p) * (D q + M q) = ∑ p, ∑ q, H p q * Ia p q +
      ∑ p, ∑ q, H p q * (M p * M q - Ia p q) +
      ∑ p, ∑ q, H p q * (D p * D q + D p * M q + M p * D q) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [hr, h1, h2]; ring

end alg

end IG.Dynkin

namespace IG.Dynkin

section defs
variable {d k : ℕ} {Ω : Type*}

noncomputable def gfun (b : State d → State d) (σ : State d → Matrix (Fin d) (Fin k) ℝ)
    (u : State d → ℝ) (ρ s : ℝ) (y : State d) : ℝ :=
  Real.exp (-ρ * s) * (generator b σ u y - ρ * u y)

noncomputable def Phi (b : State d → State d) (σ : State d → Matrix (Fin d) (Fin k) ℝ)
    (u : State d → ℝ) (ρ : ℝ) (Y : ℝ≥0 → Ω → State d) (a c : Ω → ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-ρ * c ω) * u (Y (c ω) ω) - Real.exp (-ρ * a ω) * u (Y (a ω) ω) -
    ∫ s in (a ω : ℝ)..(c ω : ℝ), gfun b σ u ρ s (Y s.toNNReal ω)

noncomputable def dD (b : State d → State d) (τ : Ω → ℝ≥0∞) (ζ : Ω → State d)
    (Y : ℝ≥0 → Ω → State d) (a c : Ω → ℝ≥0) (p : Fin d) (ω : Ω) : ℝ :=
  (Y (c ω) ω p - Y (a ω) ω p) - dM b τ ζ Y a c p ω

noncomputable def Lp (b : State d → State d) (σ : State d → Matrix (Fin d) (Fin k) ℝ)
    (τ : Ω → ℝ≥0∞) (ζ : Ω → State d) (u : State d → ℝ) (ρ : ℝ) (Y : ℝ≥0 → Ω → State d)
    (a c : Ω → ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-ρ * a ω) * (∑ p, G u p (Y (a ω) ω) * dD b τ ζ Y a c p ω +
      (1 / 2) * ∑ p, ∑ q, H u p q (Y (a ω) ω) * Ia σ Y a c p q ω) +
    (Real.exp (-ρ * c ω) - Real.exp (-ρ * a ω)) * u (Y (c ω) ω) -
    ∫ s in (a ω : ℝ)..(c ω : ℝ), gfun b σ u ρ s (Y s.toNNReal ω)

noncomputable def CR (b : State d → State d) (τ : Ω → ℝ≥0∞) (ζ : Ω → State d)
    (u : State d → ℝ) (ρ : ℝ) (Y : ℝ≥0 → Ω → State d) (a c : Ω → ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-ρ * a ω) * ((1 / 2) * ∑ p, ∑ q, H u p q (Y (a ω) ω) *
      (dD b τ ζ Y a c p ω * dD b τ ζ Y a c q ω + dD b τ ζ Y a c p ω * dM b τ ζ Y a c q ω +
        dM b τ ζ Y a c p ω * dD b τ ζ Y a c q ω)) +
    Real.exp (-ρ * a ω) * rem u (Y (a ω) ω) (Y (c ω) ω - Y (a ω) ω)

lemma decomp (b : State d → State d) (σ : State d → Matrix (Fin d) (Fin k) ℝ)
    (τ : Ω → ℝ≥0∞) (ζ : Ω → State d) (u : State d → ℝ) (ρ : ℝ) (Y : ℝ≥0 → Ω → State d)
    (a c : Ω → ℝ≥0) (ω : Ω) :
    Phi b σ u ρ Y a c ω = Lp b σ τ ζ u ρ Y a c ω +
      Real.exp (-ρ * a ω) * ∑ p, G u p (Y (a ω) ω) * dM b τ ζ Y a c p ω +
      Real.exp (-ρ * a ω) * ((1 / 2) * ∑ p, ∑ q, H u p q (Y (a ω) ω) *
        (dM b τ ζ Y a c p ω * dM b τ ζ Y a c q ω - Ia σ Y a c p q ω)) +
      CR b τ ζ u ρ Y a c ω := by
  unfold Phi Lp CR
  apply alg
  have hv : ∀ p, (Y (c ω) ω - Y (a ω) ω) p = dD b τ ζ Y a c p ω + dM b τ ζ Y a c p ω := by
    intro p; simp [dD]
  unfold rem
  simp only [hv, add_sub_cancel]

lemma rem_zero (u : State d → ℝ) : rem u 0 0 = 0 := by simp [rem]

lemma rem_cont (u : State d → ℝ) (hu : ContDiff ℝ 2 u) :
    Continuous (fun x : State d × State d => rem u x.1 x.2) := by
  unfold rem
  have hc : ∀ p, Continuous (fun x : State d × State d => x.2 p) := fun p =>
    (PiLp.continuous_apply 2 _ p).comp continuous_snd
  refine (((hu.continuous.comp (continuous_fst.add continuous_snd)).sub
    (hu.continuous.comp continuous_fst)).sub
    (continuous_finsetSum _ fun p _ => ((G_cont u hu p).comp continuous_fst).mul (hc p))).sub
    (continuous_const.mul (continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ =>
      (((H_cont u hu p q).comp continuous_fst).mul (hc p)).mul (hc q)))

lemma gfun_cont (b : State d → State d) (σ : State d → Matrix (Fin d) (Fin k) ℝ)
    (hb : Continuous b) (hσ : ∀ p q, Continuous (fun y => σ y p q))
    (u : State d → ℝ) (hu : ContDiff ℝ 2 u) (ρ : ℝ) :
    Continuous (fun x : ℝ × State d => gfun b σ u ρ x.1 x.2) := by
  unfold gfun
  exact ((Real.continuous_exp.comp (continuous_const.mul continuous_fst))).mul
    (((gen_cont b σ hb hσ u hu).comp continuous_snd).sub
      (continuous_const.mul (hu.continuous.comp continuous_snd)))

end defs

section phi
variable {d k : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
variable {P : Measure Ω} {𝔽 : Filtration ℝ≥0 m} {W : ℝ≥0 → Ω → (Fin k → ℝ)}
  {b : State d → State d} {σ : State d → Matrix (Fin d) (Fin k) ℝ}
  {τ : Ω → ℝ≥0∞} {ζ : Ω → State d} {Y : ℝ≥0 → Ω → State d}

lemma gfun_bdd (b : State d → State d) (σ : State d → Matrix (Fin d) (Fin k) ℝ)
    (hb : Continuous b) (hσ : ∀ p q, Continuous (fun y => σ y p q))
    (u : State d → ℝ) (hu : ContDiff ℝ 2 u) (hcs : HasCompactSupport u) (ρ : ℝ) (T : ℝ≥0) :
    ∃ C, 0 ≤ C ∧ ∀ (s : ℝ) (y : State d), 0 ≤ s → s ≤ (T : ℝ) → |gfun b σ u ρ s y| ≤ C := by
  obtain ⟨Cg, hCg0, hCg⟩ := bdd_of_cs (gen_cont b σ hb hσ u hu) (gen_supp b σ u) hcs
  obtain ⟨Cu, hCu0, hCu⟩ := bdd_of_cs hu.continuous subset_closure hcs
  refine ⟨Real.exp (|ρ| * T) * (Cg + |ρ| * Cu), by positivity, fun s y hs hsT => ?_⟩
  unfold gfun
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul (exp_le ρ T s hs hsT) ?_ (abs_nonneg _) (Real.exp_pos _).le
  calc _ ≤ |generator b σ u y| + |ρ * u y| := abs_sub _ _
    _ ≤ Cg + |ρ| * Cu := by
        rw [abs_mul]; gcongr
        · exact hCg y
        · exact hCu y

lemma Phi_bdd (b : State d → State d) (σ : State d → Matrix (Fin d) (Fin k) ℝ)
    (hb : Continuous b) (hσ : ∀ p q, Continuous (fun y => σ y p q))
    (u : State d → ℝ) (hu : ContDiff ℝ 2 u) (hcs : HasCompactSupport u) (ρ : ℝ) (T : ℝ≥0) :
    ∃ C, 0 ≤ C ∧ ∀ (Y : ℝ≥0 → Ω → State d) (a c : Ω → ℝ≥0) (A : Set Ω),
      (∀ ω, a ω ≤ c ω) → (∀ ω, c ω ≤ T) → ∀ ω, |A.indicator (Phi b σ u ρ Y a c) ω| ≤ C := by
  obtain ⟨Cf, hCf0, hCf⟩ := gfun_bdd b σ hb hσ u hu hcs ρ T
  obtain ⟨Cu, hCu0, hCu⟩ := bdd_of_cs hu.continuous subset_closure hcs
  refine ⟨2 * (Real.exp (|ρ| * T) * Cu) + Cf * T, by positivity, fun Y a c A hac hcT ω => ?_⟩
  by_cases hω : ω ∈ A
  · rw [Set.indicator_of_mem hω]
    unfold Phi
    have hle : (a ω : ℝ) ≤ c ω := by exact_mod_cast hac ω
    have hcT' : (c ω : ℝ) ≤ T := by exact_mod_cast hcT ω
    have h1 : ∀ x : ℝ≥0, x ≤ T → |Real.exp (-ρ * x) * u (Y x ω)| ≤ Real.exp (|ρ| * T) * Cu := by
      intro x hx
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (exp_le ρ T x x.2 (by exact_mod_cast hx)) (hCu _) (abs_nonneg _)
        (Real.exp_pos _).le
    have h2 : |∫ s in (a ω : ℝ)..(c ω : ℝ), gfun b σ u ρ s (Y s.toNNReal ω)| ≤ Cf * T := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (a ω : ℝ)) (b := (c ω : ℝ))
        (C := Cf) (f := fun s => gfun b σ u ρ s (Y s.toNNReal ω)) (fun s hs => by
          rw [Set.uIoc_of_le hle] at hs
          rw [Real.norm_eq_abs]
          exact hCf _ _ ((NNReal.coe_nonneg (a ω)).trans hs.1.le) (hs.2.trans hcT'))
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ hCf0)
      linarith [(a ω).2]
    have h3 := h1 (c ω) (hcT ω)
    have h4 := h1 (a ω) ((hac ω).trans (hcT ω))
    calc _ ≤ |Real.exp (-ρ * c ω) * u (Y (c ω) ω) - Real.exp (-ρ * a ω) * u (Y (a ω) ω)| +
          |∫ s in (a ω : ℝ)..(c ω : ℝ), gfun b σ u ρ s (Y s.toNNReal ω)| := abs_sub _ _
      _ ≤ (|Real.exp (-ρ * c ω) * u (Y (c ω) ω)| + |Real.exp (-ρ * a ω) * u (Y (a ω) ω)|) +
          Cf * T := add_le_add (abs_sub _ _) h2
      _ ≤ _ := by linarith
  · rw [Set.indicator_of_notMem hω, abs_zero]; positivity

lemma Phi_sm (hW : IsBrownianBasis P 𝔽 W)
    (hbσ : ∃ K : ℝ≥0, LipschitzWith K b ∧ ∀ p q, LipschitzWith K (fun y => σ y p q))
    (hY : SolvesFrom P 𝔽 W b σ τ ζ Y) (u : State d → ℝ) (hu : ContDiff ℝ 2 u) (ρ : ℝ)
    {a c : Ω → ℝ≥0} (ha : ST 𝔽 a) (hc : ST 𝔽 c) (hac : ∀ ω, a ω ≤ c ω)
    {A : Set Ω} (hA : MeasurableSet[ha.measurableSpace] A) (hτA : ∀ ω ∈ A, τ ω ≤ a ω) :
    StronglyMeasurable (A.indicator (Phi b σ u ρ Y a c)) := by
  have hAc : MeasurableSet[hc.measurableSpace] A := ms_mono ha hc hac hA
  have hτc : ∀ ω ∈ A, τ ω ≤ c ω := fun ω hω =>
    (hτA ω hω).trans (ENNReal.coe_le_coe.mpr (hac ω))
  have h1 := (sv_meas hW.2.1.1 hY.1 hY.2.1 hc hAc hτc u hu.continuous).mono
    (IsStoppingTime.measurableSpace_le hc)
  have h2 := (sv_meas hW.2.1.1 hY.1 hY.2.1 ha hA hτA u hu.continuous).mono
    (IsStoppingTime.measurableSpace_le ha)
  have h3 := int_meas hW.2.1.1 hY.1 hY.2.1 ha hA hτA (gfun b σ u ρ)
    (gfun_cont b σ (b_cont hbσ) (sig_cont hbσ) u hu ρ) (fun ω => (a ω : ℝ)) (fun ω => (c ω : ℝ))
    (meas_coe' ha) (meas_coe' hc) (fun ω => by exact_mod_cast hac ω) (fun ω _ => le_rfl)
  have he : ∀ {e : Ω → ℝ≥0}, ST 𝔽 e →
      StronglyMeasurable (fun ω => Real.exp (-ρ * e ω)) := fun he =>
    (Real.continuous_exp.measurable.comp ((meas_coe' he).const_mul (-ρ))).stronglyMeasurable
  have heq : A.indicator (Phi b σ u ρ Y a c) = fun ω =>
      Real.exp (-ρ * c ω) * A.indicator (fun ω => u (Y (c ω) ω)) ω -
      Real.exp (-ρ * a ω) * A.indicator (fun ω => u (Y (a ω) ω)) ω -
      A.indicator (fun ω => ∫ s in (a ω : ℝ)..(c ω : ℝ), gfun b σ u ρ s (Y s.toNNReal ω)) ω := by
    funext ω
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω, Phi]
    · simp [Set.indicator_of_notMem hω]
  rw [heq]
  exact (((he hc).mul h1).sub ((he ha).mul h2)).sub h3

end phi

end IG.Dynkin

namespace IG.Dynkin

section piece
variable {d k : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
variable {P : Measure Ω} {𝔽 : Filtration ℝ≥0 m} {W : ℝ≥0 → Ω → (Fin k → ℝ)}
  {b : State d → State d} {σ : State d → Matrix (Fin d) (Fin k) ℝ}
  {τ : Ω → ℝ≥0∞} {ζ : Ω → State d} {Y : ℝ≥0 → Ω → State d}
variable (hW : IsBrownianBasis P 𝔽 W)
  (hbσ : ∃ K : ℝ≥0, LipschitzWith K b ∧ ∀ p q, LipschitzWith K (fun y => σ y p q))
  (hY : SolvesFrom P 𝔽 W b σ τ ζ Y)
  {a c : Ω → ℝ≥0} (ha : ST 𝔽 a) (hc : ST 𝔽 c) (hac : ∀ ω, a ω ≤ c ω) (T : ℝ≥0)
  (hcT : ∀ ω, c ω ≤ T)
  {A : Set Ω} (hA : MeasurableSet[ha.measurableSpace] A) (hτA : ∀ ω ∈ A, τ ω ≤ a ω)
  (R Cs : ℝ) (hR : ∀ ω ∈ A, ∀ s : ℝ≥0, a ω ≤ s → s ≤ c ω → ‖Y s ω‖ ≤ R)
  (hCs : ∀ y : State d, ‖y‖ ≤ R → ∀ p q, |σ y p q| ≤ Cs)
  (u : State d → ℝ) (hu : ContDiff ℝ 2 u) (hcs : HasCompactSupport u) (ρ : ℝ)
include hW hbσ hY ha hc hac hcT hA hτA hR hCs hu hcs

lemma CR_sm : AEStronglyMeasurable (A.indicator (CR b τ ζ u ρ Y a c)) P := by
  have hAc : MeasurableSet[hc.measurableSpace] A := ms_mono ha hc hac hA
  have hτc : ∀ ω ∈ A, τ ω ≤ c ω := fun ω hω =>
    (hτA ω hω).trans (ENNReal.coe_le_coe.mpr (hac ω))
  set Ya' := A.indicator (fun ω => Y (a ω) ω)
  set Yc' := A.indicator (fun ω => Y (c ω) ω)
  have hYa : StronglyMeasurable Ya' := sv_vec hW.2.1.1 hY.1 hY.2.1 ha hA hτA
  have hYc : StronglyMeasurable Yc' := sv_vec hW.2.1.1 hY.1 hY.2.1 hc hAc hτc
  set x : Fin d → Ω → ℝ := fun p => A.indicator (dM b τ ζ Y a c p)
  have hx : ∀ p, AEStronglyMeasurable (x p) P := fun p =>
    (dM_memLp hW hbσ hY ha hc hac T hcT hA hτA R Cs hR hCs p).aestronglyMeasurable
  set D' : Fin d → Ω → ℝ := fun p ω => (Yc' ω - Ya' ω) p - x p ω
  have hD' : ∀ p, AEStronglyMeasurable (D' p) P := fun p =>
    ((PiLp.continuous_apply 2 _ p).comp_aestronglyMeasurable
      (hYc.sub hYa).aestronglyMeasurable).sub (hx p)
  have he : AEStronglyMeasurable (fun ω => Real.exp (-ρ * a ω)) P :=
    (Real.continuous_exp.measurable.comp ((meas_coe' ha).const_mul (-ρ))).aestronglyMeasurable
  have hH : ∀ p q, AEStronglyMeasurable (fun ω => H u p q (Ya' ω)) P := fun p q =>
    ((H_cont u hu p q).comp_stronglyMeasurable hYa).aestronglyMeasurable
  have hrem : AEStronglyMeasurable (fun ω => rem u (Ya' ω) (Yc' ω - Ya' ω)) P := by
    have h1 : Measurable Ya' := hYa.measurable
    have h2 : Measurable (fun ω => Yc' ω - Ya' ω) := (hYc.sub hYa).measurable
    exact ((rem_cont u hu).measurable.comp (h1.prodMk h2)).aestronglyMeasurable
  have heq : A.indicator (CR b τ ζ u ρ Y a c) = fun ω =>
      Real.exp (-ρ * a ω) * ((1 / 2) * ∑ p, ∑ q, H u p q (Ya' ω) *
        (D' p ω * D' q ω + D' p ω * x q ω + x p ω * D' q ω)) +
      Real.exp (-ρ * a ω) * rem u (Ya' ω) (Yc' ω - Ya' ω) := by
    funext ω
    by_cases hω : ω ∈ A
    · simp only [Ya', Yc', x, D', Set.indicator_of_mem hω, CR, dD, PiLp.sub_apply]
    · simp only [Set.indicator_of_notMem hω, D', x, Ya', Yc', sub_zero, rem_zero]
      simp
  rw [heq]
  refine (he.mul ?_).add (he.mul hrem)
  refine aestronglyMeasurable_const.mul ?_
  refine Finset.aestronglyMeasurable_fun_sum _ fun p _ => Finset.aestronglyMeasurable_fun_sum _ fun q _ => ?_
  exact (hH p q).mul ((((hD' p).mul (hD' q)).add ((hD' p).mul (hx q))).add ((hx p).mul (hD' q)))

lemma dD_eq (ω : Ω) (hω : ω ∈ A) (p : Fin d) :
    dD b τ ζ Y a c p ω = ∫ x in (a ω : ℝ)..(c ω : ℝ), b (Y x.toNNReal ω) p := by
  rw [← drift_diff (b_cont hbσ) hY.1 ω (a ω) (c ω) (hτA ω hω) (hac ω) p]
  simp only [dD, dM, mart]; ring

lemma dD_bound (Cb : ℝ) (hCb : ∀ y : State d, ‖y‖ ≤ R → ∀ p, |b y p| ≤ Cb) (h : ℝ)
    (hh : ∀ ω, (c ω : ℝ) - a ω ≤ h) (ω : Ω) (hω : ω ∈ A) (p : Fin d) :
    |dD b τ ζ Y a c p ω| ≤ Cb * h := by
  rw [dD_eq hW hbσ hY ha hc hac T hcT hA hτA R Cs hR hCs u hu hcs ω hω p]
  have hle : (a ω : ℝ) ≤ c ω := by exact_mod_cast hac ω
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (a ω : ℝ)) (b := (c ω : ℝ))
    (C := Cb) (f := fun x => b (Y x.toNNReal ω) p) (fun x hx => by
      rw [Set.uIoc_of_le hle] at hx
      have hx0 : (0 : ℝ) ≤ x := (NNReal.coe_nonneg (a ω)).trans hx.1.le
      rw [Real.norm_eq_abs]
      exact hCb _ (hR ω hω _
        (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hx0]; exact hx.1.le)
        (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hx0]; exact hx.2)) p)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] at this
  have hCb0 : 0 ≤ Cb := by
    have := hCb 0 (by
      have : (0 : ℝ) ≤ R := le_trans (norm_nonneg _) (hR ω hω (a ω) le_rfl (hac ω))
      simpa using this) p
    exact (abs_nonneg _).trans this
  exact this.trans (mul_le_mul_of_nonneg_left (hh ω) hCb0)

lemma CR_pw (ε δ K : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hK : 0 ≤ K)
    (htay : ∀ y v : State d, |rem u y v| ≤ ε * (∑ p, v p ^ 2) + K / δ ^ 2 * (∑ p, v p ^ 2) ^ 2)
    (h : ℝ) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hh : ∀ ω, (c ω : ℝ) - a ω ≤ h)
    (Cb : ℝ) (hCb0 : 0 ≤ Cb) (hCb : ∀ y : State d, ‖y‖ ≤ R → ∀ p, |b y p| ≤ Cb)
    (KH : ℝ) (hKH0 : 0 ≤ KH) (hKH : ∀ p q y, |H u p q y| ≤ KH) (ω : Ω) :
    |A.indicator (CR b τ ζ u ρ Y a c) ω| ≤
      (Real.exp (|ρ| * T) * KH * ((d : ℝ) ^ 2 * (Cb ^ 2 + Cb / ε) * h ^ 2 / 2) +
        Real.exp (|ρ| * T) * (ε * (2 * d * Cb ^ 2 * h ^ 2) +
          K / δ ^ 2 * (8 * d ^ 2 * Cb ^ 4 * h ^ 2))) +
      (Real.exp (|ρ| * T) * KH * (ε * Cb * d / 2) + Real.exp (|ρ| * T) * (ε * 2)) *
        ∑ p, (A.indicator (dM b τ ζ Y a c p) ω) ^ 2 +
      Real.exp (|ρ| * T) * (K / δ ^ 2 * (8 * d)) *
        ∑ p, (A.indicator (dM b τ ζ Y a c p) ω) ^ 4 := by
  by_cases hω : ω ∈ A
  · simp only [Set.indicator_of_mem hω]
    unfold CR
    have he : |Real.exp (-ρ * a ω)| ≤ Real.exp (|ρ| * T) := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact exp_le ρ T _ (a ω).2 (by exact_mod_cast (hac ω).trans (hcT ω))
    have hD := dD_bound hW hbσ hY ha hc hac T hcT hA hτA R Cs hR hCs u hu hcs Cb hCb h hh ω hω
    have h1 := cr_bound (Real.exp (|ρ| * T)) KH Cb ε h _ hε hKH0 hCb0 hh0 he
      (fun p q => H u p q (Y (a ω) ω)) (fun p q => hKH p q _)
      (fun p => dD b τ ζ Y a c p ω) (fun p => dM b τ ζ Y a c p ω) hD
    have hv : ∀ p, (Y (c ω) ω - Y (a ω) ω) p = dD b τ ζ Y a c p ω + dM b τ ζ Y a c p ω := by
      intro p; simp [dD]
    have hr := htay (Y (a ω) ω) (Y (c ω) ω - Y (a ω) ω)
    simp only [hv] at hr
    have h2 := rm_bound (Real.exp (|ρ| * T)) Cb ε K δ h _ _ hε hK hδ hCb0 hh0 hh1 he
      (fun p => dD b τ ζ Y a c p ω) (fun p => dM b τ ζ Y a c p ω) hD hr
    refine (abs_add_le _ _).trans ?_
    have e : ∀ S2 S4 : ℝ, Real.exp (|ρ| * T) * KH * ((d : ℝ) ^ 2 * (Cb ^ 2 + Cb / ε) * h ^ 2 / 2 +
        ε * Cb * d * S2 / 2) + Real.exp (|ρ| * T) * (ε * (2 * d * Cb ^ 2 * h ^ 2 + 2 * S2) +
        K / δ ^ 2 * (8 * d ^ 2 * Cb ^ 4 * h ^ 2 + 8 * d * S4)) =
        (Real.exp (|ρ| * T) * KH * ((d : ℝ) ^ 2 * (Cb ^ 2 + Cb / ε) * h ^ 2 / 2) +
        Real.exp (|ρ| * T) * (ε * (2 * d * Cb ^ 2 * h ^ 2) +
          K / δ ^ 2 * (8 * d ^ 2 * Cb ^ 4 * h ^ 2))) +
        (Real.exp (|ρ| * T) * KH * (ε * Cb * d / 2) + Real.exp (|ρ| * T) * (ε * 2)) * S2 +
        Real.exp (|ρ| * T) * (K / δ ^ 2 * (8 * d)) * S4 := fun S2 S4 => by ring
    rw [← e]
    exact add_le_add h1 h2
  · simp only [Set.indicator_of_notMem hω, abs_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      mul_zero, add_zero]
    positivity

lemma CR_int (ε δ K : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hK : 0 ≤ K)
    (htay : ∀ y v : State d, |rem u y v| ≤ ε * (∑ p, v p ^ 2) + K / δ ^ 2 * (∑ p, v p ^ 2) ^ 2)
    (t₀ hN : ℝ≥0) (hwin : ∀ ω, a ω = c ω ∨ (t₀ ≤ a ω ∧ c ω ≤ t₀ + hN))
    (hh1 : (hN : ℝ) ≤ 1) (hh : ∀ ω, (c ω : ℝ) - a ω ≤ hN)
    (Cb : ℝ) (hCb0 : 0 ≤ Cb) (hCb : ∀ y : State d, ‖y‖ ≤ R → ∀ p, |b y p| ≤ Cb)
    (KH : ℝ) (hKH0 : 0 ≤ KH) (hKH : ∀ p q y, |H u p q y| ≤ KH) :
    Integrable (A.indicator (CR b τ ζ u ρ Y a c)) P ∧
    ∫ ω, |A.indicator (CR b τ ζ u ρ Y a c) ω| ∂P ≤
      (Real.exp (|ρ| * T) * KH * ((d : ℝ) ^ 2 * (Cb ^ 2 + Cb / ε) * (hN : ℝ) ^ 2 / 2) +
        Real.exp (|ρ| * T) * (ε * (2 * d * Cb ^ 2 * (hN : ℝ) ^ 2) +
          K / δ ^ 2 * (8 * d ^ 2 * Cb ^ 4 * (hN : ℝ) ^ 2))) +
      (Real.exp (|ρ| * T) * KH * (ε * Cb * d / 2) + Real.exp (|ρ| * T) * (ε * 2)) *
        (d * (k * Cs ^ 2 * hN)) +
      Real.exp (|ρ| * T) * (K / δ ^ 2 * (8 * d)) * (d * (6 * k ^ 4 * Cs ^ 4 * (hN : ℝ) ^ 2)) := by
  have := hW.1
  set α₁ := Real.exp (|ρ| * T) * KH * ((d : ℝ) ^ 2 * (Cb ^ 2 + Cb / ε) * (hN : ℝ) ^ 2 / 2) +
        Real.exp (|ρ| * T) * (ε * (2 * d * Cb ^ 2 * (hN : ℝ) ^ 2) +
          K / δ ^ 2 * (8 * d ^ 2 * Cb ^ 4 * (hN : ℝ) ^ 2))
  set α₂ := Real.exp (|ρ| * T) * KH * (ε * Cb * d / 2) + Real.exp (|ρ| * T) * (ε * 2)
  set α₃ := Real.exp (|ρ| * T) * (K / δ ^ 2 * (8 * d))
  have hα₂ : 0 ≤ α₂ := by positivity
  have hα₃ : 0 ≤ α₃ := by positivity
  set x : Fin d → Ω → ℝ := fun p => A.indicator (dM b τ ζ Y a c p)
  have hx4 : ∀ p, MemLp (x p) 4 P := fun p =>
    dM_memLp hW hbσ hY ha hc hac T hcT hA hτA R Cs hR hCs p
  have hx2i : ∀ p, Integrable (fun ω => x p ω ^ 2) P := fun p =>
    ((hx4 p).mono_exponent (by norm_num)).integrable_sq
  have hx4i : ∀ p, Integrable (fun ω => x p ω ^ 4) P := fun p => memLp4_pow (hx4 p)
  set B : Ω → ℝ := fun ω => α₁ + α₂ * ∑ p, x p ω ^ 2 + α₃ * ∑ p, x p ω ^ 4
  have hS2 : Integrable (fun ω => ∑ p, x p ω ^ 2) P := integrable_finsetSum _ fun p _ => hx2i p
  have hS4 : Integrable (fun ω => ∑ p, x p ω ^ 4) P := integrable_finsetSum _ fun p _ => hx4i p
  have hB : Integrable B P := ((integrable_const α₁).add (hS2.const_mul α₂)).add (hS4.const_mul α₃)
  have hpw : ∀ ω, |A.indicator (CR b τ ζ u ρ Y a c) ω| ≤ B ω := fun ω =>
    CR_pw hW hbσ hY ha hc hac T hcT hA hτA R Cs hR hCs u hu hcs ρ ε δ K hε hδ hK htay hN
      hN.2 hh1 hh Cb hCb0 hCb KH hKH0 hKH ω
  have hint : Integrable (A.indicator (CR b τ ζ u ρ Y a c)) P :=
    Integrable.mono' hB (CR_sm hW hbσ hY ha hc hac T hcT hA hτA R Cs hR hCs u hu hcs ρ)
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hpw ω)
  refine ⟨hint, ?_⟩
  have hsq : ∀ p, ∫ ω, x p ω ^ 2 ∂P ≤ k * Cs ^ 2 * hN := fun p =>
    sq_bound hW hbσ hY ha hc hac T hcT hA hτA R Cs hR hCs hN hN.2 hh p
  have hqu : ∀ p, ∫ ω, x p ω ^ 4 ∂P ≤ 6 * (k : ℝ) ^ 4 * Cs ^ 4 * (hN : ℝ) ^ 2 := fun p =>
    fourth_bound hW hbσ hY ha hc hac hA hτA R Cs hR hCs t₀ hN hwin p
  calc ∫ ω, |A.indicator (CR b τ ζ u ρ Y a c) ω| ∂P ≤ ∫ ω, B ω ∂P :=
        integral_mono hint.abs hB hpw
    _ = α₁ + α₂ * ∑ p, ∫ ω, x p ω ^ 2 ∂P + α₃ * ∑ p, ∫ ω, x p ω ^ 4 ∂P := by
        simp only [B]
        have i1 : Integrable (fun ω => α₁ + α₂ * ∑ p, x p ω ^ 2) P :=
          (integrable_const α₁).add (hS2.const_mul α₂)
        have i2 : Integrable (fun ω => α₃ * ∑ p, x p ω ^ 4) P := hS4.const_mul α₃
        have i3 : Integrable (fun ω => α₂ * ∑ p, x p ω ^ 2) P := hS2.const_mul α₂
        rw [integral_add i1 i2, integral_add (integrable_const α₁) i3, integral_const_mul,
          integral_const_mul, integral_finsetSum _ fun p _ => hx2i p,
          integral_finsetSum _ fun p _ => hx4i p]
        simp
    _ ≤ α₁ + α₂ * (d * (k * Cs ^ 2 * hN)) +
          α₃ * (d * (6 * k ^ 4 * Cs ^ 4 * (hN : ℝ) ^ 2)) := by
        gcongr
        · calc ∑ p, ∫ ω, x p ω ^ 2 ∂P ≤ ∑ _p : Fin d, (k : ℝ) * Cs ^ 2 * hN :=
                Finset.sum_le_sum fun p _ => hsq p
            _ = _ := by simp
        · calc ∑ p, ∫ ω, x p ω ^ 4 ∂P ≤ ∑ _p : Fin d, 6 * (k : ℝ) ^ 4 * Cs ^ 4 * (hN : ℝ) ^ 2 :=
                Finset.sum_le_sum fun p _ => hqu p
            _ = _ := by simp

lemma piece_split (hCRi : Integrable (A.indicator (CR b τ ζ u ρ Y a c)) P) :
    Integrable (A.indicator (Lp b σ τ ζ u ρ Y a c)) P ∧
    ∫ ω, A.indicator (Phi b σ u ρ Y a c) ω ∂P =
      ∫ ω, A.indicator (Lp b σ τ ζ u ρ Y a c) ω ∂P +
        ∫ ω, A.indicator (CR b τ ζ u ρ Y a c) ω ∂P := by
  have := hW.1
  obtain ⟨CΦ, -, hCΦ⟩ := Phi_bdd (Ω := Ω) b σ (b_cont hbσ) (sig_cont hbσ) u hu hcs ρ T
  have hPhi : Integrable (A.indicator (Phi b σ u ρ Y a c)) P :=
    Integrable.of_bound (Phi_sm hW hbσ hY u hu ρ ha hc hac hA hτA).aestronglyMeasurable CΦ
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hCΦ Y a c A hac hcT ω)
  obtain ⟨hM1i, hM1⟩ := M1_zero hW hbσ hY ha hc hac T hcT hA hτA R Cs hR hCs u hu hcs ρ
  obtain ⟨hM2i, hM2⟩ := M2_zero hW hbσ hY ha hc hac T hcT hA hτA R Cs hR hCs u hu hcs ρ
  set F1 := A.indicator (fun ω => Real.exp (-ρ * a ω) *
      ∑ p, G u p (Y (a ω) ω) * dM b τ ζ Y a c p ω)
  set F2 := A.indicator (fun ω => Real.exp (-ρ * a ω) * ((1 / 2) * ∑ p, ∑ q,
      H u p q (Y (a ω) ω) * (dM b τ ζ Y a c p ω * dM b τ ζ Y a c q ω - Ia σ Y a c p q ω)))
  have heq : A.indicator (Phi b σ u ρ Y a c) = fun ω =>
      A.indicator (Lp b σ τ ζ u ρ Y a c) ω + F1 ω + F2 ω +
        A.indicator (CR b τ ζ u ρ Y a c) ω := by
    funext ω
    by_cases hω : ω ∈ A
    · simp only [F1, F2, Set.indicator_of_mem hω]
      exact decomp b σ τ ζ u ρ Y a c ω
    · simp [F1, F2, Set.indicator_of_notMem hω]
  have hLp : A.indicator (Lp b σ τ ζ u ρ Y a c) = fun ω =>
      A.indicator (Phi b σ u ρ Y a c) ω - F1 ω - F2 ω - A.indicator (CR b τ ζ u ρ Y a c) ω := by
    rw [heq]; funext ω; ring
  have hLpi : Integrable (A.indicator (Lp b σ τ ζ u ρ Y a c)) P := by
    rw [hLp]; exact ((hPhi.sub hM1i).sub hM2i).sub hCRi
  refine ⟨hLpi, ?_⟩
  have j1 : Integrable (fun ω => A.indicator (Lp b σ τ ζ u ρ Y a c) ω + F1 ω + F2 ω) P :=
    (hLpi.add hM1i).add hM2i
  have j2 : Integrable (fun ω => A.indicator (Lp b σ τ ζ u ρ Y a c) ω + F1 ω) P := hLpi.add hM1i
  rw [heq, integral_add j1 hCRi, integral_add j2 hM2i, integral_add hLpi hM1i, hM1, hM2]
  ring

end piece

end IG.Dynkin

namespace IG.Dynkin

lemma riemann_on (F : ℝ → ℝ → ℝ → ℝ) (a b : ℝ)
    (hF : ContinuousOn (fun x : ℝ × ℝ × ℝ => F x.1 x.2.1 x.2.2)
      (Set.Icc a b ×ˢ Set.Icc a b ×ˢ Set.Icc a b)) (η : ℝ) (hη : 0 < η) :
    ∃ δ > 0, ∀ (n : ℕ) (s : ℕ → ℝ), s 0 = a → s n = b → (∀ j < n, s j ≤ s (j + 1)) →
      (∀ j ≤ n, a ≤ s j ∧ s j ≤ b) → (∀ j < n, s (j + 1) - s j ≤ δ) →
      |(∑ j ∈ Finset.range n, ∫ x in s j..s (j + 1), F (s j) (s (j + 1)) x) -
        ∫ x in a..b, F x x x| ≤ η * (b - a) := by
  set K : Set (ℝ × ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc a b ×ˢ Set.Icc a b
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have huc := hK.uniformContinuousOn_of_continuous hF
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  refine ⟨δ / 2, by positivity, fun n s h0 hn hmono hab hstep => ?_⟩
  have hcF : ∀ y z : ℝ, y ∈ Set.Icc a b → z ∈ Set.Icc a b →
      ContinuousOn (fun x => F y z x) (Set.Icc a b) := fun y z hy hz =>
    hF.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
      (fun x hx => ⟨hy, hz, hx⟩)
  have hcD : ContinuousOn (fun x => F x x x) (Set.Icc a b) :=
    hF.comp (continuousOn_id.prodMk (continuousOn_id.prodMk continuousOn_id))
      (fun x hx => ⟨hx, hx, hx⟩)
  have hsub : ∀ j < n, Set.uIcc (s j) (s (j + 1)) ⊆ Set.Icc a b := fun j hj => by
    rw [Set.uIcc_of_le (hmono j hj)]
    exact Set.Icc_subset_Icc (hab j hj.le).1 (hab (j + 1) hj).2
  have hiD : ∀ j < n, IntervalIntegrable (fun x => F x x x) volume (s j) (s (j + 1)) :=
    fun j hj => (hcD.mono (hsub j hj)).intervalIntegrable
  have hiF : ∀ j < n, IntervalIntegrable (fun x => F (s j) (s (j + 1)) x) volume (s j) (s (j + 1)) :=
    fun j hj => ((hcF _ _ ⟨(hab j hj.le).1, (hab j hj.le).2⟩
      ⟨(hab (j + 1) hj).1, (hab (j + 1) hj).2⟩).mono (hsub j hj)).intervalIntegrable
  have hsplit : ∫ x in a..b, F x x x = ∑ j ∈ Finset.range n, ∫ x in s j..s (j + 1), F x x x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hiD, h0, hn]
  rw [hsplit, ← Finset.sum_sub_distrib]
  have hb : ∀ j ∈ Finset.range n, |(∫ x in s j..s (j + 1), F (s j) (s (j + 1)) x) -
      ∫ x in s j..s (j + 1), F x x x| ≤ η * (s (j + 1) - s j) := by
    intro j hj
    have hj := Finset.mem_range.mp hj
    rw [← intervalIntegral.integral_sub (hiF j hj) (hiD j hj)]
    have hle := hmono j hj
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s j) (b := s (j + 1))
      (C := η) (f := fun x => F (s j) (s (j + 1)) x - F x x x) (fun x hx => by
        rw [Set.uIoc_of_le hle] at hx
        have h1 := hab j hj.le
        have h2 := hab (j + 1) hj
        have hxK : (x, x, x) ∈ K := by
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only <;> linarith [hx.1, hx.2]
        have hsK : (s j, s (j + 1), x) ∈ K := by
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only <;> linarith [hx.1, hx.2]
        have hst := hstep j hj
        have hd : dist (s j, s (j + 1), x) (x, x, x) < δ := by
          rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
          simp only [sub_self, abs_zero]
          refine max_lt ?_ (max_lt ?_ ?_)
          · rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
          · rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
          · exact hδ
        have := hδ' _ hsK _ hxK hd
        rw [Real.dist_eq] at this
        rw [Real.norm_eq_abs]; exact this.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] at this
    exact this
  calc _ ≤ ∑ j ∈ Finset.range n, |(∫ x in s j..s (j + 1), F (s j) (s (j + 1)) x) -
        ∫ x in s j..s (j + 1), F x x x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range n, η * (s (j + 1) - s j) := Finset.sum_le_sum hb
    _ = η * (b - a) := by rw [← Finset.mul_sum, Finset.sum_range_sub s n, h0, hn]

section path
variable {d k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {τ : Ω → ℝ≥0∞} {ζ : Ω → State d}
  {Y : ℝ≥0 → Ω → State d}

noncomputable def Psi (b : State d → State d) (σ : State d → Matrix (Fin d) (Fin k) ℝ)
    (u : State d → ℝ) (ρ : ℝ) (y z x : ℝ) (Py Pz Px : State d) : ℝ :=
  Real.exp (-ρ * y) * (∑ p, G u p Py * b Px p +
      (1 / 2) * ∑ p, ∑ q, H u p q Py * ∑ r, σ Px p r * σ Px q r) +
    (-ρ * Real.exp (-ρ * x)) * u Pz

lemma Psi_cont (b : State d → State d) (σ : State d → Matrix (Fin d) (Fin k) ℝ)
    (hb : Continuous b) (hσ : ∀ p q, Continuous (fun y => σ y p q))
    (u : State d → ℝ) (hu : ContDiff ℝ 2 u) (ρ : ℝ) :
    Continuous (fun w : (ℝ × ℝ × ℝ) × (State d × State d × State d) =>
      Psi b σ u ρ w.1.1 w.1.2.1 w.1.2.2 w.2.1 w.2.2.1 w.2.2.2) := by
  unfold Psi
  have hy : Continuous (fun w : (ℝ × ℝ × ℝ) × (State d × State d × State d) => w.1.1) := by fun_prop
  have hx : Continuous (fun w : (ℝ × ℝ × ℝ) × (State d × State d × State d) => w.1.2.2) := by
    fun_prop
  have hPy : Continuous (fun w : (ℝ × ℝ × ℝ) × (State d × State d × State d) => w.2.1) := by
    fun_prop
  have hPz : Continuous (fun w : (ℝ × ℝ × ℝ) × (State d × State d × State d) => w.2.2.1) := by
    fun_prop
  have hPx : Continuous (fun w : (ℝ × ℝ × ℝ) × (State d × State d × State d) => w.2.2.2) := by
    fun_prop
  have hbp : ∀ p, Continuous (fun y => b y p) := fun p => (PiLp.continuous_apply 2 _ p).comp hb
  refine ((Real.continuous_exp.comp (continuous_const.mul hy)).mul
    ((continuous_finsetSum _ fun p _ => ((G_cont u hu p).comp hPy).mul ((hbp p).comp hPx)).add
      (continuous_const.mul (continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ =>
        ((H_cont u hu p q).comp hPy).mul (continuous_finsetSum _ fun r _ =>
          ((hσ p r).comp hPx).mul ((hσ q r).comp hPx)))))).add
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hx))).mul
      (hu.continuous.comp hPz))

lemma Psi_bdd (b : State d → State d) (σ : State d → Matrix (Fin d) (Fin k) ℝ)
    (hb : Continuous b) (hσ : ∀ p q, Continuous (fun y => σ y p q))
    (u : State d → ℝ) (hu : ContDiff ℝ 2 u) (ρ : ℝ) (T : ℝ≥0) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (y z x : ℝ) (Py Pz Px : State d), y ∈ Set.Icc 0 (T : ℝ) →
      z ∈ Set.Icc 0 (T : ℝ) → x ∈ Set.Icc 0 (T : ℝ) → ‖Py‖ ≤ R → ‖Pz‖ ≤ R → ‖Px‖ ≤ R →
      |Psi b σ u ρ y z x Py Pz Px| ≤ C := by
  set K : Set ((ℝ × ℝ × ℝ) × (State d × State d × State d)) :=
    (Set.Icc 0 (T : ℝ) ×ˢ Set.Icc 0 (T : ℝ) ×ˢ Set.Icc 0 (T : ℝ)) ×ˢ
      (Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R)
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod
    ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (Psi_cont b σ hb hσ u hu ρ).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun y z x Py Pz Px hy hz hx hPy hPz hPx => ?_⟩
  have hmem : ((y, z, x), (Py, Pz, Px)) ∈ K :=
    ⟨⟨hy, hz, hx⟩, ⟨by simpa using hPy, by simpa using hPz, by simpa using hPx⟩⟩
  exact (by simpa using hC _ hmem : |Psi b σ u ρ y z x Py Pz Px| ≤ C).trans (le_max_left _ _)

lemma Psi_diag (b : State d → State d) (σ : State d → Matrix (Fin d) (Fin k) ℝ)
    (u : State d → ℝ) (ρ x : ℝ) (P : State d) :
    Psi b σ u ρ x x x P P P = gfun b σ u ρ x P := by
  unfold Psi gfun
  rw [gen_eq]
  have : ∑ p, ∑ q, H u p q P * ∑ r, σ P p r * σ P q r =
      ∑ p, ∑ q, (∑ r, σ P p r * σ P q r) * H u p q P :=
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => mul_comm _ _
  rw [this]; ring

lemma path_contOn (hcont : ∀ ω, ContinuousOn (fun s => Y s ω) {s : ℝ≥0 | τ ω ≤ (s : ℝ≥0∞)})
    (ω : Ω) (a : ℝ≥0) (hτ : τ ω ≤ a) :
    ContinuousOn (fun x : ℝ => Y x.toNNReal ω) (Set.Ici (a : ℝ)) := by
  refine (hcont ω).comp continuous_real_toNNReal.continuousOn fun x hx => ?_
  show τ ω ≤ ((x.toNNReal : ℝ≥0) : ℝ≥0∞)
  refine hτ.trans (ENNReal.coe_le_coe.mpr ?_)
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ((NNReal.coe_nonneg a).trans hx)]; exact hx

lemma ii_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {x y : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume x y) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume x y := by
  have := IntervalIntegrable.sum s h
  rwa [show (∑ i ∈ s, f i) = fun t => ∑ i ∈ s, f i t from
    funext fun t => Finset.sum_apply t s f] at this

lemma Lp_eq (b : State d → State d) (σ : State d → Matrix (Fin d) (Fin k) ℝ)
    (hb : Continuous b) (hσ : ∀ p q, Continuous (fun y => σ y p q))
    (u : State d → ℝ) (ρ : ℝ)
    (hcont : ∀ ω, ContinuousOn (fun s => Y s ω) {s : ℝ≥0 | τ ω ≤ (s : ℝ≥0∞)})
    (ω : Ω) (a c : Ω → ℝ≥0) (hτ : τ ω ≤ a ω) (hac : a ω ≤ c ω) :
    Lp b σ τ ζ u ρ Y a c ω =
      (∫ x in (a ω : ℝ)..(c ω : ℝ),
        Psi b σ u ρ (a ω) (c ω) x (Y (a ω) ω) (Y (c ω) ω) (Y x.toNNReal ω)) -
      ∫ x in (a ω : ℝ)..(c ω : ℝ), gfun b σ u ρ x (Y x.toNNReal ω) := by
  have hle : (a ω : ℝ) ≤ c ω := by exact_mod_cast hac
  have hYc : ContinuousOn (fun x : ℝ => Y x.toNNReal ω) (Set.uIcc (a ω : ℝ) (c ω)) :=
    (path_contOn hcont ω (a ω) hτ).mono (by rw [Set.uIcc_of_le hle]; exact Set.Icc_subset_Ici_self)
  have hbp : ∀ p, Continuous (fun y => b y p) := fun p => (PiLp.continuous_apply 2 _ p).comp hb
  have iβ : ∀ p, IntervalIntegrable (fun x : ℝ => b (Y x.toNNReal ω) p) volume (a ω) (c ω) :=
    fun p => ((hbp p).comp_continuousOn hYc).intervalIntegrable
  have iγ : ∀ p q, IntervalIntegrable (fun x : ℝ =>
      ∑ r, σ (Y x.toNNReal ω) p r * σ (Y x.toNNReal ω) q r) volume (a ω) (c ω) := fun p q =>
    ((continuous_finsetSum _ fun r _ => (hσ p r).mul (hσ q r)).comp_continuousOn
      hYc).intervalIntegrable
  have iψ : IntervalIntegrable (fun x : ℝ => -ρ * Real.exp (-ρ * x)) volume (a ω) (c ω) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hψ : ∫ x in (a ω : ℝ)..(c ω : ℝ), -ρ * Real.exp (-ρ * x) =
      Real.exp (-ρ * c ω) - Real.exp (-ρ * a ω) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => Real.exp (-ρ * x))
      (fun x _ => ?_) iψ
    have := ((hasDerivAt_id x).const_mul (-ρ)).exp
    simpa [mul_comm] using this
  have iS1 : IntervalIntegrable (fun x : ℝ => ∑ p, G u p (Y (a ω) ω) * b (Y x.toNNReal ω) p)
      volume (a ω) (c ω) :=
    ii_sum _ fun p _ => (iβ p).const_mul _
  have iS2 : IntervalIntegrable (fun x : ℝ => ∑ p, ∑ q, H u p q (Y (a ω) ω) *
      ∑ r, σ (Y x.toNNReal ω) p r * σ (Y x.toNNReal ω) q r) volume (a ω) (c ω) :=
    ii_sum _ fun p _ => ii_sum _ fun q _ => (iγ p q).const_mul _
  have hP : ∫ x in (a ω : ℝ)..(c ω : ℝ),
      Psi b σ u ρ (a ω) (c ω) x (Y (a ω) ω) (Y (c ω) ω) (Y x.toNNReal ω) =
      Real.exp (-ρ * a ω) * (∑ p, G u p (Y (a ω) ω) *
        (∫ x in (a ω : ℝ)..(c ω : ℝ), b (Y x.toNNReal ω) p) +
        (1 / 2) * ∑ p, ∑ q, H u p q (Y (a ω) ω) * Ia σ Y a c p q ω) +
      (Real.exp (-ρ * c ω) - Real.exp (-ρ * a ω)) * u (Y (c ω) ω) := by
    unfold Psi
    rw [intervalIntegral.integral_add ((iS1.add (iS2.const_mul _)).const_mul _)
      (iψ.mul_const _), intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_add iS1 (iS2.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (fun p _ => (iβ p).const_mul _),
      intervalIntegral.integral_finsetSum (fun p _ =>
        ii_sum _ fun q _ => (iγ p q).const_mul _), hψ]
    congr 3
    · exact Finset.sum_congr rfl fun p _ => intervalIntegral.integral_const_mul _ _
    · congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [intervalIntegral.integral_finsetSum (fun q _ => (iγ p q).const_mul _)]
      exact Finset.sum_congr rfl fun q _ => intervalIntegral.integral_const_mul _ _
  rw [hP]
  unfold Lp
  have hD : ∀ p, dD b τ ζ Y a c p ω = ∫ x in (a ω : ℝ)..(c ω : ℝ), b (Y x.toNNReal ω) p := by
    intro p
    rw [← drift_diff hb hcont ω (a ω) (c ω) hτ hac p]
    simp only [dD, dM, mart]; ring
  simp only [hD]

lemma Lp_grid (b : State d → State d) (σ : State d → Matrix (Fin d) (Fin k) ℝ)
    (hb : Continuous b) (hσ : ∀ p q, Continuous (fun y => σ y p q))
    (u : State d → ℝ) (hu : ContDiff ℝ 2 u) (ρ : ℝ)
    (hcont : ∀ ω, ContinuousOn (fun s => Y s ω) {s : ℝ≥0 | τ ω ≤ (s : ℝ≥0∞)})
    (α β : Ω → ℝ≥0) (T : ℝ≥0) (hαβ : ∀ ω, α ω ≤ β ω) (hβT : ∀ ω, β ω ≤ T) (R C : ℝ)
    (hC : ∀ (y z x : ℝ) (Py Pz Px : State d), y ∈ Set.Icc 0 (T : ℝ) →
      z ∈ Set.Icc 0 (T : ℝ) → x ∈ Set.Icc 0 (T : ℝ) → ‖Py‖ ≤ R → ‖Pz‖ ≤ R → ‖Px‖ ≤ R →
      |Psi b σ u ρ y z x Py Pz Px| ≤ C)
    (ω : Ω) (hτ : τ ω ≤ α ω) (hRω : ∀ s : ℝ≥0, α ω ≤ s → s ≤ β ω → ‖Y s ω‖ ≤ R) :
    Tendsto (fun N : ℕ => ∑ j ∈ Finset.range (2 ^ N),
      Lp b σ τ ζ u ρ Y (sg N T α β j) (sg N T α β (j + 1)) ω) atTop (𝓝 0) ∧
    ∀ N : ℕ, |∑ j ∈ Finset.range (2 ^ N),
      Lp b σ τ ζ u ρ Y (sg N T α β j) (sg N T α β (j + 1)) ω| ≤ 2 * C * T := by
  set F : ℝ → ℝ → ℝ → ℝ := fun y z x =>
    Psi b σ u ρ y z x (Y y.toNNReal ω) (Y z.toNNReal ω) (Y x.toNNReal ω)
  have hαβ' : (α ω : ℝ) ≤ β ω := by exact_mod_cast hαβ ω
  have hβT' : (β ω : ℝ) ≤ T := by exact_mod_cast hβT ω
  have hpath := path_contOn hcont ω (α ω) hτ
  have hFc : ContinuousOn (fun x : ℝ × ℝ × ℝ => F x.1 x.2.1 x.2.2)
      (Set.Icc (α ω : ℝ) (β ω) ×ˢ Set.Icc (α ω : ℝ) (β ω) ×ˢ Set.Icc (α ω : ℝ) (β ω)) := by
    have hsub : ∀ (f : ℝ × ℝ × ℝ → ℝ), Continuous f → Set.MapsTo f
        (Set.Icc (α ω : ℝ) (β ω) ×ˢ Set.Icc (α ω : ℝ) (β ω) ×ˢ Set.Icc (α ω : ℝ) (β ω))
        (Set.Icc (α ω : ℝ) (β ω)) → ContinuousOn (fun x => Y (f x).toNNReal ω)
        (Set.Icc (α ω : ℝ) (β ω) ×ˢ Set.Icc (α ω : ℝ) (β ω) ×ˢ Set.Icc (α ω : ℝ) (β ω)) :=
      fun f hf hm => (hpath.mono Set.Icc_subset_Ici_self).comp hf.continuousOn hm
    have h1 := hsub (fun x => x.1) continuous_fst (fun x hx => hx.1)
    have h2 := hsub (fun x => x.2.1) (continuous_fst.comp continuous_snd) (fun x hx => hx.2.1)
    have h3 := hsub (fun x => x.2.2) (continuous_snd.comp continuous_snd) (fun x hx => hx.2.2)
    exact (Psi_cont b σ hb hσ u hu ρ).comp_continuousOn
      ((continuous_id.continuousOn).prodMk (h1.prodMk (h2.prodMk h3)))
  have hFb : ∀ y z x : ℝ, y ∈ Set.Icc (α ω : ℝ) (β ω) → z ∈ Set.Icc (α ω : ℝ) (β ω) →
      x ∈ Set.Icc (α ω : ℝ) (β ω) → |F y z x| ≤ C := by
    intro y z x hy hz hx
    have hR' : ∀ t ∈ Set.Icc (α ω : ℝ) (β ω), ‖Y t.toNNReal ω‖ ≤ R := fun t ht => by
      have ht0 : 0 ≤ t := (NNReal.coe_nonneg _).trans ht.1
      exact hRω _ (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht0]; exact ht.1)
        (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht0]; exact ht.2)
    have hI : ∀ t ∈ Set.Icc (α ω : ℝ) (β ω), t ∈ Set.Icc 0 (T : ℝ) := fun t ht =>
      ⟨(NNReal.coe_nonneg _).trans ht.1, ht.2.trans hβT'⟩
    exact hC _ _ _ _ _ _ (hI y hy) (hI z hz) (hI x hx) (hR' y hy) (hR' z hz) (hR' x hx)

  set S : ℕ → ℕ → ℝ := fun N j => (sg N T α β j ω : ℝ)
  have hS0 : ∀ N, S N 0 = α ω := fun N => by simp [S, sg_zero]
  have hSn : ∀ N, S N (2 ^ N) = β ω := fun N => by simp [S, sg_last N T α β hαβ hβT]
  have hSm : ∀ N j, S N j ≤ S N (j + 1) := fun N j => by
    simp only [S]; exact_mod_cast sg_mono N T α β (Nat.le_succ j) ω
  have hSI : ∀ N j, S N j ∈ Set.Icc (α ω : ℝ) (β ω) := fun N j =>
    ⟨by simp only [S]; exact_mod_cast sg_ge N T α β j ω,
     by simp only [S]; exact_mod_cast sg_le N T α β hαβ j ω⟩

  have hsum : ∀ N, ∑ j ∈ Finset.range (2 ^ N),
      Lp b σ τ ζ u ρ Y (sg N T α β j) (sg N T α β (j + 1)) ω =
      (∑ j ∈ Finset.range (2 ^ N), ∫ x in S N j..S N (j + 1), F (S N j) (S N (j + 1)) x) -
        ∫ x in (α ω : ℝ)..(β ω : ℝ), F x x x := by
    intro N
    have hg : ∀ j, IntervalIntegrable (fun x : ℝ => gfun b σ u ρ x (Y x.toNNReal ω)) volume
        (S N j) (S N (j + 1)) := fun j => by
      have hc : ContinuousOn (fun x : ℝ => gfun b σ u ρ x (Y x.toNNReal ω))
          (Set.uIcc (S N j) (S N (j + 1))) := by
        refine (gfun_cont b σ hb hσ u hu ρ).comp_continuousOn
          (continuousOn_id.prodMk (hpath.mono ?_))
        rw [Set.uIcc_of_le (hSm N j)]
        exact Set.Icc_subset_Ici_iff (hSm N j) |>.mpr (hSI N j).1
      exact hc.intervalIntegrable
    have hdiag : ∫ x in (α ω : ℝ)..(β ω : ℝ), F x x x =
        ∑ j ∈ Finset.range (2 ^ N), ∫ x in S N j..S N (j + 1),
          gfun b σ u ρ x (Y x.toNNReal ω) := by
      rw [intervalIntegral.sum_integral_adjacent_intervals (fun j _ => hg j), hS0, hSn]
      simp only [F, Psi_diag]
    rw [hdiag, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Lp_eq b σ hb hσ u ρ hcont ω _ _
      (hτ.trans (ENNReal.coe_le_coe.mpr (sg_ge N T α β j ω))) (sg_mono N T α β (Nat.le_succ j) ω)]
    simp only [F, S, Real.toNNReal_coe]
  constructor
  · rw [Metric.tendsto_atTop]
    intro η hη
    have hη' : 0 < η / (2 * (T + 1)) := by positivity
    obtain ⟨δ, hδ, hδ'⟩ := riemann_on F (α ω) (β ω) hFc _ hη'
    have ht : Tendsto (fun N : ℕ => (T : ℝ) * (1 / 2) ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (T : ℝ)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hδ))
    refine ⟨N₀, fun N hN => ?_⟩
    have hNδ : (T : ℝ) / 2 ^ N ≤ δ := by
      have := hN₀ N hN
      have e : (T : ℝ) / 2 ^ N = T * (1 / 2) ^ N := by rw [one_div_pow]; ring
      rw [e]; exact this.le
    rw [Real.dist_eq, sub_zero, hsum N]
    have := hδ' (2 ^ N) (S N) (hS0 N) (hSn N) (fun j _ => hSm N j) (fun j _ => hSI N j)
      (fun j _ => (sg_step N T α β j ω).trans hNδ)
    calc _ ≤ η / (2 * (T + 1)) * ((β ω : ℝ) - α ω) := this
      _ ≤ η / (2 * (T + 1)) * (T + 1) := by
          gcongr; linarith [NNReal.coe_nonneg (α ω)]
      _ = η / 2 := by field_simp
      _ < η := by linarith
  · intro N
    have hαI : (α ω : ℝ) ∈ Set.Icc (α ω : ℝ) (β ω) := ⟨le_rfl, hαβ'⟩
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hFb _ _ _ hαI hαI hαI)
    rw [hsum N]
    have hj : ∀ j ∈ Finset.range (2 ^ N),
        |∫ x in S N j..S N (j + 1), F (S N j) (S N (j + 1)) x| ≤ C * (S N (j + 1) - S N j) := by
      intro j _
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := S N j) (b := S N (j + 1))
        (C := C) (f := fun x => F (S N j) (S N (j + 1)) x) (fun x hx => by
          rw [Set.uIoc_of_le (hSm N j)] at hx
          rw [Real.norm_eq_abs]
          exact hFb _ _ _ (hSI N j) (hSI N (j + 1))
            ⟨(hSI N j).1.trans hx.1.le, hx.2.trans (hSI N (j + 1)).2⟩)
      rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hSm N j))] at this
    have hd : |∫ x in (α ω : ℝ)..(β ω : ℝ), F x x x| ≤ C * ((β ω : ℝ) - α ω) := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (α ω : ℝ)) (b := (β ω : ℝ))
        (C := C) (f := fun x => F x x x) (fun x hx => by
          rw [Set.uIoc_of_le hαβ'] at hx
          rw [Real.norm_eq_abs]
          exact hFb _ _ _ ⟨hx.1.le, hx.2⟩ ⟨hx.1.le, hx.2⟩ ⟨hx.1.le, hx.2⟩)
      rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hαβ')] at this
    have hs : ∑ j ∈ Finset.range (2 ^ N), C * (S N (j + 1) - S N j) = C * ((β ω : ℝ) - α ω) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (S N), hS0, hSn]
    calc _ ≤ |∑ j ∈ Finset.range (2 ^ N), ∫ x in S N j..S N (j + 1), F (S N j) (S N (j + 1)) x| +
          |∫ x in (α ω : ℝ)..(β ω : ℝ), F x x x| := abs_sub _ _
      _ ≤ C * ((β ω : ℝ) - α ω) + C * ((β ω : ℝ) - α ω) := by
          gcongr
          exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hj).trans hs.le)
      _ ≤ 2 * C * T := by nlinarith [NNReal.coe_nonneg (α ω)]

end path

end IG.Dynkin

namespace IG.Dynkin

section gridwin
variable {Ω : Type*} [MeasurableSpace Ω]

lemma tg_succ' (N : ℕ) (T : ℝ≥0) (j : ℕ) : tg N T (j + 1) = tg N T j + T / 2 ^ N := by
  apply NNReal.eq; push_cast; exact tg_succ N T j

lemma sg_win (N : ℕ) (T : ℝ≥0) (α β : Ω → ℝ≥0) (j : ℕ) (ω : Ω) :
    sg N T α β j ω = sg N T α β (j + 1) ω ∨
      (tg N T j ≤ sg N T α β j ω ∧ sg N T α β (j + 1) ω ≤ tg N T j + T / 2 ^ N) := by
  rw [← tg_succ']
  have hm : tg N T j ≤ tg N T (j + 1) := tg_mono N T (Nat.le_succ j)
  unfold sg
  by_cases h1 : tg N T (j + 1) < α ω
  · left
    rw [max_eq_left ((min_le_left _ _).trans (hm.trans h1.le)),
      max_eq_left ((min_le_left _ _).trans h1.le)]
  · by_cases h2 : β ω ≤ tg N T j
    · left
      rw [min_eq_right h2, min_eq_right (h2.trans hm)]
    · right
      push Not at h1 h2
      refine ⟨le_max_of_le_right (le_min le_rfl h2.le), max_le h1 (min_le_left _ _)⟩

end gridwin

section fam
variable {d : ℕ}

lemma H_bdd (u : State d → ℝ) (hu : ContDiff ℝ 2 u) (hcs : HasCompactSupport u) :
    ∃ KH, 0 ≤ KH ∧ ∀ p q y, |H u p q y| ≤ KH := by
  have h := fun pq : Fin d × Fin d => bdd_of_cs (H_cont u hu pq.1 pq.2) (H_supp u pq.1 pq.2) hcs
  choose C hC0 hC using h
  refine ⟨∑ pq, C pq, Finset.sum_nonneg fun pq _ => hC0 pq, fun p q y => ?_⟩
  exact (hC (p, q) y).trans (Finset.single_le_sum (f := C) (fun pq _ => hC0 pq)
    (Finset.mem_univ (p, q)))

end fam

section tele
variable {d k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {τ : Ω → ℝ≥0∞} {Y : ℝ≥0 → Ω → State d}

lemma Phi_tele (b : State d → State d) (σ : State d → Matrix (Fin d) (Fin k) ℝ)
    (hb : Continuous b) (hσ : ∀ p q, Continuous (fun y => σ y p q))
    (u : State d → ℝ) (hu : ContDiff ℝ 2 u) (ρ : ℝ)
    (hcont : ∀ ω, ContinuousOn (fun s => Y s ω) {s : ℝ≥0 | τ ω ≤ (s : ℝ≥0∞)})
    (α β : Ω → ℝ≥0) (T : ℝ≥0) (hαβ : ∀ ω, α ω ≤ β ω) (hβT : ∀ ω, β ω ≤ T) (N : ℕ)
    (ω : Ω) (hτ : τ ω ≤ α ω) :
    Phi b σ u ρ Y α β ω =
      ∑ j ∈ Finset.range (2 ^ N), Phi b σ u ρ Y (sg N T α β j) (sg N T α β (j + 1)) ω := by
  set S : ℕ → ℝ := fun j => (sg N T α β j ω : ℝ)
  have hpath := path_contOn hcont ω (α ω) hτ
  have hSm : ∀ j, S j ≤ S (j + 1) := fun j => by
    simp only [S]; exact_mod_cast sg_mono N T α β (Nat.le_succ j) ω
  have hSα : ∀ j, (α ω : ℝ) ≤ S j := fun j => by
    simp only [S]; exact_mod_cast sg_ge N T α β j ω
  have hg : ∀ j, IntervalIntegrable (fun x : ℝ => gfun b σ u ρ x (Y x.toNNReal ω)) volume
      (S j) (S (j + 1)) := fun j => by
    have hc : ContinuousOn (fun x : ℝ => gfun b σ u ρ x (Y x.toNNReal ω))
        (Set.uIcc (S j) (S (j + 1))) := by
      refine (gfun_cont b σ hb hσ u hu ρ).comp_continuousOn
        (continuousOn_id.prodMk (hpath.mono ?_))
      rw [Set.uIcc_of_le (hSm j)]
      exact Set.Icc_subset_Ici_iff (hSm j) |>.mpr (hSα j)
    exact hc.intervalIntegrable
  have hint := intervalIntegral.sum_integral_adjacent_intervals (fun j (_ : j < 2 ^ N) => hg j)
  have h0 : S 0 = α ω := by simp [S, sg_zero]
  have hn : S (2 ^ N) = β ω := by simp [S, sg_last N T α β hαβ hβT]
  rw [h0, hn] at hint
  unfold Phi
  rw [← hint, Finset.sum_sub_distrib]
  congr 1
  have := Finset.sum_range_sub (fun j => Real.exp (-ρ * (sg N T α β j ω : ℝ)) *
    u (Y (sg N T α β j ω) ω)) (2 ^ N)
  rw [this, sg_zero, sg_last N T α β hαβ hβT]

end tele

section bdd
variable {d k : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
variable {P : Measure Ω} {𝔽 : Filtration ℝ≥0 m} {W : ℝ≥0 → Ω → (Fin k → ℝ)}
  {b : State d → State d} {σ : State d → Matrix (Fin d) (Fin k) ℝ}
  {τ : Ω → ℝ≥0∞} {ζ : Ω → State d} {Y : ℝ≥0 → Ω → State d}
variable (hW : IsBrownianBasis P 𝔽 W)
  (hbσ : ∃ K : ℝ≥0, LipschitzWith K b ∧ ∀ p q, LipschitzWith K (fun y => σ y p q))
  (hY : SolvesFrom P 𝔽 W b σ τ ζ Y)
  (u : State d → ℝ) (hu : ContDiff ℝ 2 u) (hcs : HasCompactSupport u) (ρ : ℝ)
  {α β : Ω → ℝ≥0} (hα : ST 𝔽 α) (hβ : ST 𝔽 β) (hαβ : ∀ ω, α ω ≤ β ω) (T : ℝ≥0)
  (hβT : ∀ ω, β ω ≤ T)
  {A : Set Ω} (hA : MeasurableSet[hα.measurableSpace] A) (hτα : ∀ ω ∈ A, τ ω ≤ α ω)
  (R : ℝ) (hR : ∀ ω ∈ A, ∀ s : ℝ≥0, α ω ≤ s → s ≤ β ω → ‖Y s ω‖ ≤ R)
  (Cs : ℝ) (hCs : ∀ y : State d, ‖y‖ ≤ R → ∀ p q, |σ y p q| ≤ Cs)
include hW hbσ hY hu hcs hα hβ hαβ hβT hA hτα hR hCs

lemma bc_step (N : ℕ) (hN1 : (T : ℝ) / 2 ^ N ≤ 1) (ε δ K : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hK : 0 ≤ K)
    (htay : ∀ y v : State d, |rem u y v| ≤ ε * (∑ p, v p ^ 2) + K / δ ^ 2 * (∑ p, v p ^ 2) ^ 2)
    (Cb : ℝ) (hCb0 : 0 ≤ Cb) (hCb : ∀ y : State d, ‖y‖ ≤ R → ∀ p, |b y p| ≤ Cb)
    (KH : ℝ) (hKH0 : 0 ≤ KH) (hKH : ∀ p q y, |H u p q y| ≤ KH) :
    (∀ j, Integrable (A.indicator
      (Lp b σ τ ζ u ρ Y (sg N T α β j) (sg N T α β (j + 1)))) P) ∧
    |∫ ω, A.indicator (Phi b σ u ρ Y α β) ω ∂P -
      ∫ ω, ∑ j ∈ Finset.range (2 ^ N), A.indicator
        (Lp b σ τ ζ u ρ Y (sg N T α β j) (sg N T α β (j + 1))) ω ∂P| ≤
    2 ^ N * ((Real.exp (|ρ| * T) * KH * ((d : ℝ) ^ 2 * (Cb ^ 2 + Cb / ε) *
        ((T / 2 ^ N : ℝ≥0) : ℝ) ^ 2 / 2) +
        Real.exp (|ρ| * T) * (ε * (2 * d * Cb ^ 2 * ((T / 2 ^ N : ℝ≥0) : ℝ) ^ 2) +
          K / δ ^ 2 * (8 * d ^ 2 * Cb ^ 4 * ((T / 2 ^ N : ℝ≥0) : ℝ) ^ 2))) +
      (Real.exp (|ρ| * T) * KH * (ε * Cb * d / 2) + Real.exp (|ρ| * T) * (ε * 2)) *
        (d * (k * Cs ^ 2 * ((T / 2 ^ N : ℝ≥0) : ℝ))) +
      Real.exp (|ρ| * T) * (K / δ ^ 2 * (8 * d)) *
        (d * (6 * k ^ 4 * Cs ^ 4 * ((T / 2 ^ N : ℝ≥0) : ℝ) ^ 2))) := by
  have hP := hW.1
  set hN : ℝ≥0 := T / 2 ^ N
  have hNc : (hN : ℝ) = (T : ℝ) / 2 ^ N := by simp [hN]
  set s : ℕ → Ω → ℝ≥0 := fun j => sg N T α β j
  have hs : ∀ j, ST 𝔽 (s j) := fun j => sg_st N T α β hα hβ j
  have hsm : ∀ j ω, s j ω ≤ s (j + 1) ω := fun j ω => sg_mono N T α β (Nat.le_succ j) ω
  have hsT : ∀ j ω, s (j + 1) ω ≤ T := fun j ω => (sg_le N T α β hαβ _ ω).trans (hβT ω)
  have hAj : ∀ j, MeasurableSet[(hs j).measurableSpace] A := fun j =>
    ms_mono hα (hs j) (sg_ge N T α β j) hA
  have hτj : ∀ j, ∀ ω ∈ A, τ ω ≤ s j ω := fun j ω hω =>
    (hτα ω hω).trans (ENNReal.coe_le_coe.mpr (sg_ge N T α β j ω))
  have hRj : ∀ j, ∀ ω ∈ A, ∀ t : ℝ≥0, s j ω ≤ t → t ≤ s (j + 1) ω → ‖Y t ω‖ ≤ R :=
    fun j ω hω t h1 h2 => hR ω hω t ((sg_ge N T α β j ω).trans h1)
      (h2.trans (sg_le N T α β hαβ _ ω))
  have hstep : ∀ j ω, (s (j + 1) ω : ℝ) - s j ω ≤ hN := fun j ω => by
    rw [hNc]; exact sg_step N T α β j ω
  have hwin : ∀ j ω, s j ω = s (j + 1) ω ∨ (tg N T j ≤ s j ω ∧ s (j + 1) ω ≤ tg N T j + hN) :=
    fun j ω => sg_win N T α β j ω
  have hh1 : (hN : ℝ) ≤ 1 := by rw [hNc]; exact hN1

  have hCR : ∀ j, Integrable (A.indicator (CR b τ ζ u ρ Y (s j) (s (j + 1)))) P ∧ _ := fun j =>
    CR_int hW hbσ hY (hs j) (hs (j + 1)) (hsm j) T (hsT j) (hAj j) (hτj j) R Cs (hRj j) hCs u hu
      hcs ρ ε δ K hε hδ hK htay (tg N T j) hN (hwin j) hh1 (hstep j) Cb hCb0 hCb KH hKH0 hKH
  have hsplit : ∀ j, _ := fun j =>
    piece_split hW hbσ hY (hs j) (hs (j + 1)) (hsm j) T (hsT j) (hAj j) (hτj j) R Cs (hRj j) hCs
      u hu hcs ρ (hCR j).1
  refine ⟨fun j => (hsplit j).1, ?_⟩

  have htele : A.indicator (Phi b σ u ρ Y α β) = fun ω =>
      ∑ j ∈ Finset.range (2 ^ N), A.indicator (Phi b σ u ρ Y (s j) (s (j + 1))) ω := by
    funext ω
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω]
      exact Phi_tele b σ (b_cont hbσ) (sig_cont hbσ) u hu ρ hY.1 α β T hαβ hβT N ω (hτα ω hω)
    · simp [Set.indicator_of_notMem hω]
  obtain ⟨CΦ, -, hCΦ⟩ := Phi_bdd (Ω := Ω) b σ (b_cont hbσ) (sig_cont hbσ) u hu hcs ρ T
  have hPhi : ∀ j, Integrable (A.indicator (Phi b σ u ρ Y (s j) (s (j + 1)))) P := fun j =>
    Integrable.of_bound (Phi_sm hW hbσ hY u hu ρ (hs j) (hs (j + 1)) (hsm j) (hAj j)
      (hτj j)).aestronglyMeasurable CΦ
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hCΦ Y _ _ A (hsm j) (hsT j) ω)
  rw [htele, integral_finsetSum _ fun j _ => hPhi j,
    integral_finsetSum _ fun j _ => (hsplit j).1, ← Finset.sum_sub_distrib]
  simp only [fun j => (hsplit j).2, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => (abs_integral_le_integral_abs).trans (hCR j).2).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  exact le_rfl

lemma bc_aux : ∫ ω, A.indicator (Phi b σ u ρ Y α β) ω ∂P = 0 := by
  have hP := hW.1
  have hb := b_cont hbσ
  have hσc := sig_cont hbσ
  obtain ⟨Cb, hCb0, hCb'⟩ := bound_on_ball (fun p : Fin d => fun y => b y p)
    (fun p => (PiLp.continuous_apply 2 _ p).comp hb) R
  have hCb : ∀ y : State d, ‖y‖ ≤ R → ∀ p, |b y p| ≤ Cb := fun y hy p => hCb' p y hy
  obtain ⟨KH, hKH0, hKH⟩ := H_bdd u hu hcs
  obtain ⟨K, hK0, htay⟩ := taylor_coord u hu hcs
  obtain ⟨CΨ, hCΨ0, hCΨ⟩ := Psi_bdd b σ hb hσc u hu ρ T R
  set c := ∫ ω, A.indicator (Phi b σ u ρ Y α β) ω ∂P
  set G : ℕ → Ω → ℝ := fun N ω => ∑ j ∈ Finset.range (2 ^ N),
    A.indicator (Lp b σ τ ζ u ρ Y (sg N T α β j) (sg N T α β (j + 1))) ω
  set h : ℕ → ℝ := fun N => (T : ℝ) / 2 ^ N
  have hh0 : Tendsto h atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (T : ℝ)
    simp only [mul_zero] at this
    refine this.congr fun N => ?_
    simp only [h, one_div_pow]; ring
  have hN1 : ∀ᶠ N in atTop, (T : ℝ) / 2 ^ N ≤ 1 :=
    hh0.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hNc : ∀ N : ℕ, ((T / 2 ^ N : ℝ≥0) : ℝ) = h N := fun N => by simp [h]

  obtain ⟨δ₁, hδ₁, htay₁⟩ := htay 1 one_pos
  have hGlim : Tendsto (fun N => ∫ ω, G N ω ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := P) (F := G)
      (f := fun _ => (0 : ℝ)) (fun _ => 2 * CΨ * T)
      (hN1.mono fun N hN => (integrable_finsetSum _ fun j _ =>
        (bc_step hW hbσ hY u hu hcs ρ hα hβ hαβ T hβT hA hτα R hR Cs hCs N hN 1 δ₁ K one_pos hδ₁
          hK0 htay₁ Cb hCb0 hCb KH hKH0 hKH).1 j).aestronglyMeasurable)
      (Eventually.of_forall fun N => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        by_cases hω : ω ∈ A
        · simp only [G, Set.indicator_of_mem hω]
          exact (Lp_grid b σ hb hσc u hu ρ hY.1 α β T hαβ hβT R CΨ hCΨ ω (hτα ω hω)
            (hR ω hω)).2 N
        · simp only [G, Set.indicator_of_notMem hω, Finset.sum_const_zero, abs_zero]
          positivity)
      (integrable_const _)
      (Eventually.of_forall fun ω => by
        by_cases hω : ω ∈ A
        · simp only [G, Set.indicator_of_mem hω]
          exact (Lp_grid b σ hb hσc u hu ρ hY.1 α β T hαβ hβT R CΨ hCΨ ω (hτα ω hω)
            (hR ω hω)).1
        · simp only [G, Set.indicator_of_notMem hω, Finset.sum_const_zero]
          exact tendsto_const_nhds)
    simpa using this

  set M : ℝ := T * (Real.exp (|ρ| * T) * KH * (Cb * d / 2) + Real.exp (|ρ| * T) * 2) *
    (d * (k * Cs ^ 2))
  have hM0 : 0 ≤ M := by positivity
  have hcε : ∀ ε > 0, |c| ≤ ε * M := by
    intro ε hε
    obtain ⟨δ, hδ, htayε⟩ := htay ε hε
    set α₂ := Real.exp (|ρ| * T) * KH * (ε * Cb * d / 2) + Real.exp (|ρ| * T) * (ε * 2)
    set Q := Real.exp (|ρ| * T) * KH * ((d : ℝ) ^ 2 * (Cb ^ 2 + Cb / ε) / 2) +
        Real.exp (|ρ| * T) * (ε * (2 * d * Cb ^ 2) + K / δ ^ 2 * (8 * d ^ 2 * Cb ^ 4)) +
        Real.exp (|ρ| * T) * (K / δ ^ 2 * (8 * d)) * (d * (6 * k ^ 4 * Cs ^ 4))
    set g : ℕ → ℝ := fun N => T * (Q * h N + α₂ * (d * (k * Cs ^ 2))) + |∫ ω, G N ω ∂P|
    have hg : Tendsto g atTop (𝓝 (T * (Q * 0 + α₂ * (d * (k * Cs ^ 2))) + |(0 : ℝ)|)) :=
      ((tendsto_const_nhds.mul ((tendsto_const_nhds.mul hh0).add tendsto_const_nhds))).add
        hGlim.abs
    have hle : ∀ᶠ N in atTop, |c| ≤ g N := hN1.mono fun N hN => by
      have hst := (bc_step hW hbσ hY u hu hcs ρ hα hβ hαβ T hβT hA hτα R hR Cs hCs N hN ε δ K
        hε hδ hK0 htayε Cb hCb0 hCb KH hKH0 hKH).2
      rw [hNc N] at hst
      have e : (2 : ℝ) ^ N * ((Real.exp (|ρ| * T) * KH * ((d : ℝ) ^ 2 * (Cb ^ 2 + Cb / ε) *
          h N ^ 2 / 2) + Real.exp (|ρ| * T) * (ε * (2 * d * Cb ^ 2 * h N ^ 2) +
            K / δ ^ 2 * (8 * d ^ 2 * Cb ^ 4 * h N ^ 2))) +
          α₂ * (d * (k * Cs ^ 2 * h N)) +
          Real.exp (|ρ| * T) * (K / δ ^ 2 * (8 * d)) * (d * (6 * k ^ 4 * Cs ^ 4 * h N ^ 2))) =
          T * (Q * h N + α₂ * (d * (k * Cs ^ 2))) := by
        simp only [h, Q]; field_simp; ring
      rw [e] at hst
      calc |c| ≤ |c - ∫ ω, G N ω ∂P| + |∫ ω, G N ω ∂P| := by
            have := abs_sub_abs_le_abs_sub c (∫ ω, G N ω ∂P); linarith
        _ ≤ g N := by simp only [g]; linarith
    have := ge_of_tendsto hg hle
    have e2 : T * (Q * 0 + α₂ * (d * (k * Cs ^ 2))) + |(0 : ℝ)| = ε * M := by
      simp only [α₂, M]; ring
    linarith
  by_contra hc
  have hpos : 0 < |c| := abs_pos.mpr hc
  have := hcε (|c| / (2 * (M + 1))) (by positivity)
  have h2 : |c| / (2 * (M + 1)) * M < |c| := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

end bdd

end IG.Dynkin

namespace IG.Dynkin

section loc
variable {d k : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]

lemma restrict_stop (𝔽 : Filtration ℝ≥0 m) (a : Ω → ℝ≥0) (ha : ST 𝔽 a)
    (B : Set Ω) (hB : MeasurableSet[ha.measurableSpace] B) :
    IsStoppingTime 𝔽 (fun ω => ((by classical exact if ω ∈ B then (a ω : ℝ≥0∞) else ⊤ :
      ℝ≥0∞) : WithTop ℝ≥0)) := by
  classical
  intro i
  have h := hB.2 i
  convert h using 1
  ext ω
  by_cases hω : ω ∈ B
  · simp [hω]
  · simp only [hω, if_false, Set.mem_setOf_eq, Set.mem_inter_iff, false_and, iff_false]
    exact fun h => WithTop.coe_ne_top (top_le_iff.mp h)

lemma min_stop (𝔽 : Filtration ℝ≥0 m) (e : Ω → ℝ≥0∞)
    (he : IsStoppingTime 𝔽 (fun ω => (e ω : WithTop ℝ≥0))) (β : Ω → ℝ≥0) (hβ : ST 𝔽 β) :
    IsStoppingTime 𝔽 (fun ω => (((min (e ω) (β ω : ℝ≥0∞)).toNNReal : ℝ≥0) : WithTop ℝ≥0)) := by
  have h := he.min hβ
  convert h using 2 with ω
  have : min (e ω) (β ω : ℝ≥0∞) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
  exact ENNReal.coe_toNNReal this

lemma mem_closure_right {p : ℝ≥0 → State d} {x y : ℝ≥0} (hxy : x < y)
    (hp : ContinuousOn p (Set.Icc x y)) {F : Set (State d)}
    (hF : ∀ s, x < s → s < y → p s ∈ F) : p y ∈ closure F := by
  have h1 : ContinuousWithinAt p (Set.Ioo x y) y :=
    (hp y ⟨hxy.le, le_rfl⟩).mono Set.Ioo_subset_Icc_self
  refine h1.mem_closure ?_ (fun s hs => hF s hs.1 hs.2)
  rw [closure_Ioo hxy.ne]; exact ⟨hxy.le, le_rfl⟩

variable {P : Measure Ω} {𝔽 : Filtration ℝ≥0 m} {W : ℝ≥0 → Ω → (Fin k → ℝ)}
  {b : State d → State d} {σ : State d → Matrix (Fin d) (Fin k) ℝ}
  {τ : Ω → ℝ≥0∞} {ζ : Ω → State d} {Y : ℝ≥0 → Ω → State d}

theorem dynkin_loc (hW : IsBrownianBasis P 𝔽 W)
    (hbσ : ∃ K : ℝ≥0, LipschitzWith K b ∧ ∀ p q, LipschitzWith K (fun y => σ y p q))
    (hY : SolvesFrom P 𝔽 W b σ τ ζ Y)
    (u : State d → ℝ) (hu : ContDiff ℝ 2 u) (hcs : HasCompactSupport u) (ρ : ℝ)
    {α β : Ω → ℝ≥0} (hα : ST 𝔽 α) (hβ : ST 𝔽 β) (hαβ : ∀ ω, α ω ≤ β ω) (T : ℝ≥0)
    (hβT : ∀ ω, β ω ≤ T)
    {A : Set Ω} (hA : MeasurableSet[hα.measurableSpace] A) (hτα : ∀ ω ∈ A, τ ω ≤ α ω) :
    ∫ ω, A.indicator (Phi b σ u ρ Y α β) ω ∂P = 0 := by
  classical
  have hP : IsProbabilityMeasure P := hW.1
  have hrc := hW.2.1.1
  have hb := b_cont hbσ
  have hσc := sig_cont hbσ

  obtain ⟨aB, haB⟩ : ∃ aB : Ω → ℝ≥0∞,
      aB = fun ω => if ω ∈ A then (α ω : ℝ≥0∞) else ⊤ := ⟨_, rfl⟩
  have haB1 : ∀ ω ∈ A, aB ω = α ω := fun ω hω => by rw [haB]; simp [hω]
  have haB2 : ∀ ω ∉ A, aB ω = ⊤ := fun ω hω => by rw [haB]; simp [hω]
  have haBst : IsStoppingTime 𝔽 (fun ω => (aB ω : WithTop ℝ≥0)) := by
    rw [haB]; exact restrict_stop 𝔽 α hα A hA
  have hτaB : ∀ ω, τ ω ≤ aB ω := fun ω => by
    by_cases hω : ω ∈ A
    · rw [haB1 ω hω]; exact hτα ω hω
    · rw [haB2 ω hω]; exact le_top

  obtain ⟨e, he⟩ : ∃ e : ℕ → Ω → ℝ≥0∞,
      e = fun (n : ℕ) ω => exitAfter (fun s => Y s ω) (aB ω) (Metric.closedBall (0 : State d) (n : ℝ)) :=
    ⟨_, rfl⟩
  have hest : ∀ n, IsStoppingTime 𝔽 (fun ω => (e n ω : WithTop ℝ≥0)) := fun n => by
    rw [he]
    exact exitAfter_isStoppingTime 𝔽 hrc τ Y hY.1 hY.2.1 aB haBst hτaB _
      (Or.inr Metric.isClosed_closedBall)
  have he_ge : ∀ n ω, aB ω ≤ e n ω := fun n ω => by rw [he]; exact le_exitAfter _ _ _
  obtain ⟨bn, hbn⟩ : ∃ bn : ℕ → Ω → ℝ≥0,
      bn = fun n ω => (min (e n ω) (β ω : ℝ≥0∞)).toNNReal := ⟨_, rfl⟩
  have hbst : ∀ n, ST 𝔽 (bn n) := fun n => by rw [hbn]; exact min_stop 𝔽 (e n) (hest n) β hβ
  have hbn_coe : ∀ n ω, ((bn n ω : ℝ≥0) : ℝ≥0∞) = min (e n ω) (β ω) := fun n ω => by
    rw [hbn]
    exact ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))
  have hbn_le : ∀ n ω, bn n ω ≤ β ω := fun n ω => by
    have : ((bn n ω : ℝ≥0) : ℝ≥0∞) ≤ β ω := by rw [hbn_coe]; exact min_le_right _ _
    exact_mod_cast this
  have hae : ∀ n ω, (α ω : ℝ≥0∞) ≤ e n ω := fun n ω => by
    by_cases hω : ω ∈ A
    · rw [← haB1 ω hω]; exact he_ge n ω
    · exact le_top.trans (by rw [← haB2 ω hω]; exact he_ge n ω)
  have hbn_ge : ∀ n ω, α ω ≤ bn n ω := fun n ω => by
    have : (α ω : ℝ≥0∞) ≤ bn n ω := by
      rw [hbn_coe]; exact le_min (hae n ω) (by exact_mod_cast hαβ ω)
    exact_mod_cast this

  have hSm : StronglyMeasurable[hα.measurableSpace] (A.indicator (fun ω => Y (α ω) ω)) :=
    stoppedValue_stronglyMeasurable 𝔽 hrc τ Y hY.1 hY.2.1 α hα A hA hτα
  obtain ⟨An, hAn⟩ : ∃ An : ℕ → Set Ω,
      An = fun n : ℕ => A ∩ {ω | Y (α ω) ω ∈ Metric.closedBall (0 : State d) (n : ℝ)} := ⟨_, rfl⟩
  have hAnA : ∀ n, An n ⊆ A := fun n => by rw [hAn]; exact Set.inter_subset_left
  have hAnY : ∀ n, ∀ ω ∈ An n, Y (α ω) ω ∈ Metric.closedBall (0 : State d) n :=
    fun n ω hω => by rw [hAn] at hω; exact hω.2
  have hAnm : ∀ n, MeasurableSet[hα.measurableSpace] (An n) := fun n => by
    have h1 : MeasurableSet[hα.measurableSpace]
        (A ∩ (A.indicator (fun ω => Y (α ω) ω)) ⁻¹' (Metric.closedBall (0 : State d) n)) :=
      hA.inter (hSm.measurable Metric.isClosed_closedBall.measurableSet)
    convert h1 using 1
    rw [hAn]
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [Set.indicator_of_mem h1]⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [Set.indicator_of_mem h1] at h2⟩
  have hpc : ∀ ω ∈ A, ∀ y : ℝ≥0, ContinuousOn (fun s => Y s ω) (Set.Icc (α ω) y) :=
    fun ω hω y => (hY.1 ω).mono fun s hs => (hτα ω hω).trans (by exact_mod_cast hs.1)
  have hinB : ∀ n, ∀ ω ∈ An n, ∀ s : ℝ≥0, α ω ≤ s → s ≤ bn n ω → ‖Y s ω‖ ≤ n := by
    intro n ω hω s hs1 hs2
    have hωA := hAnA n hω
    rw [← mem_closedBall_zero_iff]
    have hint : ∀ s, α ω < s → s < bn n ω → Y s ω ∈ Metric.closedBall (0 : State d) n := by
      intro s h1 h2
      have h2' : (s : ℝ≥0∞) < e n ω := by
        have : (s : ℝ≥0∞) < bn n ω := by exact_mod_cast h2
        rw [hbn_coe] at this; exact lt_of_lt_of_le this (min_le_left _ _)
      rw [he] at h2'
      exact mem_of_lt_exitAfter (by rw [haB1 ω hωA]; exact_mod_cast h1) h2'
    rcases hs1.lt_or_eq with h1 | h1
    · rcases hs2.lt_or_eq with h2 | h2
      · exact hint s h1 h2
      · have h1' : α ω < bn n ω := h2 ▸ h1
        rw [h2]
        have := mem_closure_right h1' (hpc ω hωA _) hint
        rwa [Metric.isClosed_closedBall.closure_eq] at this
    · rw [← h1]; exact hAnY n ω hω

  have hzero : ∀ n : ℕ, ∫ ω, (An n).indicator (Phi b σ u ρ Y α (bn n)) ω ∂P = 0 := by
    intro n
    obtain ⟨Cs, _, hCs'⟩ := bound_on_ball (fun pq : Fin d × Fin k => fun y => σ y pq.1 pq.2)
      (fun pq => hσc pq.1 pq.2) (n : ℝ)
    exact bc_aux hW hbσ hY u hu hcs ρ hα (hbst n) (hbn_ge n) T
      (fun ω => (hbn_le n ω).trans (hβT ω)) (hAnm n) (fun ω hω => hτα ω (hAnA n hω))
      (n : ℝ) (hinB n) Cs (fun y hy p q => hCs' (p, q) y hy)

  obtain ⟨C, _, hC⟩ := Phi_bdd (Ω := Ω) b σ hb hσc u hu hcs ρ T
  have hlim : Tendsto (fun n : ℕ => ∫ ω, (An n).indicator (Phi b σ u ρ Y α (bn n)) ω ∂P)
      atTop (𝓝 (∫ ω, A.indicator (Phi b σ u ρ Y α β) ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (Phi_sm hW hbσ hY u hu ρ hα (hbst n) (hbn_ge n) (hAnm n)
        (fun ω hω => hτα ω (hAnA n hω))).aestronglyMeasurable)
      (integrable_const _)
      (fun n => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        exact hC Y α (bn n) (An n) (hbn_ge n) (fun ω => (hbn_le n ω).trans (hβT ω)) ω)
      (Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ A
    · obtain ⟨M, hM⟩ := (isCompact_Icc (a := α ω) (b := β ω)).exists_bound_of_continuousOn
        (hpc ω hω (β ω))
      obtain ⟨N, hN⟩ := exists_nat_gt M
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hMn : M < n := lt_of_lt_of_le hN (by exact_mod_cast hn)
      have hωn : ω ∈ An n := by
        rw [hAn]
        refine ⟨hω, ?_⟩
        simp only [Set.mem_setOf_eq, mem_closedBall_zero_iff]
        exact (hM _ ⟨le_rfl, hαβ ω⟩).trans hMn.le
      have hβe : (β ω : ℝ≥0∞) ≤ e n ω := by
        rw [he]
        refine le_iInf₂ fun s hs => ?_
        by_contra hlt
        push Not at hlt
        have hs1 : α ω ≤ s := by
          have := hs.1; rw [haB1 ω hω] at this; exact_mod_cast this.le
        have hs2 : s ≤ β ω := by exact_mod_cast hlt.le
        apply hs.2
        rw [mem_closedBall_zero_iff]
        exact (hM s ⟨hs1, hs2⟩).trans hMn.le
      have hbeq : bn n ω = β ω := by
        have : ((bn n ω : ℝ≥0) : ℝ≥0∞) = β ω := by rw [hbn_coe]; exact min_eq_right hβe
        exact_mod_cast this
      rw [Set.indicator_of_mem hω, Set.indicator_of_mem hωn]
      unfold Phi
      rw [hbeq]
    · refine tendsto_const_nhds.congr fun n => ?_
      rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (fun h => hω (hAnA n h))]
  simp only [hzero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

end loc

end IG.Dynkin

namespace IG

variable {d k : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
variable (P : Measure Ω) (𝔽 : Filtration ℝ≥0 m) (W : ℝ≥0 → Ω → (Fin k → ℝ))

theorem dynkin_C2c (hW : IsBrownianBasis P 𝔽 W)
    (b : State d → State d) (σ : State d → Matrix (Fin d) (Fin k) ℝ)
    (hbσ : ∃ K : ℝ≥0, LipschitzWith K b ∧ ∀ p q, LipschitzWith K (fun y => σ y p q))
    (τ : Ω → ℝ≥0∞) (ζ : Ω → State d) (Y : ℝ≥0 → Ω → State d)
    (hY : SolvesFrom P 𝔽 W b σ τ ζ Y)
    (u : State d → ℝ) (hu : ContDiff ℝ 2 u) (hcs : HasCompactSupport u) (ρ : ℝ)
    (α β : Ω → ℝ≥0)
    (hα : IsStoppingTime 𝔽 (fun ω => ((α ω : ℝ≥0) : WithTop ℝ≥0)))
    (hβ : IsStoppingTime 𝔽 (fun ω => ((β ω : ℝ≥0) : WithTop ℝ≥0)))
    (hαβ : ∀ ω, α ω ≤ β ω) (T : ℝ≥0) (hβT : ∀ ω, β ω ≤ T)
    (A : Set Ω) (hA : MeasurableSet[hα.measurableSpace] A)
    (hτα : ∀ ω ∈ A, τ ω ≤ α ω) :
    ∫ ω, A.indicator (fun ω =>
        Real.exp (-ρ * β ω) * u (Y (β ω) ω) - Real.exp (-ρ * α ω) * u (Y (α ω) ω)
        - ∫ s in (α ω : ℝ)..(β ω : ℝ), Real.exp (-ρ * s) *
            (generator b σ u (Y s.toNNReal ω) - ρ * u (Y s.toNNReal ω))) ω ∂P = 0 := by
  exact IG.Dynkin.dynkin_loc hW hbσ hY u hu hcs ρ hα hβ hαβ T hβT hA hτα

end IG
end


