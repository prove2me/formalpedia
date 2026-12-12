-- Prove2me | solution 1 for LIPAlgorithm.theorem_4_6
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T03:49:13.651344+00:00
-- url     : https://prove2.me/submissions/f45b133b-60f8-401e-97e8-5089cd76c4c7

import Definitions.hex_e7.hex_ab.Def_LIPAlgorithm_heatDelta
import Theorems.hex_16.hex_bd.Thm_RegevLWE_GaussConv_pointwise_bound
import Theorems.hex_05.hex_c1.Thm_KannanLattice_Pack_card_le_of_separated

open LIPAlgorithm MeasureTheory ProbabilityTheory Filter GaussianFourier
open RegevLWE.GaussConv (dual rho nu)
open RegevLWE.Hyperplane (discreteGaussian rhoLattice)
open scoped Topology NNReal ENNReal RealInnerProductSpace

private theorem discrete_and_full_dual {n : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L]
    [IsZLattice ℝ L] : ∃ _ : DiscreteTopology (dual L), IsZLattice ℝ (dual L) := by
  classical
  let : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let : Module.Free ℤ L := ZLattice.module_free ℝ L
  let b := Module.Free.chooseBasis ℤ L
  have : Finite (Module.Free.ChooseBasisIndex ℤ L) := Module.Finite.finite_basis b
  have hB : (innerₗ (E n)).Nondegenerate := by
    constructor <;> intro x hx <;> exact (inner_self_eq_zero (𝕜 := ℝ)).mp (hx x)
  have heq : dual L = Submodule.span ℤ (Set.range (LinearMap.BilinForm.dualBasis (innerₗ (E n)) hB
      (b.ofZLatticeBasis ℝ))) := by
    unfold dual
    rw (occs := .pos [1]) [← b.ofZLatticeBasis_span ℝ]
    exact LinearMap.BilinForm.dualSubmodule_span_of_basis _ hB _
  rw [heq]
  exact ⟨inferInstance, inferInstance⟩

private theorem summable_norm_pow_mul_rho {n : ℕ} (M : Submodule ℤ (E n)) [DiscreteTopology M]
    {s : ℝ} (hs : s ≠ 0) (k : ℕ) :
    Summable (fun x : M => ‖(x : E n)‖ ^ k * rho s (x : E n)) := by
  let a : ℝ := Real.pi / s ^ 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hEmb : Topology.IsClosedEmbedding (Subtype.val : M → E n) :=
    (show IsClosed (M : Set (E n)) from M.toAddSubgroup.isClosed_of_discrete).isClosedEmbedding_subtypeVal
  have ht : Tendsto (fun x : M => ‖(x : E n)‖) cofinite atTop :=
    tendsto_norm_comp_cofinite_atTop_of_isClosedEmbedding hEmb
  let r : ℝ := -(Module.finrank ℤ M : ℝ) - 1
  let q : ℝ := r - k
  have hsum := ZLattice.summable_norm_rpow M r (by dsimp [r]; linarith)
  have hgauss : (fun x : ℝ => Real.exp (-a * x ^ 2)) =O[atTop] (fun x : ℝ => x ^ q) := by
    have ho := (cexp_neg_quadratic_isLittleO_rpow_atTop (a := (-(a : ℂ)))
      (by simpa using neg_neg_of_pos ha) 0 q).isBigO.norm_left
    simpa only [Complex.neg_re, Complex.ofReal_re, mul_zero, zero_mul, add_zero, Complex.norm_exp,
      Complex.mul_re, Complex.neg_im, Complex.ofReal_im, ← Complex.ofReal_pow, mul_zero, sub_zero]
      using ho
  have heq (x : M) : rho s (x : E n) = Real.exp (-a * ‖(x : E n)‖ ^ 2) := by
    unfold rho a
    congr 1
    ring
  have htop : (fun x : ℝ => x ^ k * Real.exp (-a * x ^ 2)) =O[atTop] (fun x : ℝ => x ^ r) := by
    refine ((Asymptotics.isBigO_refl (fun x : ℝ => x ^ k) atTop).mul hgauss).congr'
      EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_natCast, ← Real.rpow_add hx]
    congr 1
    dsimp [q]; ring
  have hcomp : (fun x : M => ‖(x : E n)‖ ^ k * rho s (x : E n)) =O[cofinite]
      (fun x : M => ‖x‖ ^ r) := by
    simpa only [heq, Function.comp_def, Submodule.norm_coe] using htop.comp_tendsto ht
  exact summable_of_isBigO hsum hcomp

/-- The normalized Gaussian on the dual lattice has nonnegative mass and total mass one. -/
private theorem gauss_mass {n : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L]
    [IsZLattice ℝ L] {s : ℝ} (hs : s ≠ 0) :
    let p := discreteGaussian (dual L) s
    (∀ w, 0 ≤ p w) ∧ Summable p ∧ ∑' w, p w = 1 := by
  obtain ⟨instD, instL⟩ := discrete_and_full_dual L
  have hf : Summable (fun x : dual L => rho s (x : E n)) := by
    simpa using summable_norm_pow_mul_rho (dual L) hs 0
  have hpos : 0 < rhoLattice s (dual L) :=
    hf.tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  refine ⟨fun _ => div_nonneg (Real.exp_pos _).le hpos.le, hf.div_const _, ?_⟩
  simpa only [discreteGaussian, tsum_div_const, rhoLattice] using div_self hpos.ne'

private theorem minShell_finite {n : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L] :
    (minShell L).Finite := by
  have hclosed : IsClosed (L : Set (E n)) := L.toAddSubgroup.isClosed_of_discrete
  refine (Metric.finite_isBounded_inter_isClosed
    (show IsDiscrete (L : Set (E n)) from DiscreteTopology.isDiscrete)
    (Metric.isBounded_closedBall (x := (0 : E n)) (r := RegevLWE.SmoothingLB.lambda1 L))
    hclosed).subset ?_
  intro x hx
  exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2.2.le, hx.1⟩

private theorem indepSets_nonempty {n j : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : IsWellRounded L) (hj : j ≤ n) : (indepSets L j).Nonempty := by
  have hspan : Submodule.span ℝ (minShell L) = ⊤ := hL.trans IsZLattice.span_top
  have hr : Module.finrank ℝ (Submodule.span ℝ (minShell L)) = n := by
    rw [hspan, finrank_top, finrank_euclideanSpace_fin]
  obtain ⟨T, hTs, hTc, _, hTi⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ (minShell L)
  obtain ⟨B, hBT, hBc⟩ := Finset.exists_subset_card_eq ((hTc.trans hr).symm ▸ hj)
  exact ⟨B, (Finset.coe_subset.mpr hBT).trans hTs, hBc, hTi.mono (Finset.coe_subset.mpr hBT)⟩

private theorem points_finite {n j : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L] :
    ((pSum '' indepSets L j) : Set (E n)).Finite := by
  classical
  refine (Set.Finite.subset (Finset.finite_toSet (minShell_finite L).toFinset.powerset) ?_).image _
  intro B hB
  simp only [Finset.mem_coe, Finset.mem_powerset, ← Finset.coe_subset, Set.Finite.coe_toFinset]
  exact hB.1

private theorem points_in_lattice {n j : ℕ} (L : Submodule ℤ (E n)) :
    pSum '' indepSets L j ⊆ (L : Set (E n)) := by
  rintro p ⟨B, hB, rfl⟩
  exact L.sum_mem (fun x hx => (hB.1 hx).1)

private theorem points_norm_le {n j : ℕ} (L : Submodule ℤ (E n)) {p : E n}
    (hp : p ∈ pSum '' indepSets L j) : ‖p‖ ≤ j * RegevLWE.SmoothingLB.lambda1 L := by
  obtain ⟨B, hB, rfl⟩ := hp
  calc
    ‖pSum B‖ ≤ ∑ x ∈ B, ‖x‖ := norm_sum_le _ _
    _ = j * RegevLWE.SmoothingLB.lambda1 L := by
      rw [Finset.sum_congr rfl (fun x hx => (hB.1 hx).2.2)]
      simp [hB.2.1]

private theorem poly_norm_le {n j : ℕ} (L : Submodule ℤ (E n)) {p : E n}
    (hp : p ∈ polyP L j) : ‖p‖ ≤ j * RegevLWE.SmoothingLB.lambda1 L := by
  have h := convexHull_min (𝕜 := ℝ)
    (show pSum '' indepSets L j ⊆ Metric.closedBall (0 : E n) (j * RegevLWE.SmoothingLB.lambda1 L) from
      fun _ hx => by simpa [Metric.mem_closedBall, dist_zero_right] using points_norm_le L hx)
    (convex_closedBall (0 : E n) _)
  simpa only [Metric.mem_closedBall, dist_zero_right] using h hp

private theorem support_attains {n j : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L]
    (hne : (indepSets L j).Nonempty) (w : E n) :
    ∃ p ∈ polyP L j, supportH L j w = inner ℝ w p ∧
      ∀ q ∈ polyP L j, inner ℝ w q ≤ inner ℝ w p := by
  have hcompact : IsCompact (polyP L j) := (points_finite L).isCompact_convexHull ℝ
  have hne' : (polyP L j).Nonempty := (hne.image _).mono (subset_convexHull ℝ _)
  obtain ⟨p, hp, hmax⟩ := hcompact.exists_isMaxOn hne' (by fun_prop : ContinuousOn (fun q => inner ℝ w q) _)
  have hmax' : ∀ q ∈ polyP L j, inner ℝ w q ≤ inner ℝ w p := fun q hq => hmax hq
  refine ⟨p, hp, ?_, hmax'⟩
  exact IsGreatest.csSup_eq ⟨⟨p, hp, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact hmax' q hq⟩

private theorem support_lipschitz {n j : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L]
    (hne : (indepSets L j).Nonempty) (x y : E n) :
    |supportH L j x - supportH L j y| ≤ (j * RegevLWE.SmoothingLB.lambda1 L) * ‖x - y‖ := by
  have one_side (x y : E n) : supportH L j x - supportH L j y ≤
      (j * RegevLWE.SmoothingLB.lambda1 L) * ‖x - y‖ := by
    obtain ⟨p, hp, hxp, _⟩ := support_attains L hne x
    obtain ⟨q, _, hyq, hq⟩ := support_attains L hne y
    rw [hxp, hyq]
    calc
      inner ℝ x p - inner ℝ y q ≤ inner ℝ (x - y) p := by
        rw [inner_sub_left]
        exact sub_le_sub_left (hq p hp) _
      _ ≤ ‖x - y‖ * ‖p‖ := real_inner_le_norm _ _
      _ ≤ (j * RegevLWE.SmoothingLB.lambda1 L) * ‖x - y‖ := by
        rw [mul_comm _ ‖x - y‖]
        exact mul_le_mul_of_nonneg_left (poly_norm_le L hp) (norm_nonneg _)
  have hrev := one_side y x
  rw [norm_sub_rev y x] at hrev
  exact abs_le.mpr ⟨by linarith, one_side x y⟩

private theorem continuous_support {n j : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L]
    (hne : (indepSets L j).Nonempty) : Continuous (supportH L j) := by
  let K := j * RegevLWE.SmoothingLB.lambda1 L
  have hK : 0 ≤ K := by
    obtain ⟨B, hB⟩ := hne
    exact (norm_nonneg _).trans (points_norm_le L ⟨B, hB, rfl⟩)
  apply (show LipschitzWith ⟨K, hK⟩ (supportH L j) from ?_).continuous
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  change dist _ _ ≤ K * dist _ _
  simpa [Real.dist_eq, dist_eq_norm, K] using support_lipschitz L hne x y

private theorem support_midpoint {n j : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L]
    (hne : (indepSets L j).Nonempty) (x y : E n) :
    supportH L j ((1 / 2 : ℝ) • (x + y)) ≤ (supportH L j x + supportH L j y) / 2 := by
  obtain ⟨p, hp, he, _⟩ := support_attains L hne ((1 / 2 : ℝ) • (x + y))
  obtain ⟨q, _, hq, hmaxq⟩ := support_attains L hne x
  obtain ⟨r, _, hr, hmaxr⟩ := support_attains L hne y
  rw [he, hq, hr, real_inner_smul_left, inner_add_left]
  linarith [hmaxq p hp, hmaxr p hp]

private theorem norm_support_le {n j : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L]
    (hne : (indepSets L j).Nonempty) (x : E n) :
    ‖supportH L j x‖ ≤ j * RegevLWE.SmoothingLB.lambda1 L * ‖x‖ := by
  obtain ⟨p, hp, he, _⟩ := support_attains L hne x
  rw [he, Real.norm_eq_abs, mul_comm _ ‖x‖]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (poly_norm_le L hp) (norm_nonneg _))

private theorem lambda_le_norm {n : ℕ} (L : Submodule ℤ (E n)) {x : E n} (hx : x ∈ L)
    (hx₀ : x ≠ 0) : RegevLWE.SmoothingLB.lambda1 L ≤ ‖x‖ := by
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨v, _, _, rfl⟩; exact norm_nonneg v⟩
  · exact ⟨x, hx, hx₀, rfl⟩

private theorem lambda_pos {n : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : IsWellRounded L) (hn : 0 < n) : 0 < RegevLWE.SmoothingLB.lambda1 L := by
  obtain ⟨B, hB⟩ := indepSets_nonempty (j := 1) L hL hn
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hB.2.1]; omega : 0 < B.card)
  rw [← (hB.1 hx).2.2, norm_pos_iff]
  exact (hB.1 hx).2.1

private theorem support_homogeneous {n j : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L]
    (hne : (indepSets L j).Nonempty) {k : ℝ} (hk : 0 ≤ k) (x : E n) :
    supportH L j (k • x) = k * supportH L j x := by
  obtain ⟨p, hp, hxp, hmx⟩ := support_attains L hne x
  obtain ⟨q, hq, hxq, hmz⟩ := support_attains L hne (k • x)
  rw [hxq, hxp, real_inner_smul_left]
  exact le_antisymm (mul_le_mul_of_nonneg_left (hmx q hq) hk)
    (by simpa [real_inner_smul_left] using hmz p hp)

private theorem support_nonneg {n j : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L]
    (hne : (indepSets L j).Nonempty) (w : E n) : 0 ≤ supportH L j w := by
  classical
  obtain ⟨B, hB⟩ := hne
  have hneB : (indepSets L j).Nonempty := ⟨B, hB⟩
  let f : E n ≃ₗ[ℝ] E n := LinearEquiv.neg ℝ
  let B' := B.map f.toEmbedding
  have hc : (B' : Set (E n)) = f '' (B : Set (E n)) := by simp [B', Finset.coe_map]
  have hB' : B' ∈ indepSets L j := by
    refine ⟨?_, by simpa [B'] using hB.2.1, ?_⟩
    · rw [hc]
      rintro _ ⟨x, hx, rfl⟩
      have hx' := hB.1 hx
      change -x ∈ minShell L
      exact ⟨L.neg_mem hx'.1, by simpa using hx'.2.1, by simpa using hx'.2.2⟩
    · rw [hc]
      have hbi : LinearIndepOn ℝ id (B : Set (E n)) := hB.2.2
      exact LinearIndepOn.id_image (LinearIndepOn.map_injOn hbi f.toLinearMap f.injective.injOn)
  have hs : pSum B' = -(pSum B) := by
    rw [pSum, Finset.sum_map]
    change ∑ x ∈ B, -x = -(∑ x ∈ B, x)
    exact Finset.sum_neg_distrib (s := B) (id : E n → E n)
  obtain ⟨p, _, he, hmax⟩ := support_attains L hneB w
  rw [he]
  have hpB := hmax _ (subset_convexHull ℝ _ (Set.mem_image_of_mem pSum hB))
  have hpB' := hmax _ (subset_convexHull ℝ _ (Set.mem_image_of_mem pSum hB'))
  rw [hs, inner_neg_right] at hpB'
  linarith

private noncomputable def heatMeasure {n : ℕ} (a : ℝ) : Measure (E n) :=
  volume.withDensity (fun x => ENNReal.ofReal (nu a x))

private theorem continuous_nu {n : ℕ} (a : ℝ) : Continuous (nu (n := n) a) := by
  unfold nu rho
  fun_prop

private theorem nu_nonneg {n : ℕ} {a : ℝ} (ha : 0 < a) (x : E n) : 0 ≤ nu a x := by
  unfold nu rho
  positivity

private theorem heatMeasure_apply_integral {n : ℕ} {a : ℝ} (ha : 0 < a)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E n → F) :
    ∫ x, f x ∂(heatMeasure a) = ∫ x, nu a x • f x := by
  rw [heatMeasure, integral_withDensity_eq_integral_toReal_smul
    ((continuous_nu a).measurable.ennreal_ofReal) (by simp)]
  simp only [ENNReal.toReal_ofReal (nu_nonneg ha _)]

private theorem integral_nu {n : ℕ} {a : ℝ} (ha : 0 < a) :
    (∫ x : E n, nu a x) = 1 := by
  have heq (x : E n) : nu a x = Real.exp (-(Real.pi / a ^ 2) * ‖x‖ ^ 2) / a ^ n := by
    unfold nu rho
    congr 2
    ring
  simp_rw [heq, integral_div, integral_rexp_neg_mul_sq_norm (by positivity : 0 < Real.pi / a ^ 2),
    finrank_euclideanSpace_fin]
  rw [show Real.pi / (Real.pi / a ^ 2) = a ^ 2 by field_simp]
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
  have h2 : ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = n := by push_cast; ring
  rw [h2, Real.rpow_natCast, div_self (by positivity)]

private theorem heatMeasure_isProbabilityMeasure {n : ℕ} {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (heatMeasure (n := n) a) := by
  constructor
  rw [heatMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_nu (n := n) ha, ENNReal.ofReal_one]
  · apply Integrable.of_integral_ne_zero
    rw [integral_nu (n := n) ha]
    norm_num
  · exact ae_of_all _ (nu_nonneg ha)

private theorem heatMeasure_eq_map_stdGaussian {n : ℕ} {a : ℝ} (ha : 0 < a) :
    heatMeasure (n := n) a = (stdGaussian (E n)).map (fun x => (a / Real.sqrt (2 * Real.pi)) • x) := by
  let := heatMeasure_isProbabilityMeasure (n := n) ha
  apply Measure.ext_of_charFun
  ext w
  rw [charFun_map_smul, charFun_stdGaussian, charFun_apply, heatMeasure_apply_integral ha]
  have hπ := Real.pi_pos
  have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have heq (x : E n) : nu a x • Complex.exp ((inner ℝ x w : ℂ) * Complex.I) =
      Complex.exp (-(↑(Real.pi / a ^ 2) : ℂ) * ‖x‖ ^ 2 + Complex.I * (inner ℝ w x : ℂ)) / (a : ℂ) ^ n := by
    simp only [nu, rho, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_mul, Complex.exp_add]
    rw [mul_comm (↑(inner ℝ x w)) Complex.I, div_mul_eq_mul_div]
    have hq : -(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2 / (a : ℂ) ^ 2 =
        -((Real.pi : ℂ) / (a : ℂ) ^ 2) * (‖x‖ : ℂ) ^ 2 := by ring
    rw [hq, real_inner_comm x w]
  simp_rw [heq, integral_div]
  have hb : 0 < (↑(Real.pi / a ^ 2) : ℂ).re := Complex.ofReal_re _ ▸ (by positivity)
  rw [integral_cexp_neg_mul_sq_norm_add hb, finrank_euclideanSpace_fin]
  have hπa : (↑Real.pi : ℂ) / ↑(Real.pi / a ^ 2) = ↑(a ^ 2) := by
    norm_cast
    field_simp
  rw [hπa]
  have hc' : ((n : ℂ) / 2) = (↑((n : ℝ) / 2) : ℂ) := by push_cast; rfl
  rw [hc', ← Complex.ofReal_cpow (by positivity)]
  have hpow : (a ^ (2 : ℕ)) ^ ((n : ℝ) / 2) = a ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    rw [show ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = n by push_cast; ring, Real.rpow_natCast]
  simp only [hpow, Complex.ofReal_pow, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity :
    0 < a / Real.sqrt (2 * Real.pi))]
  rw [mul_comm ((a : ℂ) ^ n), mul_div_cancel_right₀ _ (pow_ne_zero _ (by exact_mod_cast ha.ne'))]
  congr 1
  push_cast
  have hsqc : (↑(Real.sqrt (2 * Real.pi)) : ℂ) ^ 2 = 2 * (Real.pi : ℂ) := by exact_mod_cast hsq
  rw [Complex.I_sq, mul_pow, div_pow, hsqc]
  field_simp
  ring

private theorem heatMean_eq_stdGaussian {n j : ℕ} (L : Submodule ℤ (E n)) (w : E n)
    {a : ℝ} (ha : 0 < a) [DiscreteTopology L] (hne : (indepSets L j).Nonempty) :
    heatMean L j w a = ∫ x, supportH L j (w + (a / Real.sqrt (2 * Real.pi)) • x)
      ∂(stdGaussian (E n)) := by
  have hm := heatMeasure_apply_integral ha (fun x => supportH L j (w + x))
  simp only [smul_eq_mul, mul_comm (nu a _)] at hm
  rw [heatMean, ← hm, heatMeasure_eq_map_stdGaussian ha, integral_map (by fun_prop)]
  exact ((continuous_support L hne).comp (continuous_const.add continuous_id)).aestronglyMeasurable

private theorem integrable_support_stdGaussian {n j : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L]
    (hne : (indepSets L j).Nonempty) (w : E n) (a : ℝ) :
    Integrable (fun x => supportH L j (w + a • x)) (stdGaussian (E n)) := by
  have hi : Integrable (fun x : E n => ‖x‖) (stdGaussian (E n)) := IsGaussian.integrable_id.norm
  let K := (j : ℝ) * RegevLWE.SmoothingLB.lambda1 L
  have hK : 0 ≤ K := by
    obtain ⟨B, hB⟩ := hne
    exact (norm_nonneg _).trans (points_norm_le L ⟨B, hB, rfl⟩)
  have hb : Integrable (fun x : E n => K * (‖w‖ + |a| * ‖x‖)) (stdGaussian (E n)) :=
    ((integrable_const _).add (hi.const_mul _)).const_mul _
  refine hb.mono' ?_ (ae_of_all _ fun x => ?_)
  · exact ((continuous_support L hne).comp (by fun_prop)).aestronglyMeasurable
  · exact (norm_support_le L hne (w + a • x)).trans (mul_le_mul_of_nonneg_left
      (by simpa [norm_smul, Real.norm_eq_abs] using norm_add_le w (a • x)) hK)

private theorem stdGaussian_inner_centered {n : ℕ} (p : E n) :
    (∫ x, inner ℝ x p ∂(stdGaussian (E n))) = 0 := by
  simpa [real_inner_comm _ p] using integral_strongDual_stdGaussian (innerSL ℝ p)

private theorem support_le_heatMean {n j : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L]
    (hne : (indepSets L j).Nonempty) (w : E n) {a : ℝ} (ha : 0 < a) :
    supportH L j w ≤ heatMean L j w a := by
  rw [heatMean_eq_stdGaussian L w ha hne]
  let z := a / Real.sqrt (2 * Real.pi)
  obtain ⟨p, hp, he, _⟩ := support_attains L hne w
  have hi : Integrable (fun x : E n => inner ℝ x p) (stdGaussian (E n)) := by
    simpa [real_inner_comm _ p] using (innerSL ℝ p).integrable_comp IsGaussian.integrable_id
  have hi' : Integrable (fun x : E n => inner ℝ w p + z * inner ℝ x p) (stdGaussian (E n)) :=
    (integrable_const _).add (hi.const_mul _)
  have he' : (∫ x : E n, inner ℝ w p + z * inner ℝ x p ∂(stdGaussian (E n))) = inner ℝ w p := by
    simp [integral_add (integrable_const _) (hi.const_mul z), integral_const_mul,
      stdGaussian_inner_centered p]
  rw [he, ← he']
  refine integral_mono hi' (integrable_support_stdGaussian L hne w z) fun x => ?_
  obtain ⟨q, _, hq, hmax⟩ := support_attains L hne (w + z • x)
  change _ ≤ supportH L j (w + z • x)
  rw [hq, ← real_inner_smul_left, ← inner_add_left]
  exact hmax p hp

private theorem heatMean_half_le {n j : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L]
    (hne : (indepSets L j).Nonempty) (w : E n) {a : ℝ} (ha : 0 < a) :
    heatMean L j w (a / 2) ≤ (supportH L j w + heatMean L j w a) / 2 := by
  rw [heatMean_eq_stdGaussian L w (by positivity : 0 < a / 2) hne,
    heatMean_eq_stdGaussian L w ha hne]
  let z := a / Real.sqrt (2 * Real.pi)
  let zh := (a / 2) / Real.sqrt (2 * Real.pi)
  have hi := integrable_support_stdGaussian L hne w z
  have hi' : Integrable (fun x : E n => (supportH L j w + supportH L j (w + z • x)) / 2)
      (stdGaussian (E n)) := ((integrable_const _).add hi).div_const _
  have heq : (∫ x, (supportH L j w + supportH L j (w + z • x)) / 2 ∂(stdGaussian (E n))) =
      (supportH L j w + ∫ x, supportH L j (w + z • x) ∂(stdGaussian (E n))) / 2 := by
    rw [integral_div, integral_add (integrable_const _) hi]
    simp
  rw [← heq]
  refine integral_mono (integrable_support_stdGaussian L hne w zh) hi' fun x => ?_
  have hv : w + zh • x = (1 / 2 : ℝ) • (w + (w + z • x)) := by
    dsimp [zh, z]
    module
  change supportH L j (w + zh • x) ≤ _
  rw [hv]
  exact support_midpoint L hne _ _

private theorem heatDelta_nonnegative {n j : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L]
    (hne : (indepSets L j).Nonempty) (w : E n) {a : ℝ} (ha : 0 < a) :
    0 ≤ heatDelta L j a w := by
  unfold heatDelta
  linarith [support_le_heatMean L hne w ha, heatMean_half_le L hne w ha]

private theorem ambiguous_two_vertices {n j : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L]
    (hne : (indepSets L j).Nonempty) (w : E n) (hamb : Ambiguous L j w) :
    ∃ p ∈ faceF L j w, ∃ q ∈ faceF L j w, p ≠ q ∧ p ∈ L ∧ q ∈ L := by
  have hP : IsCompact (polyP L j) := (points_finite L).isCompact_convexHull ℝ
  have hex : IsExposed ℝ (polyP L j) (faceF L j w) := fun _ => ⟨innerSL ℝ w, rfl⟩
  obtain ⟨p₀, hp₀, _, hmax⟩ := support_attains L hne w
  have hFne : (faceF L j w).Nonempty := ⟨p₀, hp₀, hmax⟩
  have hF : IsCompact (faceF L j w) :=
    hP.of_isClosed_subset (hex.isClosed hP.isClosed) hex.subset
  have hFconv : Convex ℝ (faceF L j w) := hex.convex (convex_convexHull ℝ _)
  obtain ⟨p, hp⟩ := hF.extremePoints_nonempty hFne
  have hneq : ∃ q ∈ (faceF L j w).extremePoints ℝ, q ≠ p := by
    by_contra! h
    have hext : (faceF L j w).extremePoints ℝ = {p} := Set.eq_singleton_iff_unique_mem.mpr ⟨hp, h⟩
    have hface : faceF L j w = {p} := by
      rw [← closure_convexHull_extremePoints hF hFconv, hext, convexHull_singleton, closure_singleton]
    exact hamb ⟨p, hex.isExtreme.extremePoints_subset_extremePoints hp, hface⟩
  obtain ⟨q, hq, hpq⟩ := hneq
  exact ⟨p, hp.1, q, hq.1, hpq.symm,
    points_in_lattice L (extremePoints_convexHull_subset (hex.isExtreme.extremePoints_subset_extremePoints hp)),
    points_in_lattice L (extremePoints_convexHull_subset (hex.isExtreme.extremePoints_subset_extremePoints hq))⟩

private noncomputable def normalAbsMean : ℝ := ∫ x : ℝ, |x| ∂(gaussianReal 0 1)

private theorem normalAbsMean_pos : 0 < normalAbsMean := by
  rw [normalAbsMean, integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  have heq (x : ℝ) : gaussianPDFReal 0 1 x • |x| =
      (Real.sqrt (2 * Real.pi))⁻¹ * (|x| * Real.exp (-(2⁻¹ : ℝ) * x ^ 2)) := by
    simp [gaussianPDFReal, smul_eq_mul]
    ring_nf
  have hi : Integrable (fun x : ℝ => gaussianPDFReal 0 1 x • |x|) := by
    simp_rw [heq]
    apply Integrable.const_mul
    simpa only [abs_mul, abs_of_pos (Real.exp_pos _)] using
      (integrable_mul_exp_neg_mul_sq (by norm_num : 0 < (2⁻¹ : ℝ))).abs
  refine integral_pos_of_integrable_nonneg_nonzero (x := (1 : ℝ)) ?_ hi ?_ ?_
  · simp_rw [heq]; fun_prop
  · intro x; exact mul_nonneg (gaussianPDFReal_nonneg _ _ _) (abs_nonneg _)
  · exact (mul_pos (gaussianPDFReal_pos _ _ _ (by norm_num)) (by norm_num)).ne'

private theorem stdGaussian_abs_inner {n : ℕ} (p : E n) :
    (∫ x, |inner ℝ x p| ∂(stdGaussian (E n))) = ‖p‖ * normalAbsMean := by
  let f := innerSL ℝ p
  have hpush : (stdGaussian (E n)).map f = (gaussianReal 0 1).map (‖p‖ * ·) := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, gaussianReal_map_const_mul]
    simp only [f, innerSL_apply_norm, mul_zero]
    congr 1
    apply NNReal.eq
    simp [Real.toNNReal_of_nonneg]
  have hf : AEMeasurable f (stdGaussian (E n)) := f.continuous.aemeasurable
  rw [show (fun x : E n => |inner ℝ x p|) = fun x => |f x| by ext x; simp [f, real_inner_comm x p],
    ← integral_map hf (by fun_prop : AEStronglyMeasurable abs _), hpush,
    integral_map (by fun_prop) (by fun_prop : AEStronglyMeasurable abs _)]
  simp [abs_mul, abs_norm, integral_const_mul, normalAbsMean]

private theorem integrable_stdGaussian_inner {n : ℕ} (p : E n) :
    Integrable (fun x : E n => inner ℝ x p) (stdGaussian (E n)) := by
  simpa [real_inner_comm _ p] using (innerSL ℝ p).integrable_comp IsGaussian.integrable_id

private theorem ambiguous_heat_lower {n j : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L]
    (hne : (indepSets L j).Nonempty) (w : E n) {t : ℝ} (ht : 0 < t) (hamb : Ambiguous L j w) :
    (normalAbsMean / (4 * Real.sqrt (2 * Real.pi))) * t * RegevLWE.SmoothingLB.lambda1 L ≤
      heatDelta L j t w := by
  obtain ⟨p, hp, q, hq, hpq, hLp, hLq⟩ := ambiguous_two_vertices L hne w hamb
  let z := t / Real.sqrt (2 * Real.pi)
  have hz : 0 < z := by dsimp [z]; positivity
  let μ := stdGaussian (E n)
  have hfun (v : E n) (hv : v ∈ faceF L j w) (x : E n) :
      supportH L j w + z * inner ℝ x v ≤ supportH L j (w + z • x) := by
    obtain ⟨u, hu, he, hmax⟩ := support_attains L hne w
    have hwv : supportH L j w = inner ℝ w v := he.trans ((hmax v hv.1).antisymm (hv.2 u hu)).symm
    obtain ⟨r, _, hr, hmr⟩ := support_attains L hne (w + z • x)
    rw [hwv, hr, ← real_inner_smul_left, ← inner_add_left]
    exact hmr v hv.1
  let f := fun x : E n => supportH L j w + z *
    ((inner ℝ x p + inner ℝ x q + |inner ℝ x (p - q)|) / 2)
  have hpoint (x : E n) : f x ≤ supportH L j (w + z • x) := by
    rw [show f x = supportH L j w + z * max (inner ℝ x p) (inner ℝ x q) by
      dsimp only [f]
      rw [inner_sub_right]
      congr 2
      rcases le_total (inner ℝ x p) (inner ℝ x q) with h | h
      · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring]
    rcases le_total (inner ℝ x p) (inner ℝ x q) with h | h
    · rw [max_eq_right h]; exact hfun q hq x
    · rw [max_eq_left h]; exact hfun p hp x
  have hpInt := integrable_stdGaussian_inner p
  have hqInt := integrable_stdGaussian_inner q
  have hdInt : Integrable (fun x : E n => |inner ℝ x (p - q)|) μ :=
    (integrable_stdGaussian_inner (p - q)).abs
  have hfInt : Integrable f μ :=
    (integrable_const _).add ((((hpInt.add hqInt).add hdInt).div_const _).const_mul _)
  have hint := integral_mono hfInt (integrable_support_stdGaussian L hne w z) hpoint
  have hval : (∫ x, f x ∂μ) = supportH L j w + z * (‖p - q‖ * normalAbsMean / 2) := by
    simp only [f, μ]
    have hi₁ : Integrable (fun x : E n => inner ℝ x p + inner ℝ x q) μ := hpInt.add hqInt
    have hi₂ : Integrable (fun x : E n => (inner ℝ x p + inner ℝ x q + |inner ℝ x (p - q)|) / 2) μ :=
      (hi₁.add hdInt).div_const _
    rw [integral_add (integrable_const _) (hi₂.const_mul z),
      integral_const_mul, integral_div, integral_add hi₁ hdInt,
      integral_add hpInt hqInt, stdGaussian_inner_centered, stdGaussian_inner_centered,
      stdGaussian_abs_inner]
    simp
  rw [hval, ← heatMean_eq_stdGaussian L w ht hne] at hint
  have hlambda := lambda_le_norm L (L.sub_mem hLp hLq) (sub_ne_zero.mpr hpq)
  have hbound := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlambda normalAbsMean_pos.le) hz.le
  unfold heatDelta
  have hhalf := heatMean_half_le L hne w ht
  have hid : normalAbsMean / (4 * Real.sqrt (2 * Real.pi)) * t * RegevLWE.SmoothingLB.lambda1 L =
      z * (RegevLWE.SmoothingLB.lambda1 L * normalAbsMean) / 4 := by dsimp [z]; ring
  rw [hid]
  linarith

private theorem dual_dual {n : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L]
    [IsZLattice ℝ L] : dual (dual L) = L := by
  classical
  let : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let : Module.Free ℤ L := ZLattice.module_free ℝ L
  let b := Module.Free.chooseBasis ℤ L
  have : Finite (Module.Free.ChooseBasisIndex ℤ L) := Module.Finite.finite_basis b
  have hB : (innerₗ (E n)).Nondegenerate := by
    constructor <;> intro x hx <;> exact (inner_self_eq_zero (𝕜 := ℝ)).mp (hx x)
  have hsym : LinearMap.BilinForm.IsSymm (innerₗ (E n)) := ⟨fun x y => real_inner_comm y x⟩
  unfold dual
  rw [← b.ofZLatticeBasis_span ℝ, LinearMap.BilinForm.dualSubmodule_dualSubmodule_of_basis _ hB hsym]

private theorem integral_stdGaussian_norm_sq (n : ℕ) :
    (∫ x : E n, ‖x‖ ^ 2 ∂(stdGaussian (E n))) = n := by
  let b := stdOrthonormalBasis ℝ (E n)
  let μ := stdGaussian (E n)
  have hi (i : Fin (Module.finrank ℝ (E n))) :
      Integrable (fun x : E n => (inner ℝ (b i) x) ^ 2) μ := by
    have h := (IsGaussian.memLp_dual μ (innerSL ℝ (b i)) 2 (by simp)).integrable_norm_pow' (p := 2)
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hfun (x : E n) : ‖x‖ ^ 2 = ∑ i, inner ℝ (b i) x ^ 2 := (b.sum_sq_inner_right x).symm
  simp_rw [hfun]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have hv (i : Fin (Module.finrank ℝ (E n))) :
      (∫ x : E n, inner ℝ (b i) x ^ 2 ∂μ) = 1 := by
    let f := innerSL ℝ (b i)
    have he := variance_dual_stdGaussian (E := E n) f
    rw [variance_eq_integral f.continuous.aemeasurable, integral_strongDual_stdGaussian,
      innerSL_apply_norm, b.norm_eq_one, one_pow] at he
    simpa [f, μ] using he
  simp [μ, hv]

private theorem integral_stdGaussian_norm_le (n : ℕ) (hn : 0 < n) :
    (∫ x : E n, ‖x‖ ∂(stdGaussian (E n))) ≤ Real.sqrt n := by
  let μ := stdGaussian (E n)
  let k := Real.sqrt (n : ℝ)
  have hk : 0 < k := by positivity
  have hsq : k ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  have hi : Integrable (fun x : E n => ‖x‖) μ := IsGaussian.integrable_id.norm
  have hsqInt : Integrable (fun x : E n => ‖x‖ ^ 2) μ :=
    Integrable.of_integral_ne_zero (by rw [show μ = stdGaussian (E n) by rfl, integral_stdGaussian_norm_sq]; positivity)
  have hbound := integral_mono (hi.const_mul (2 * k)) (hsqInt.add (integrable_const (k ^ 2)))
    (fun x : E n => show 2 * k * ‖x‖ ≤ ‖x‖ ^ 2 + k ^ 2 by nlinarith [sq_nonneg (‖x‖ - k)])
  simp only [Pi.add_apply] at hbound
  rw [integral_const_mul, integral_add hsqInt (integrable_const _), integral_const, smul_eq_mul,
    show μ.real Set.univ = 1 by simp [μ], one_mul, show μ = stdGaussian (E n) by rfl, integral_stdGaussian_norm_sq, ← hsq] at hbound
  have h := (mul_le_mul_iff_right₀ (show 0 < 2 * k by positivity)).mp
    (show (2 * k) * (∫ x : E n, ‖x‖ ∂μ) ≤ (2 * k) * k by linarith)
  exact h

private theorem heat_support_integrable {n j : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L]
    (hne : (indepSets L j).Nonempty) (w : E n) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x => supportH L j (w + x) * nu a x) := by
  have hm : Integrable (fun x => supportH L j (w + x)) (heatMeasure a) := by
    rw [heatMeasure_eq_map_stdGaussian ha, integrable_map_measure]
    · exact integrable_support_stdGaussian L hne w _
    · exact ((continuous_support L hne).comp (continuous_const.add continuous_id)).aestronglyMeasurable
    · fun_prop
  rw [heatMeasure, integrable_withDensity_iff_integrable_smul' ((continuous_nu a).measurable.ennreal_ofReal) (by simp)] at hm
  simpa only [ENNReal.toReal_ofReal (nu_nonneg ha _), smul_eq_mul, mul_comm (nu a _)] using hm

private theorem norm_heatMean_le {n j : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L]
    (hne : (indepSets L j).Nonempty) (hn : 0 < n) (w : E n) {a : ℝ} (ha : 0 < a) :
    ‖heatMean L j w a‖ ≤ j * RegevLWE.SmoothingLB.lambda1 L * (‖w‖ + a * Real.sqrt n) := by
  rw [heatMean_eq_stdGaussian L w ha hne]
  let μ := stdGaussian (E n)
  let z := a / Real.sqrt (2 * Real.pi)
  let K := j * RegevLWE.SmoothingLB.lambda1 L
  have hK : 0 ≤ K := by
    obtain ⟨B, hB⟩ := hne
    exact (norm_nonneg _).trans (points_norm_le L ⟨B, hB, rfl⟩)
  have hz : 0 ≤ z := by positivity
  have hza : z ≤ a := by
    have h1 : 1 ≤ Real.sqrt (2 * Real.pi) := (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ 2 * Real.pi)).mpr
      (by linarith [Real.pi_gt_three])
    exact div_le_self ha.le h1
  have hi : Integrable (fun x : E n => ‖x‖) μ := IsGaussian.integrable_id.norm
  calc
    _ ≤ ∫ x : E n, ‖supportH L j (w + z • x)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : E n, K * (‖w‖ + a * ‖x‖) ∂μ := by
      refine integral_mono (integrable_support_stdGaussian L hne w z).norm
        (((integrable_const _).add (hi.const_mul _)).const_mul _) fun x => ?_
      exact (norm_support_le L hne _).trans (mul_le_mul_of_nonneg_left (by
        calc
          ‖w + z • x‖ ≤ ‖w‖ + ‖z • x‖ := norm_add_le _ _
          _ ≤ ‖w‖ + a * ‖x‖ := by
            rw [norm_smul, Real.norm_of_nonneg hz]
            gcongr) hK)
    _ = K * (‖w‖ + a * ∫ x : E n, ‖x‖ ∂μ) := by
      rw [integral_const_mul, integral_add (integrable_const _) (hi.const_mul _), integral_const_mul]
      simp [μ]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left (integral_stdGaussian_norm_le n hn) ha.le) _) hK

private theorem summable_mass_mul_heatMean {n j : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L]
    [IsZLattice ℝ L] (hne : (indepSets L j).Nonempty) (hn : 0 < n) {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    Summable (fun w : dual L => discreteGaussian (dual L) s w * heatMean L j (w : E n) a) := by
  obtain ⟨instD, instL⟩ := discrete_and_full_dual L
  obtain ⟨hp, hpsum, _⟩ := gauss_mass L hs.ne'
  have hr : Summable (fun w : dual L => discreteGaussian (dual L) s w * ‖(w : E n)‖) := by
    simpa only [pow_one, discreteGaussian, mul_comm ‖(_ : E n)‖, div_mul_eq_mul_div] using
      ((summable_norm_pow_mul_rho (dual L) hs.ne' 1).div_const (rhoLattice s (dual L)))
  let K := j * RegevLWE.SmoothingLB.lambda1 L
  have hh : Summable (fun w : dual L => K * (discreteGaussian (dual L) s w * ‖(w : E n)‖ +
      (discreteGaussian (dual L) s w) * (a * Real.sqrt n))) :=
    (hr.add (hpsum.mul_right _)).mul_left _
  exact hh.of_norm_bounded fun w => by
    rw [norm_mul, Real.norm_of_nonneg (hp w)]
    calc
      _ ≤ discreteGaussian (dual L) s w * (K * (‖(w : E n)‖ + a * Real.sqrt n)) :=
        mul_le_mul_of_nonneg_left (norm_heatMean_le L hne hn w ha) (hp w)
      _ = _ := by ring

private theorem gaussExp_amb_eq_sum {n : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L]
    [IsZLattice ℝ L] {s : ℝ} (hs : 0 < s) :
    gaussExp L s (fun w => (ambCount L w : ℝ)) =
      ∑ j ∈ Finset.Icc 1 n, gaussProb L s {w | Ambiguous L j (w : E n)} := by
  classical
  obtain ⟨hp, hsum, _⟩ := gauss_mass L hs.ne'
  let p := discreteGaussian (dual L) s
  let f := fun j : ℕ => ({w : dual L | Ambiguous L j (w : E n)} : Set (dual L)).indicator p
  have hsum' (j : ℕ) : Summable (f j) := by
    refine Summable.of_nonneg_of_le (fun w => ?_) (fun w => ?_) hsum <;>
      by_cases h : Ambiguous L j (w : E n) <;> simp [f, h, p, hp]
  have heq (w : dual L) : p w * (ambCount L (w : E n) : ℝ) = ∑ j ∈ Finset.Icc 1 n, f j w := by
    unfold ambCount
    rw [Finset.card_eq_sum_ones]
    push_cast
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : Ambiguous L j (w : E n) <;> simp [f, h]
  unfold gaussExp gaussProb
  change (∑' w : dual L, p w * (ambCount L (w : E n) : ℝ)) =
    ∑ j ∈ Finset.Icc 1 n, ∑' w, f j w
  simp_rw [heq]
  exact Summable.tsum_finsetSum (fun j _ => hsum' j)

private theorem gaussProb_amb_le_delta {n j : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L]
    [IsZLattice ℝ L] (hL : IsWellRounded L) (hn : 0 < n) (hj : j ≤ n) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) :
    (normalAbsMean / (4 * Real.sqrt (2 * Real.pi)) * t * RegevLWE.SmoothingLB.lambda1 L) *
      gaussProb L s {w | Ambiguous L j (w : E n)} ≤ gaussExp L s (heatDelta L j t) := by
  let K := normalAbsMean / (4 * Real.sqrt (2 * Real.pi)) * t * RegevLWE.SmoothingLB.lambda1 L
  let p := discreteGaussian (dual L) s
  let T : Set (dual L) := {w | Ambiguous L j (w : E n)}
  obtain ⟨hp, hsum, _⟩ := gauss_mass L hs.ne'
  have hne := indepSets_nonempty L hL hj
  have hI : Summable (T.indicator p) := by
    refine Summable.of_nonneg_of_le (fun w => ?_) (fun w => ?_) hsum <;>
      by_cases h : w ∈ T <;> simp [h, p, hp]
  have hD : Summable (fun w : dual L => p w * heatDelta L j t (w : E n)) := by
    have hf := summable_mass_mul_heatMean L hne hn hs ht
    have hg := summable_mass_mul_heatMean L hne hn hs (show 0 < t / 2 by positivity)
    simpa only [p, heatDelta, mul_sub] using hf.sub hg
  have hpoint (w : dual L) : K * T.indicator p w ≤ p w * heatDelta L j t (w : E n) := by
    by_cases h : w ∈ T
    · rw [Set.indicator_of_mem h, mul_comm K]
      exact mul_le_mul_of_nonneg_left (ambiguous_heat_lower L hne (w : E n) ht h) (hp w)
    · simpa [h] using mul_nonneg (hp w) (heatDelta_nonnegative L hne w ht)
  change K * (∑' w, T.indicator p w) ≤ ∑' w : dual L, p w * heatDelta L j t (w : E n)
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum hpoint (hI.mul_left K) hD

open RegevLWE.GaussConv (Ydensity smoothingParam)

private theorem gaussExp_heatMean_eq_integral {n j : ℕ} (L : Submodule ℤ (E n))
    [DiscreteTopology L] [IsZLattice ℝ L] (hne : (indepSets L j).Nonempty) (hn : 0 < n)
    {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    gaussExp L s (fun w => heatMean L j w a) =
      ∫ x, supportH L j x * Ydensity (dual L) 0 s a x := by
  obtain ⟨instD, instL⟩ := discrete_and_full_dual L
  obtain ⟨hp, hpsum, _⟩ := gauss_mass L hs.ne'
  let p := discreteGaussian (dual L) s
  let F := fun (w : dual L) (x : E n) => p w * (supportH L j x * nu a (x - (w : E n)))
  have hF (w : dual L) : Integrable (F w) := by
    let g := fun x : E n => supportH L j x * nu a (x - (w : E n))
    suffices Integrable g from this.const_mul _
    have htrans : MeasurePreserving (fun x : E n => x - (w : E n)) volume volume :=
      measurePreserving_sub_right volume (w : E n)
    have hi := (htrans.integrable_comp_of_integrable (heat_support_integrable L hne w ha))
    simpa [Function.comp_def, add_sub_cancel] using hi
  have hFInt (w : dual L) : (∫ x, F w x) = p w * heatMean L j w a := by
    unfold F heatMean
    rw [integral_const_mul]
    congr 1
    have he := integral_sub_right_eq_self (μ := (volume : Measure (E n))) (fun x : E n => supportH L j ((w : E n) + x) * nu a x) (w : E n)
    simpa only [add_sub_cancel] using he
  have hFpos (w : dual L) (x : E n) : 0 ≤ F w x :=
    mul_nonneg (hp w) (mul_nonneg (support_nonneg L hne x) (nu_nonneg ha _))
  have hFsum : Summable (fun w => ∫ x, ‖F w x‖) := by
    simp_rw [Real.norm_of_nonneg (hFpos _ _), hFInt]
    exact summable_mass_mul_heatMean L hne hn hs ha
  calc
    gaussExp L s (fun w => heatMean L j w a) = ∑' w, ∫ x, F w x := by simp_rw [hFInt, gaussExp, p]
    _ = ∫ x, ∑' w, F w x := integral_tsum_of_summable_integral_norm hF hFsum
    _ = _ := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      unfold Ydensity
      have hweight (w : dual L) : RegevLWE.GaussConv.discreteGaussian (dual L) 0 s ((w : E n) + 0) = p w := by
        simp [RegevLWE.GaussConv.discreteGaussian, RegevLWE.GaussConv.rhoCoset, discreteGaussian,
          rhoLattice, p]
      simp_rw [hweight, add_zero, ← tsum_mul_left, F]
      congr 1
      funext w
      ring

private theorem heatMean_centered_eq_scale {n j : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L]
    (hne : (indepSets L j).Nonempty) {a : ℝ} (ha : 0 < a) :
    heatMean L j 0 a = a * heatMean L j 0 1 := by
  rw [heatMean_eq_stdGaussian L 0 ha hne, heatMean_eq_stdGaussian L 0 one_pos hne]
  simp only [zero_add]
  have hEq (x : E n) : (a / Real.sqrt (2 * Real.pi)) • x = a • ((1 / Real.sqrt (2 * Real.pi)) • x) := by
    rw [smul_smul, mul_one_div]
  simp_rw [hEq, support_homogeneous L hne ha.le, integral_const_mul]

private theorem heatMean_centered_bound {n j : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L]
    (hne : (indepSets L j).Nonempty) (hn : 0 < n) {a : ℝ} (ha : 0 < a) :
    heatMean L j 0 a ≤ a * (j * RegevLWE.SmoothingLB.lambda1 L * Real.sqrt n) := by
  have h := norm_heatMean_le L hne hn 0 ha
  rw [norm_zero, zero_add] at h
  exact (le_abs_self _).trans (h.trans_eq (by ring))

private theorem heatMeasure_error {n j : ℕ} (L : Submodule ℤ (E n))
    [DiscreteTopology L] [IsZLattice ℝ L] (hne : (indepSets L j).Nonempty) (hn : 0 < n)
    {s a e : ℝ} (hs : 0 < s) (ha : 0 < a) (he : 0 < e) (he' : e < 1 / 2)
    (hsm : smoothingParam (dual L) e ≤ s * a / Real.sqrt (s ^ 2 + a ^ 2)) :
    |gaussExp L s (fun w => heatMean L j w a) - heatMean L j 0 (Real.sqrt (s ^ 2 + a ^ 2))| ≤
      (4 * e) * Real.sqrt (s ^ 2 + a ^ 2) * (j * RegevLWE.SmoothingLB.lambda1 L * Real.sqrt n) := by
  obtain ⟨instD, instL⟩ := discrete_and_full_dual L
  let h := supportH L j
  let Y := Ydensity (dual L) 0 s a
  let r := Real.sqrt (s ^ 2 + a ^ 2)
  have hr : 0 < r := by dsimp [r]; positivity
  have hc := heat_support_integrable L hne 0 hr
  have hc' : Integrable (fun x => h x * nu r x) := by simpa only [h, zero_add] using hc
  have hpoint := RegevLWE.GaussConv.pointwise_bound (dual L) 0 hs ha he he' hsm
  change (∀ x, |Y x - nu r x| ≤ nu r x * (4 * e)) at hpoint
  have hry (x : E n) : ‖h x * Y x - h x * nu r x‖ ≤ (4 * e) * (h x * nu r x) := by
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (support_nonneg L hne x)]
    exact (mul_le_mul_of_nonneg_left (hpoint x) (support_nonneg L hne x)).trans_eq (by ring)
  have hyc : Integrable (fun x => h x * Y x - h x * nu r x) := by
    refine (hc'.const_mul (4 * e)).mono' ?_ (ae_of_all _ hry)
    have hY : Measurable Y := by
      unfold Y Ydensity
      exact Measurable.tsum (fun _ => measurable_const.mul ((continuous_nu a).measurable.comp (by fun_prop)))
    exact (((continuous_support L hne).measurable.mul hY).sub
      ((continuous_support L hne).measurable.mul (continuous_nu r).measurable)).aestronglyMeasurable
  have hy : Integrable (fun x => h x * Y x) := by
    have heq : ((fun x => h x * Y x - h x * nu r x) + (fun x => h x * nu r x)) =
        (fun x => h x * Y x) := by
      funext x
      exact sub_add_cancel _ _
    exact heq ▸ hyc.add hc'
  have hineq : |(∫ x, h x * Y x) - ∫ x, h x * nu r x| ≤ (4 * e) * ∫ x, h x * nu r x := by
    rw [← integral_sub hy hc', ← integral_const_mul]
    exact (norm_integral_le_integral_norm _).trans (integral_mono hyc.norm (hc'.const_mul _) hry)
  rw [gaussExp_heatMean_eq_integral L hne hn hs ha]
  change |(∫ x, h x * Y x) - heatMean L j 0 r| ≤ _
  have heq : (∫ x, h x * nu r x) = heatMean L j 0 r := by simp only [heatMean, h, zero_add]
  rw [heq] at hineq
  exact hineq.trans ((mul_le_mul_of_nonneg_left (heatMean_centered_bound L hne hn hr)
    (by positivity : 0 ≤ 4 * e)).trans_eq (by ring))


private theorem smoothing_weight_bound {n : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L]
    [IsZLattice ℝ L] (hL : IsWellRounded L) (hn : 0 < n) :
    let l := RegevLWE.SmoothingLB.lambda1 L
    (∑' w : {x : L // x ≠ 0}, rho (1 / (2 * Real.sqrt n / l)) (w.1 : E n)) ≤ 1 / (2 : ℝ) ^ n := by
  classical
  let l := RegevLWE.SmoothingLB.lambda1 L
  let b := 2 * Real.sqrt n / l
  have hl : 0 < l := lambda_pos L hL hn
  have hb : 0 < b := by positivity
  let X := {x : L // x ≠ 0}
  let v : X → E n := fun x => (x.1 : E n)
  have hv : Function.Injective v := Subtype.val_injective.comp Subtype.val_injective
  let shell : X → ℕ := fun w => ⌊‖v w‖ / l⌋₊
  have hmin (w : X) : l ≤ ‖v w‖ := lambda_le_norm L w.1.property (by
    intro h; exact w.property (Subtype.ext h))
  have hquot (w : X) : 0 ≤ ‖v w‖ / l := by positivity
  have hfloor (w : X) : (shell w : ℝ) ≤ ‖v w‖ / l := Nat.floor_le (hquot w)
  have hceil (w : X) : ‖v w‖ / l < (shell w : ℝ) + 1 := Nat.lt_floor_add_one _
  have hshell (w : X) : 1 ≤ shell w := Nat.le_floor ((le_div_iff₀ hl).mpr (by simpa using hmin w))
  let major : ℕ → ℝ := fun k => (1 / (2 : ℝ) ^ n) * (1 / 2) ^ (k + 1)
  have hm : Summable major := by
    unfold major
    simp_rw [pow_succ, ← mul_assoc]
    exact ((summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left _).mul_right _
  have hmSum : ∑' k, major k = 1 / (2 : ℝ) ^ n := by
    simp_rw [major, pow_succ, ← mul_assoc, tsum_mul_right, tsum_mul_left,
      tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)]
    ring
  change ∑' w : X, rho (1 / b) (v w) ≤ 1 / (2 : ℝ) ^ n
  refine Real.tsum_le_of_sum_le (fun _ => (Real.exp_pos _).le) fun S => ?_
  have hlocal (k : ℕ) : ∑ w ∈ S with shell w = k, rho (1 / b) (v w) ≤ major k := by
    let T := S.filter (fun w => shell w = k)
    by_cases hT : T.Nonempty
    swap
    · simp [T, Finset.not_nonempty_iff_eq_empty.mp hT]
      unfold major
      positivity
    obtain ⟨w₀, hw₀⟩ := hT
    have hk : 1 ≤ k := (Finset.mem_filter.mp hw₀).2 ▸ hshell w₀
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hcard := KannanLattice.Pack.card_le_of_separated (T.image v) 0 (((k : ℝ) + 1) * l) l
      (by positivity) hl (by
        intro y hy
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
        rw [sub_zero, ← div_le_iff₀ hl, ← (Finset.mem_filter.mp hw).2]
        exact (hceil w).le) (by
        intro x hx y hy hxy
        obtain ⟨wx, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨wy, _, rfl⟩ := Finset.mem_image.mp hy
        exact lambda_le_norm L (L.sub_mem wx.1.property wy.1.property) (sub_ne_zero.mpr hxy))
    rw [Finset.card_image_of_injective _ hv, finrank_euclideanSpace_fin] at hcard
    have hcnt : (T.card : ℝ) ≤ (2 * (k : ℝ) + 3) ^ n := by
      convert hcard using 2
      field_simp
      ring
    let B := Real.exp (-(4 * Real.pi * n * (k : ℝ) ^ 2))
    have hterm (w : X) (hw : w ∈ T) : rho (1 / b) (v w) ≤ B := by
      unfold rho B
      apply Real.exp_le_exp.mpr
      have hk' : (k : ℝ) ≤ ‖v w‖ / l := (Finset.mem_filter.mp hw).2 ▸ hfloor w
      have hbn : 2 * Real.sqrt n * k ≤ b * ‖v w‖ := by
        dsimp [b]
        have h := mul_le_mul_of_nonneg_left hk' (show 0 ≤ 2 * Real.sqrt (n : ℝ) by positivity)
        exact h.trans_eq (by ring)
      have hsq := pow_le_pow_left₀ (show 0 ≤ 2 * Real.sqrt (n : ℝ) * k by positivity) hbn 2
      have hrewrite : (2 * Real.sqrt (n : ℝ) * k) ^ 2 = 4 * n * (k : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        ring
      rw [hrewrite] at hsq
      have hleft : -Real.pi * ‖v w‖ ^ 2 / (1 / b) ^ 2 = -Real.pi * (b * ‖v w‖) ^ 2 := by
        field_simp
      rw [hleft]
      have := mul_le_mul_of_nonneg_left hsq Real.pi_pos.le
      linarith
    have hpoly : (2 * (k : ℝ) + 3) ^ n ≤ Real.exp ((2 * (k : ℝ) + 2) * n) := by
      rw [mul_comm (2 * (k : ℝ) + 2) (n : ℝ), Real.exp_nat_mul]
      apply pow_le_pow_left₀ (by positivity)
      linarith [Real.add_one_le_exp (2 * (k : ℝ) + 2)]
    change ∑ w ∈ T, _ ≤ _
    calc
      _ ≤ (T.card : ℝ) * B := by simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul T _ B hterm
      _ ≤ (2 * (k : ℝ) + 3) ^ n * B := mul_le_mul_of_nonneg_right hcnt (Real.exp_pos _).le
      _ ≤ Real.exp ((2 * (k : ℝ) + 2) * n) * B := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ ≤ Real.exp (-((n : ℝ) + k + 1)) := by
        dsimp only [B]
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hπ := Real.pi_gt_three
        have hk₁ : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        have hnk : (k : ℝ) ≤ (n : ℝ) * k := by nlinarith
        have hnn : (n : ℝ) ≤ (n : ℝ) * k := by nlinarith
        have hnn₁ : (1 : ℝ) ≤ (n : ℝ) * k := by nlinarith
        have hnk₂ := mul_le_mul_of_nonneg_left hk₁ (Nat.cast_nonneg n)
        have hπ' := mul_le_mul_of_nonneg_right hπ.le (show 0 ≤ 4 * (n : ℝ) * (k : ℝ) ^ 2 by positivity)
        linarith
      _ ≤ major k := by
        have hhalf : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
        unfold major
        rw [show -((n : ℝ) + k + 1) = (n : ℝ) * (-1) + ((k + 1 : ℕ) : ℝ) * (-1) by push_cast; ring,
          Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, ← one_div_pow]
        exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le hhalf _)
          (pow_le_pow_left₀ (Real.exp_pos _).le hhalf _) (by positivity) (by positivity)
  calc
    _ = ∑ k ∈ S.image shell, ∑ w ∈ S with shell w = k, rho (1 / b) (v w) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem shell hw) _
    _ ≤ ∑ k ∈ S.image shell, major k := Finset.sum_le_sum fun k _ => hlocal k
    _ ≤ ∑' k, major k := hm.sum_le_tsum _ (fun _ _ => by unfold major; positivity)
    _ = _ := hmSum

private theorem large_dim_smoothing {n : ℕ} (L : Submodule ℤ (E n))
    [DiscreteTopology L] [IsZLattice ℝ L] (hL : IsWellRounded L) (hn : 0 < n) :
    smoothingParam (dual L) (1 / (2 : ℝ) ^ n) ≤ scaleT L / 4 := by
  let l := RegevLWE.SmoothingLB.lambda1 L
  have hl : 0 < l := lambda_pos L hL hn
  let b := 2 * Real.sqrt n / l
  have hb : 0 < b := by positivity
  have hbr : scaleT L / 4 = b := by unfold scaleT b l; ring
  rw [hbr]
  unfold smoothingParam
  apply csInf_le ⟨0, fun x hx => hx.1.le⟩
  refine ⟨hb, ?_⟩
  unfold RegevLWE.GaussConv.rhoDualNonzero
  rw [dual_dual]
  exact smoothing_weight_bound L hL hn

private theorem rank_scales {C : ℝ} (hC : 0 < C) : ∃ N : ℕ, ∀ n ≥ N,
    2 ≤ n ∧ 16 * Real.sqrt (n : ℝ) ≤ C * (n : ℝ) ^ 2 * Real.logb 2 n ∧
      16 * (1 / (2 : ℝ) ^ n) * (C * (n : ℝ) ^ 2 * Real.logb 2 n) ^ 2 ≤ 64 * n := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 6 (r := (2 : ℝ)) (by norm_num)
  have hmax : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 6 / (2 : ℝ) ^ n < 1 / (C ^ 2) :=
    hlim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hmax
  obtain ⟨M, hM⟩ := exists_nat_ge (16 / C)
  refine ⟨max 2 (max N M), fun n hn => ?_⟩
  have h2 : 2 ≤ n := (le_max_left ..).trans hn
  have hnN : N ≤ n := (le_max_left N M).trans ((le_max_right ..).trans hn)
  have hnM : M ≤ n := (le_max_right N M).trans ((le_max_right ..).trans hn)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have hlower : 1 ≤ Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hnR
  have hupper : Real.logb 2 (n : ℝ) ≤ 2 * n := by
    unfold Real.logb
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]
    have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * Real.log 2 by
      linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg n)
    linarith [Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) by linarith)]
  have hsqrt : Real.sqrt (n : ℝ) ≤ n := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith
  have hM' : (16 / C) ≤ n := hM.trans (by exact_mod_cast hnM)
  have hCn : 16 ≤ C * (n : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hC).mp hM'
  have ha : 16 * Real.sqrt (n : ℝ) ≤ C * (n : ℝ) ^ 2 * Real.logb 2 n := by
    calc
      _ ≤ 16 * (n : ℝ) := by gcongr
      _ ≤ (C * (n : ℝ)) * n := by gcongr
      _ = C * (n : ℝ) ^ 2 := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hlower
  have hb : 16 * (1 / (2 : ℝ) ^ n) * (C * (n : ℝ) ^ 2 * Real.logb 2 n) ^ 2 ≤ 64 * n := by
    have hsmall : C ^ 2 * ((n : ℝ) ^ 6 / (2 : ℝ) ^ n) ≤ 1 := by
      have hc := (le_div_iff₀ (by positivity : 0 < C ^ 2)).mp (hN n hnN).le
      linarith
    calc
      _ ≤ 16 * (1 / (2 : ℝ) ^ n) * (C * (n : ℝ) ^ 2 * (2 * n)) ^ 2 := by gcongr
      _ = 64 * (C ^ 2 * ((n : ℝ) ^ 6 / (2 : ℝ) ^ n)) := by ring
      _ ≤ 64 := by linarith
      _ ≤ _ := by linarith
  exact ⟨h2, ha, hb⟩

private theorem convolve_scale_ge {s a : ℝ} (hs : 0 < s) (ha : 0 < a) (hsa : a ≤ s) :
    a / 2 ≤ s * a / Real.sqrt (s ^ 2 + a ^ 2) := by
  have hr : 0 < Real.sqrt (s ^ 2 + a ^ 2) := by positivity
  have hr2 : Real.sqrt (s ^ 2 + a ^ 2) ≤ 2 * s := by
    apply (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
    nlinarith [pow_le_pow_left₀ ha.le hsa 2]
  apply (le_div_iff₀ hr).mpr
  exact (mul_le_mul_of_nonneg_left hr2 (by positivity : 0 ≤ a / 2)).trans_eq (by ring)

private theorem heat_average_bound {n j : ℕ} (L : Submodule ℤ (E n))
    [DiscreteTopology L] [IsZLattice ℝ L] (hL : IsWellRounded L) (hn : 2 ≤ n) (hj : j ≤ n)
    {s : ℝ} (hs : 0 < s) (hst : 2 * scaleT L ≤ s)
    (heps : 16 * (1 / (2 : ℝ) ^ n) * s ^ 2 ≤ (scaleT L) ^ 2) :
    gaussExp L s (heatDelta L j (scaleT L)) ≤
      2 * (scaleT L) ^ 2 * (j * RegevLWE.SmoothingLB.lambda1 L * Real.sqrt n) / s := by
  let t := scaleT L
  let e := 1 / (2 : ℝ) ^ n
  let R := fun a : ℝ => Real.sqrt (s ^ 2 + a ^ 2)
  let K := j * RegevLWE.SmoothingLB.lambda1 L * Real.sqrt n
  have hn0 : 0 < n := by omega
  have hl := lambda_pos L hL hn0
  have ht : 0 < t := by unfold t scaleT; positivity
  have hth : 0 < t / 2 := by positivity
  have hK : 0 ≤ K := by positivity
  have ht' : t ≤ s := by linarith
  have hth' : t / 2 ≤ s := by linarith
  have hp2 : (4 : ℝ) ≤ 2 ^ n := by
    exact (show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num).le.trans (pow_le_pow_right₀ (by norm_num) hn)
  have he : 0 < e := by positivity
  have he' : e < 1 / 2 := (div_le_div_of_nonneg_left zero_le_one (by norm_num) hp2).trans_lt (by norm_num)
  have hsm := large_dim_smoothing L hL hn0
  have hsm₁ := hsm.trans ((show t / 4 ≤ t / 2 by linarith).trans (convolve_scale_ge hs ht ht'))
  have hsm₀ := hsm.trans ((show t / 4 ≤ (t / 2) / 2 by ring_nf; rfl).trans (convolve_scale_ge hs hth hth'))
  have hne := indepSets_nonempty L hL hj
  have hx := heatMeasure_error L hne hn0 hs ht he he' hsm₁
  have hy := heatMeasure_error L hne hn0 hs hth he he' hsm₀
  have hs1 : 0 < R t := by dsimp [R]; positivity
  have hs0 : 0 < R (t / 2) := by dsimp [R]; positivity
  have hfg : gaussExp L s (heatDelta L j t) =
      gaussExp L s (fun w => heatMean L j w t) - gaussExp L s (fun w => heatMean L j w (t / 2)) := by
    unfold gaussExp heatDelta
    simp_rw [mul_sub]
    exact (summable_mass_mul_heatMean L hne hn0 hs ht).tsum_sub
      (summable_mass_mul_heatMean L hne hn0 hs hth)
  rw [hfg]
  have hmean := heatMean_centered_bound L hne hn0 (a := 1) one_pos
  have hm : heatMean L j 0 1 ≤ K := by simpa only [one_mul] using hmean
  have hR (a : ℝ) (ha : 0 ≤ a) (has : a ≤ s) : s ≤ R a ∧ R a ≤ 2 * s := by
    dsimp [R]
    exact ⟨(Real.le_sqrt hs.le (by positivity)).mpr (by nlinarith [sq_nonneg a]),
      (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith [pow_le_pow_left₀ ha has 2]⟩⟩
  have hRsub : R (t / 2) ≤ R t := by
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg t]
  have hD : R t - R (t / 2) ≤ t ^ 2 / s := by
    apply (le_div_iff₀ hs).mpr
    have h₁ : (R t) ^ 2 = s ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
    have h₀ : (R (t / 2)) ^ 2 = s ^ 2 + (t / 2) ^ 2 := Real.sq_sqrt (by positivity)
    have h := mul_le_mul_of_nonneg_left (show s ≤ R t + R (t / 2) by linarith [(hR t ht.le ht').1])
      (sub_nonneg.mpr hRsub)
    nlinarith
  change |gaussExp L s (fun w => heatMean L j w t) - heatMean L j 0 (R t)| ≤ 4 * e * R t * K at hx
  change |gaussExp L s (fun w => heatMean L j w (t / 2)) - heatMean L j 0 (R (t / 2))| ≤
    4 * e * R (t / 2) * K at hy
  rw [heatMean_centered_eq_scale L hne hs1] at hx
  rw [heatMean_centered_eq_scale L hne hs0] at hy
  have he'₁ := (abs_le.mp hx).2
  have he'₀ := (abs_le.mp hy).1
  have herr : 4 * e * R t * K + 4 * e * R (t / 2) * K ≤ (t ^ 2 / s) * K := by
    have hRsum : R t + R (t / 2) ≤ 4 * s := by linarith [(hR t ht.le ht').2, (hR _ hth.le hth').2]
    have hsc : 16 * e * s ≤ t ^ 2 / s := by
      apply (le_div_iff₀ hs).mpr
      exact (show 16 * e * s * s = 16 * (1 / (2 : ℝ) ^ n) * s ^ 2 by dsimp [e]; ring).le.trans heps
    calc
      _ = (4 * e * (R t + R (t / 2))) * K := by ring
      _ ≤ (16 * e * s) * K := by
        apply mul_le_mul_of_nonneg_right _ hK
        calc
          _ ≤ 4 * e * (4 * s) := mul_le_mul_of_nonneg_left hRsum (by positivity)
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsc hK
  have hmain : (R t - R (t / 2)) * heatMean L j 0 1 ≤ (t ^ 2 / s) * K :=
    (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hRsub)).trans (mul_le_mul_of_nonneg_right hD hK)
  change _ ≤ 2 * t ^ 2 * K / s
  calc
    _ ≤ (R t - R (t / 2)) * heatMean L j 0 1 +
      (4 * e * R t * K + 4 * e * R (t / 2) * K) := by linarith
    _ ≤ _ := by linarith only [hmain, herr, show 2 * t ^ 2 * K / s = 2 * ((t ^ 2 / s) * K) by ring]

theorem solution :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ C : ℝ, 0 < C → ∃ n₀ : ℕ,
      ∀ (n : ℕ) (L : Submodule ℤ (E n)) [DiscreteTopology L] [IsZLattice ℝ L],
        n₀ ≤ n → IsWellRounded L →
          (∀ j : ℕ, 1 ≤ j → j ≤ n →
            gaussProb L (scaleS C L) {w | Ambiguous L j (w : E n)} ≤
              c₀ * j / (C * n * Real.logb 2 n)) ∧
          gaussExp L (scaleS C L) (fun w => (ambCount L w : ℝ)) ≤ c₀ * n / (C * Real.logb 2 n) := by
  let c := normalAbsMean / (4 * Real.sqrt (2 * Real.pi))
  have hc : 0 < c := by dsimp [c]; exact div_pos normalAbsMean_pos (by positivity)
  refine ⟨16 / c, by positivity, ?_⟩
  intro C hC
  obtain ⟨N, hN⟩ := rank_scales hC
  refine ⟨N, ?_⟩
  intro n L instD instL hn hL
  obtain ⟨h2, hsmall, heps⟩ := hN n hn
  have hn0 : 0 < n := by omega
  let l := RegevLWE.SmoothingLB.lambda1 L
  have hl : 0 < l := lambda_pos L hL hn0
  have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) hnR
  let s := scaleS C L
  let t := scaleT L
  have hs : 0 < s := by unfold s scaleS; positivity
  have ht : 0 < t := by unfold t scaleT; positivity
  have hst : 2 * t ≤ s := by
    unfold t s scaleT scaleS
    rw [← mul_div_assoc, show 2 * (8 * Real.sqrt (n : ℝ)) = 16 * Real.sqrt n by ring]
    exact (div_le_div_iff_of_pos_right hl).mpr hsmall
  have herr : 16 * (1 / (2 : ℝ) ^ n) * s ^ 2 ≤ t ^ 2 := by
    unfold s t scaleS scaleT
    rw [div_pow, div_pow, ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity : 0 < l ^ 2)]
    rw [show (8 * Real.sqrt (n : ℝ)) ^ 2 = 64 * n by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; norm_num]
    exact heps
  have hpoint (j : ℕ) (_ : 1 ≤ j) (hj : j ≤ n) :
      gaussProb L s {w | Ambiguous L j (w : E n)} ≤
        (16 / c) * j / (C * n * Real.logb 2 n) := by
    have hlocal := gaussProb_amb_le_delta L hL hn0 hj hs ht
    have hglobal := heat_average_bound L hL h2 hj hs hst herr
    have hcombine := hlocal.trans hglobal
    change (c * t * l) * _ ≤ 2 * t ^ 2 * (j * l * Real.sqrt n) / s at hcombine
    have hconst : (2 * t ^ 2 * (j * l * Real.sqrt n) / s) = (c * t * l) *
        ((16 / c) * j / (C * n * Real.logb 2 n)) := by
      dsimp only [s, t, scaleS, scaleT]
      change 2 * (8 * Real.sqrt (n : ℝ) / l) ^ 2 * (j * l * Real.sqrt n) /
          (C * (n : ℝ) ^ 2 * Real.logb 2 n / l) =
        (c * (8 * Real.sqrt (n : ℝ) / l) * l) * ((16 / c) * j / (C * n * Real.logb 2 n))
      field_simp [hc.ne', hl.ne', hC.ne', hlog.ne', show (n : ℝ) ≠ 0 by positivity]
      have hsq : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
      linear_combination 16 * hsq
    rw [hconst] at hcombine
    exact (mul_le_mul_iff_right₀ (by positivity : 0 < c * t * l)).mp hcombine
  refine ⟨hpoint, ?_⟩
  rw [gaussExp_amb_eq_sum L hs]
  calc
    _ ≤ ∑ j ∈ Finset.Icc 1 n, (16 / c) * n / (C * n * Real.logb 2 n) := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨h1, hjn⟩ := Finset.mem_Icc.mp hj
      apply (hpoint j h1 hjn).trans
      gcongr
    _ = (16 / c) * n / (C * Real.logb 2 n) := by
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      field_simp [show (n : ℝ) ≠ 0 by positivity]
