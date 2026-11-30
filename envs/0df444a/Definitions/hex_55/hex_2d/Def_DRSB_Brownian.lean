-- Prove2me | Definitions.hex_55.hex_2d.Def_DRSB_Brownian
-- name    : DRSB_Brownian
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:42:28.411839+00:00
-- url     : https://prove2.me/theorems/552d04dc-4012-5208-8be4-693551b1daf2
-- title:
--   Admissible laws for step controls
-- statement:
--   For deterministic dyadic step controls there is an admissible law on $C([0,T])$, built from a Brownian motion.
--
--   Part of the Lean library proving the second-best value formula of Proposition 3.2.
-- source:
--   Aïd, Possamaï, Touzi, Optimal electricity demand response contracting with responsiveness incentives, arXiv:1810.09063v3, Proposition 3.2 (p. 11) and Appendix A.3 (pp. 28-31)

import Definitions.hex_e4.hex_bb.Def_DRSB_Model
import Theorems.hex_d5.hex_2e.Thm_LevyStochCalc_Brownian_BrownianMotion_exists_readable
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace DemandResponse.SecondBest
namespace DRX
variable {N d : ℕ}
section BMLemmas
open LevyStochCalc.Brownian
variable {Ω' : Type} [mΩ' : MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
set_option warn.classDefReducibility false in
def bm_G (B : BrownianMotion P') (w : ℝ) : MeasurableSpace Ω' :=
  ⨆ j ∈ Set.Iic w, MeasurableSpace.comap (B.W j) inferInstance
theorem bm_G_le (B : BrownianMotion P') (w : ℝ) : bm_G B w ≤ mΩ' :=
  iSup₂_le fun j _ => (B.measurable_eval j).comap_le
theorem bm_G_mono (B : BrownianMotion P') {w w' : ℝ} (h : w ≤ w') : bm_G B w ≤ bm_G B w' :=
  iSup₂_mono' fun j hj => ⟨j, le_trans (Set.mem_Iic.1 hj) h, le_rfl⟩
theorem bm_meas_W (B : BrownianMotion P') {j w : ℝ} (h : j ≤ w) :
    Measurable[bm_G B w] (B.W j) :=
  Measurable.of_comap_le (le_iSup₂ (f := fun j (_ : j ∈ Set.Iic w) =>
    MeasurableSpace.comap (B.W j) inferInstance) j h)
theorem bm_incr_meas (B : BrownianMotion P') (w v : ℝ) :
    Measurable (fun ω => B.W v ω - B.W w ω) :=
  (B.measurable_eval v).sub (B.measurable_eval w)
theorem bm_incr_law (B : BrownianMotion P') {w v : ℝ} (hw : 0 ≤ w) (hwv : w < v) :
    P'.map (fun ω => B.W v ω - B.W w ω) = gaussianReal 0 (Real.toNNReal (v - w)) := by
  rw [B.increment_gaussian hw hwv]
  congr 1
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (by linarith : (0:ℝ) ≤ v - w)]
  rfl
theorem bm_incr_int (B : BrownianMotion P') {w v : ℝ} (hw : 0 ≤ w) (hwv : w ≤ v) :
    ∫ ω, (B.W v ω - B.W w ω) ∂P' = 0 := by
  rcases hwv.lt_or_eq with h | h
  · have hm := bm_incr_law B hw h
    have : ∫ ω, (B.W v ω - B.W w ω) ∂P' = ∫ x, x ∂(P'.map (fun ω => B.W v ω - B.W w ω)) := by
      rw [integral_map (f := fun x : ℝ => x) (bm_incr_meas B w v).aemeasurable
        measurable_id'.aestronglyMeasurable]
    rw [this, hm, integral_id_gaussianReal]
  · subst h; simp
theorem bm_incr_sq (B : BrownianMotion P') {w v : ℝ} (hw : 0 ≤ w) (hwv : w ≤ v) :
    ∫ ω, (B.W v ω - B.W w ω) ^ 2 ∂P' = v - w := by
  rcases hwv.lt_or_eq with h | h
  · have hm := bm_incr_law B hw h
    have : ∫ ω, (B.W v ω - B.W w ω) ^ 2 ∂P'
        = ∫ x, x ^ 2 ∂(P'.map (fun ω => B.W v ω - B.W w ω)) := by
      rw [integral_map (bm_incr_meas B w v).aemeasurable
        (continuous_pow 2).aestronglyMeasurable]
    rw [this, hm]
    have h1 := variance_id_gaussianReal (μ := (0 : ℝ)) (v := Real.toNNReal (v - w))
    rw [variance_of_integral_eq_zero aemeasurable_id (by
      have := integral_id_gaussianReal (μ := (0:ℝ)) (v := Real.toNNReal (v - w))
      simp at this ⊢)] at h1
    simp only [id] at h1
    rw [h1, Real.coe_toNNReal _ (by linarith)]
  · subst h; simp
theorem bm_incr_memLp (B : BrownianMotion P') {w v : ℝ} (hw : 0 ≤ w) (hwv : w ≤ v) :
    MemLp (fun ω => B.W v ω - B.W w ω) 2 P' := by
  rcases hwv.lt_or_eq with h | h
  · have hm := bm_incr_law B hw h
    have h2 : MemLp id 2 (P'.map (fun ω => B.W v ω - B.W w ω)) := by
      rw [hm]; exact memLp_id_gaussianReal 2
    exact (memLp_map_measure_iff aestronglyMeasurable_id
      (bm_incr_meas B w v).aemeasurable).1 h2
  · subst h; simp
theorem bm_indep (B : BrownianMotion P') {w v : ℝ} (hw : 0 ≤ w) (hwv : w < v)
    {Z : Ω' → ℝ} (hZ : Measurable[bm_G B w] Z) :
    IndepFun Z (fun ω => B.W v ω - B.W w ω) P' := by
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_left (B.joint_increment_independent hw hwv) hZ.comap_le
theorem bm_mean (B : BrownianMotion P') {w v : ℝ} (hw : 0 ≤ w) (hwv : w ≤ v)
    {Z : Ω' → ℝ} (hZ : Measurable[bm_G B w] Z) :
    ∫ ω, Z ω * (B.W v ω - B.W w ω) ∂P' = 0 := by
  rcases hwv.lt_or_eq with h | h
  · rw [(bm_indep B hw h hZ).integral_fun_mul_eq_mul_integral
      (hZ.mono (bm_G_le B w) le_rfl).aestronglyMeasurable
      (bm_incr_meas B w v).aestronglyMeasurable]
    rw [bm_incr_int B hw hwv, mul_zero]
  · subst h; simp
theorem bm_sq (B : BrownianMotion P') {w v : ℝ} (hw : 0 ≤ w) (hwv : w ≤ v)
    {Z : Ω' → ℝ} (hZ : Measurable[bm_G B w] Z) :
    ∫ ω, Z ω * (B.W v ω - B.W w ω) ^ 2 ∂P' = (∫ ω, Z ω ∂P') * (v - w) := by
  rcases hwv.lt_or_eq with h | h
  · have hi : IndepFun Z (fun ω => (B.W v ω - B.W w ω) ^ 2) P' :=
      (bm_indep B hw h hZ).comp measurable_id (continuous_pow 2).measurable
    rw [hi.integral_fun_mul_eq_mul_integral
      (hZ.mono (bm_G_le B w) le_rfl).aestronglyMeasurable
      ((bm_incr_meas B w v).pow_const 2).aestronglyMeasurable]
    rw [bm_incr_sq B hw hwv]
  · subst h; simp
end BMLemmas
section Cells
open LevyStochCalc.Brownian
variable {Ω' : Type} [mΩ' : MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
def bm_cl (q : ℕ → ℝ) (k : ℕ) (r : ℝ) : ℝ := max (q k) (min (q (k + 1)) r)
noncomputable def bm_N (B : BrownianMotion P') (q c : ℕ → ℝ) (K : ℕ) (r : ℝ) (ω : Ω') : ℝ :=
  ∑ k ∈ Finset.range K, c k * (B.W (min (q (k + 1)) r) ω - B.W (min (q k) r) ω)
noncomputable def bm_x (B : BrownianMotion P') (q c : ℕ → ℝ) (k : ℕ) (s t : ℝ) (ω : Ω') : ℝ :=
  c k * (B.W (bm_cl q k t) ω - B.W (bm_cl q k s) ω)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {q : ℕ → ℝ} (hq0 : ∀ k, 0 ≤ q k) (hqm : Monotone q)
include hq0 hqm
theorem bm_cl_mono (k : ℕ) {s t : ℝ} (h : s ≤ t) : bm_cl q k s ≤ bm_cl q k t :=
  max_le_max le_rfl (min_le_min le_rfl h)
theorem bm_cl_nonneg (k : ℕ) (r : ℝ) : 0 ≤ bm_cl q k r := le_max_of_le_left (hq0 k)
theorem bm_cl_ge (k : ℕ) (r : ℝ) : q k ≤ bm_cl q k r := le_max_left _ _
theorem bm_cl_le (k : ℕ) (r : ℝ) : bm_cl q k r ≤ q (k + 1) :=
  max_le (hqm (Nat.le_succ k)) (min_le_left _ _)
theorem bm_cl_cases (k : ℕ) {s t : ℝ} (h : s ≤ t) :
    bm_cl q k s = bm_cl q k t ∨ s ≤ bm_cl q k s := by
  by_cases h' : q (k + 1) ≤ s
  · left
    simp [bm_cl, min_eq_left h', min_eq_left (h'.trans h)]
  · right
    replace h' := (not_le.mp h')
    simp only [bm_cl, min_eq_right h'.le]
    exact le_max_right _ _
theorem bm_term_eq (B : BrownianMotion P') (k : ℕ) (r : ℝ) (ω : Ω') :
    B.W (min (q (k + 1)) r) ω - B.W (min (q k) r) ω = B.W (bm_cl q k r) ω - B.W (q k) ω := by
  have hk : q k ≤ q (k + 1) := hqm (Nat.le_succ k)
  rcases le_total r (q k) with h | h
  · have h1 : min (q (k + 1)) r = r := min_eq_right (h.trans hk)
    have h2 : min (q k) r = r := min_eq_right h
    have h3 : bm_cl q k r = q k := by simp [bm_cl, h1, h]
    rw [h1, h2, h3]; simp
  · have h2 : min (q k) r = q k := min_eq_left h
    have h3 : bm_cl q k r = min (q (k + 1)) r := max_eq_right (le_min hk h)
    rw [h2, h3]
theorem bm_N_sub (B : BrownianMotion P') (c : ℕ → ℝ) (K : ℕ) (s t : ℝ) (ω : Ω') :
    bm_N B q c K t ω - bm_N B q c K s ω = ∑ k ∈ Finset.range K, bm_x B q c k s t ω := by
  simp only [bm_N, bm_x, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [bm_term_eq hq0 hqm B k t ω, bm_term_eq hq0 hqm B k s ω]
  ring
theorem bm_x_meas (B : BrownianMotion P') (c : ℕ → ℝ) (k : ℕ) {s t w : ℝ} (hst : s ≤ t)
    (hw : bm_cl q k t ≤ w) : Measurable[bm_G B w] (bm_x B q c k s t) :=
  ((bm_meas_W B hw).sub (bm_meas_W B ((bm_cl_mono hq0 hqm k hst).trans hw))).const_mul _
theorem bm_x_memLp (B : BrownianMotion P') (c : ℕ → ℝ) (k : ℕ) {s t : ℝ} (hst : s ≤ t) :
    MemLp (bm_x B q c k s t) 2 P' :=
  (bm_incr_memLp B (bm_cl_nonneg hq0 hqm k s) (bm_cl_mono hq0 hqm k hst)).const_mul _
theorem bm_N_meas (B : BrownianMotion P') (c : ℕ → ℝ) (K : ℕ) {r w : ℝ} (hrw : r ≤ w) :
    Measurable[bm_G B w] (bm_N B q c K r) := by
  unfold bm_N
  refine Finset.measurable_sum _ fun k _ => ?_
  exact ((bm_meas_W B ((min_le_right _ _).trans hrw)).sub
    (bm_meas_W B ((min_le_right _ _).trans hrw))).const_mul _
theorem bm_N_memLp (B : BrownianMotion P') (c : ℕ → ℝ) (K : ℕ) (r : ℝ) :
    MemLp (bm_N B q c K r) 2 P' := by
  have : bm_N B q c K r = fun ω => ∑ k ∈ Finset.range K,
      c k * (B.W (bm_cl q k r) ω - B.W (q k) ω) := by
    funext ω; unfold bm_N
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [bm_term_eq hq0 hqm B k r ω]
  rw [this]
  refine memLp_finsetSum _ fun k _ => ?_
  exact (bm_incr_memLp B (hq0 k) (bm_cl_ge hq0 hqm k r)).const_mul _
theorem bm_x_int (B : BrownianMotion P') (c : ℕ → ℝ) (k : ℕ) {s t w : ℝ} (hst : s ≤ t)
    (hsw : s ≤ w) (Z : Ω' → ℝ) (hZ : Measurable[bm_G B w] Z)
    (hw : w ≤ bm_cl q k s ∨ bm_cl q k s = bm_cl q k t) :
    ∫ ω, Z ω * bm_x B q c k s t ω ∂P' = 0 := by
  rcases hw with hw | hw
  · have h := bm_mean B (bm_cl_nonneg hq0 hqm k s) (bm_cl_mono hq0 hqm k hst)
      (hZ.mono (bm_G_mono B hw) le_rfl)
    simp only [bm_x]
    have : (fun ω => Z ω * (c k * (B.W (bm_cl q k t) ω - B.W (bm_cl q k s) ω)))
        = fun ω => c k * (Z ω * (B.W (bm_cl q k t) ω - B.W (bm_cl q k s) ω)) := by
      funext ω; ring
    rw [this, integral_const_mul, h, mul_zero]
  · simp [bm_x, hw]
theorem bm_N_mean (B : BrownianMotion P') (c : ℕ → ℝ) (K : ℕ) {s t : ℝ} (hst : s ≤ t)
    (Z : Ω' → ℝ) (hZ : Measurable[bm_G B s] Z) (hZ2 : MemLp Z 2 P') :
    ∫ ω, Z ω * (bm_N B q c K t ω - bm_N B q c K s ω) ∂P' = 0 := by
  simp_rw [bm_N_sub hq0 hqm B c K s t, Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun k _ => ?_
    refine bm_x_int hq0 hqm B c k hst le_rfl Z hZ ?_
    rcases bm_cl_cases hq0 hqm k hst with h | h
    · exact Or.inr h
    · exact Or.inl h
  · intro k _
    exact hZ2.integrable_mul (bm_x_memLp hq0 hqm B c k hst)
theorem bm_xx_int (B : BrownianMotion P') (c : ℕ → ℝ) {s t : ℝ} (hst : s ≤ t)
    (Z : Ω' → ℝ) (hZ : Measurable[bm_G B s] Z) (k l : ℕ) (hkl : k < l) :
    ∫ ω, (Z ω * bm_x B q c k s t ω) * bm_x B q c l s t ω ∂P' = 0 := by
  have hZ' : Measurable[bm_G B (max s (q l))] (fun ω => Z ω * bm_x B q c k s t ω) := by
    refine (hZ.mono (bm_G_mono B (le_max_left _ _)) le_rfl).mul ?_
    refine bm_x_meas hq0 hqm B c k hst ?_
    exact ((bm_cl_le hq0 hqm k t).trans (hqm hkl)).trans (le_max_right _ _)
  refine bm_x_int hq0 hqm B c l hst (le_max_left _ _) _ hZ' ?_
  rcases bm_cl_cases hq0 hqm l hst with h | h
  · exact Or.inr h
  · exact Or.inl (max_le h (bm_cl_ge hq0 hqm l s))
theorem bm_xx_diag (B : BrownianMotion P') (c : ℕ → ℝ) {s t : ℝ} (hst : s ≤ t)
    (Z : Ω' → ℝ) (hZ : Measurable[bm_G B s] Z) (k : ℕ) :
    ∫ ω, (Z ω * bm_x B q c k s t ω) * bm_x B q c k s t ω ∂P'
      = c k ^ 2 * ((∫ ω, Z ω ∂P') * (bm_cl q k t - bm_cl q k s)) := by
  have : (fun ω => (Z ω * bm_x B q c k s t ω) * bm_x B q c k s t ω)
      = fun ω => c k ^ 2 * (Z ω * (B.W (bm_cl q k t) ω - B.W (bm_cl q k s) ω) ^ 2) := by
    funext ω; simp only [bm_x]; ring
  rw [this, integral_const_mul]
  rcases bm_cl_cases hq0 hqm k hst with h | h
  · simp [h]
  · rw [bm_sq B (bm_cl_nonneg hq0 hqm k s) (bm_cl_mono hq0 hqm k hst)
      (hZ.mono (bm_G_mono B h) le_rfl)]
theorem bm_N_sq (B : BrownianMotion P') (c : ℕ → ℝ) (K : ℕ) {s t : ℝ} (hst : s ≤ t)
    (Z : Ω' → ℝ) (hZ : Measurable[bm_G B s] Z) (C : ℝ) (hC : ∀ ω, |Z ω| ≤ C) :
    ∫ ω, Z ω * (bm_N B q c K t ω ^ 2 - bm_N B q c K s ω ^ 2) ∂P'
      = (∫ ω, Z ω ∂P') * ∑ k ∈ Finset.range K, c k ^ 2 * (bm_cl q k t - bm_cl q k s) := by
  have hZm : Measurable Z := hZ.mono (bm_G_le B s) le_rfl
  have hZinf : MemLp Z ⊤ P' := memLp_top_of_bound hZm.aestronglyMeasurable C
    (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hC ω)
  have hZx : ∀ k, MemLp (fun ω => Z ω * bm_x B q c k s t ω) 2 P' := fun k =>
    (bm_x_memLp hq0 hqm B c k hst).mul' hZinf
  have hpt : ∀ ω, Z ω * (bm_N B q c K t ω ^ 2 - bm_N B q c K s ω ^ 2)
      = (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
          (Z ω * bm_x B q c k s t ω) * bm_x B q c l s t ω)
        + 2 * ((Z ω * bm_N B q c K s ω) * (bm_N B q c K t ω - bm_N B q c K s ω)) := by
    intro ω
    have h1 : bm_N B q c K t ω ^ 2 - bm_N B q c K s ω ^ 2
        = (bm_N B q c K t ω - bm_N B q c K s ω) ^ 2
          + 2 * (bm_N B q c K s ω * (bm_N B q c K t ω - bm_N B q c K s ω)) := by ring
    have h2 : Z ω * (bm_N B q c K t ω - bm_N B q c K s ω) ^ 2
        = ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
          (Z ω * bm_x B q c k s t ω) * bm_x B q c l s t ω := by
      rw [bm_N_sub hq0 hqm B c K s t ω, sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [h1, mul_add, h2]; ring
  simp_rw [hpt]
  have hI1 : ∀ k l, Integrable (fun ω => (Z ω * bm_x B q c k s t ω) * bm_x B q c l s t ω) P' :=
    fun k l => (hZx k).integrable_mul (bm_x_memLp hq0 hqm B c l hst)
  have hZN : MemLp (fun ω => Z ω * bm_N B q c K s ω) 2 P' :=
    (bm_N_memLp hq0 hqm B c K s).mul' hZinf
  have hI2 : Integrable (fun ω => (Z ω * bm_N B q c K s ω) *
      (bm_N B q c K t ω - bm_N B q c K s ω)) P' :=
    hZN.integrable_mul ((bm_N_memLp hq0 hqm B c K t).sub (bm_N_memLp hq0 hqm B c K s))
  rw [integral_add (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hI1 k l)
    (hI2.const_mul 2), integral_const_mul]
  rw [bm_N_mean hq0 hqm B c K hst (fun ω => Z ω * bm_N B q c K s ω)
    (hZ.mul (bm_N_meas hq0 hqm B c K le_rfl)) hZN, mul_zero,
    add_zero, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hI1 k l]
  have hkl : ∀ k ∈ Finset.range K, ∫ ω, ∑ l ∈ Finset.range K,
      (Z ω * bm_x B q c k s t ω) * bm_x B q c l s t ω ∂P'
      = c k ^ 2 * ((∫ ω, Z ω ∂P') * (bm_cl q k t - bm_cl q k s)) := by
    intro k hk
    rw [integral_finsetSum _ fun l _ => hI1 k l]
    rw [Finset.sum_eq_single_of_mem k hk]
    · exact bm_xx_diag hq0 hqm B c hst Z hZ k
    · intro l _ hlk
      rcases lt_or_gt_of_ne hlk with h | h
      · have := bm_xx_int hq0 hqm B c hst Z hZ l k h
        rw [← this]
        congr 1; funext ω; simp only [bm_x]; ring
      · exact bm_xx_int hq0 hqm B c hst Z hZ k l h
  rw [Finset.sum_congr rfl hkl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring
end Cells
section Grid
noncomputable def bm_q (P : Params N d) (n k : ℕ) : ℝ := k * P.T / 2 ^ n
theorem bm_q_nonneg (P : Params N d) (n k : ℕ) : 0 ≤ bm_q P n k := by
  unfold bm_q; have := P.hT; positivity
theorem bm_q_mono (P : Params N d) (n : ℕ) : Monotone (bm_q P n) := by
  intro i j hij
  unfold bm_q
  have := P.hT
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  gcongr
theorem bm_q_zero (P : Params N d) (n : ℕ) : bm_q P n 0 = 0 := by simp [bm_q]
theorem bm_q_last (P : Params N d) (n : ℕ) : bm_q P n (2 ^ n) = P.T := by
  unfold bm_q; push_cast; field_simp
theorem bm_cellIdx_eq (P : Params N d) (n k : ℕ) {x : ℝ} (h1 : bm_q P n k < x)
    (h2 : x ≤ bm_q P n (k + 1)) : cellIdx P.T n x = k := by
  have hT := P.hT
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  unfold bm_q at h1 h2
  have e1 : (k : ℝ) * P.T < x * 2 ^ n := (div_lt_iff₀ hp).1 h1
  have e2 : x * 2 ^ n ≤ ((k + 1 : ℕ) : ℝ) * P.T := (le_div_iff₀ hp).1 h2
  have hc : ⌈x * 2 ^ n / P.T⌉₊ = k + 1 := by
    rw [Nat.ceil_eq_iff (by omega)]
    constructor
    · rw [lt_div_iff₀ hT]; simpa using e1
    · rw [div_le_iff₀ hT]; exact e2
  unfold cellIdx
  rw [hc]; simp
theorem bm_clampT_coe (P : Params N d) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ P.T) :
    ((clampT P x : Set.Icc (0 : ℝ) P.T) : ℝ) = x := by
  unfold clampT
  rw [Set.projIcc_of_mem _ ⟨h0, h1⟩]
theorem bm_step_int (P : Params N d) (n : ℕ) (f : ℕ → ℝ) {t : ℝ} (ht0 : 0 ≤ t)
    (htT : t ≤ P.T) :
    ∫ s in (0 : ℝ)..t, f (cellIdx P.T n (clampT P s : ℝ))
      = ∑ k ∈ Finset.range (2 ^ n), f k * (min (bm_q P n (k + 1)) t - min (bm_q P n k) t) := by
  set a : ℕ → ℝ := fun k => min (bm_q P n k) t with ha
  have ha0 : a 0 = 0 := by simp [ha, bm_q_zero, ht0]
  have haN : a (2 ^ n) = t := by simp [ha, bm_q_last, htT]
  have hle : ∀ k, a k ≤ a (k + 1) := fun k =>
    min_le_min (bm_q_mono P n (Nat.le_succ k)) le_rfl
  have key : ∀ k, Set.EqOn (fun s => f (cellIdx P.T n (clampT P s : ℝ))) (fun _ => f k)
      (Set.Ioc (a k) (a (k + 1))) := by
    intro k s hs
    simp only [ha, Set.mem_Ioc, le_min_iff, min_lt_iff] at hs
    obtain ⟨h1, h2, h3⟩ := hs
    have hqk : bm_q P n k < s := by
      rcases h1 with h | h
      · exact h
      · exact absurd h3 (not_le.2 h)
    have hs0 : 0 ≤ s := (bm_q_nonneg P n k).trans hqk.le
    simp only
    rw [bm_clampT_coe P hs0 (h3.trans htT), bm_cellIdx_eq P n k hqk h2]
  have hint : ∀ k < 2 ^ n, IntervalIntegrable (fun s => f (cellIdx P.T n (clampT P s : ℝ)))
      MeasureTheory.volume (a k) (a (k + 1)) := by
    intro k _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hle k)]
    exact (integrableOn_const (C := f k) (by simp)).congr_fun (key k).symm measurableSet_Ioc
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [ha0, haN] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_congr_ae (g := fun _ => f k)
    (Filter.Eventually.of_forall fun x hx => by
      rw [Set.uIoc_of_le (hle k)] at hx
      exact key k hx)]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  simp only [ha]; ring
end Grid
section Path
open LevyStochCalc.Brownian
variable {Ω' : Type} [mΩ' : MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
def bm_bad (B : BrownianMotion P') : Set Ω' :=
  toMeasurable P' {ω | ¬ Continuous (fun t => B.W t ω)}
theorem bm_bad_meas (B : BrownianMotion P') : MeasurableSet (bm_bad B) :=
  measurableSet_toMeasurable _ _
theorem bm_bad_null (B : BrownianMotion P') : P' (bm_bad B) = 0 := by
  rw [bm_bad, measure_toMeasurable]; exact ae_iff.1 B.continuous_paths
theorem bm_cont_of_not_bad (B : BrownianMotion P') {ω : Ω'} (h : ω ∉ bm_bad B) :
    Continuous (fun t => B.W t ω) := by
  by_contra hc; exact h (subset_toMeasurable _ _ hc)
set_option warn.classDefReducibility false in
def bm_nullSigma (P' : Measure Ω') (m : MeasurableSpace Ω') : MeasurableSpace Ω' where
  MeasurableSet' := fun A => ∃ A', MeasurableSet[m] A' ∧ A =ᵐ[P'] A'
  measurableSet_empty := ⟨∅, MeasurableSet.empty, Filter.EventuallyEq.rfl⟩
  measurableSet_compl := fun A ⟨A', h1, h2⟩ => ⟨A'ᶜ, h1.compl, h2.compl⟩
  measurableSet_iUnion := fun f hf => by
    choose g hg1 hg2 using hf
    exact ⟨⋃ i, g i, m.measurableSet_iUnion g hg1, Filter.EventuallyEq.countable_iUnion hg2⟩
omit [IsProbabilityMeasure P'] in
theorem bm_modnull (m : MeasurableSpace Ω') (Nn : Set Ω') (hN0 : P' Nn = 0)
    (A : Set Ω') (hA : MeasurableSet[m ⊔ MeasurableSpace.generateFrom {Nn}] A) :
    ∃ A', MeasurableSet[m] A' ∧ A =ᵐ[P'] A' := by
  have hle : m ⊔ MeasurableSpace.generateFrom {Nn} ≤ @bm_nullSigma Ω' mΩ' P' m := by
    refine sup_le (fun A hA => show ∃ A', MeasurableSet[m] A' ∧ A =ᵐ[P'] A' from
      ⟨A, hA, Filter.EventuallyEq.rfl⟩) ?_
    refine MeasurableSpace.generateFrom_le fun t ht => ?_
    rw [Set.mem_singleton_iff] at ht
    rw [ht]
    exact show ∃ A', MeasurableSet[m] A' ∧ Nn =ᵐ[P'] A' from
      ⟨∅, @MeasurableSet.empty _ m, ae_eq_empty.2 hN0⟩
  exact hle A hA
def bm_e (a : ℕ → Fin N → ℝ) (k : ℕ) : ℝ := ∑ i, a k i
noncomputable def bm_c (P : Params N d) (b : ℕ → Fin d → ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (sigmaSq P (b k))
noncomputable def bm_cum (P : Params N d) (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n), f k * (min (bm_q P n (k + 1)) t - min (bm_q P n k) t)
theorem bm_cum_cont (P : Params N d) (n : ℕ) (f : ℕ → ℝ) : Continuous (bm_cum P n f) := by
  unfold bm_cum
  exact continuous_finsetSum _ fun k _ => continuous_const.mul
    ((continuous_const.min continuous_id).sub (continuous_const.min continuous_id))
noncomputable def bm_raw (P : Params N d) (n : ℕ) (a : ℕ → Fin N → ℝ) (b : ℕ → Fin d → ℝ)
    (B : BrownianMotion P') (t : ℝ) (ω : Ω') : ℝ :=
  P.X0 - bm_cum P n (bm_e a) t + bm_N B (bm_q P n) (bm_c P b) (2 ^ n) t ω
theorem bm_raw_cont (P : Params N d) (n : ℕ) (a : ℕ → Fin N → ℝ) (b : ℕ → Fin d → ℝ)
    (B : BrownianMotion P') {ω : Ω'} (h : ω ∉ bm_bad B) :
    Continuous (fun t : Set.Icc (0 : ℝ) P.T => bm_raw P n a b B t ω) := by
  have hc := bm_cont_of_not_bad B h
  have : Continuous (fun t : ℝ => bm_raw P n a b B t ω) := by
    unfold bm_raw bm_N
    refine (continuous_const.sub (bm_cum_cont P n _)).add ?_
    exact continuous_finsetSum _ fun k _ => continuous_const.mul
      ((hc.comp (continuous_const.min continuous_id)).sub
        (hc.comp (continuous_const.min continuous_id)))
  exact this.comp continuous_subtype_val
open Classical in
noncomputable def bm_path (P : Params N d) (n : ℕ) (a : ℕ → Fin N → ℝ) (b : ℕ → Fin d → ℝ)
    (B : BrownianMotion P') (ω : Ω') : PathSpace P.T :=
  if h : ω ∈ bm_bad B then ContinuousMap.const _ P.X0
  else ⟨fun t => bm_raw P n a b B t ω, bm_raw_cont P n a b B h⟩
open Classical in
theorem bm_path_apply (P : Params N d) (n : ℕ) (a : ℕ → Fin N → ℝ) (b : ℕ → Fin d → ℝ)
    (B : BrownianMotion P') (ω : Ω') (t : Set.Icc (0 : ℝ) P.T) :
    bm_path P n a b B ω t = if ω ∈ bm_bad B then P.X0 else bm_raw P n a b B t ω := by
  unfold bm_path
  split_ifs <;> rfl
theorem bm_path_eval_meas (P : Params N d) (n : ℕ) (a : ℕ → Fin N → ℝ) (b : ℕ → Fin d → ℝ)
    (B : BrownianMotion P') (t : Set.Icc (0 : ℝ) P.T) {w : ℝ} (htw : (t : ℝ) ≤ w) :
    Measurable[bm_G B w ⊔ MeasurableSpace.generateFrom {bm_bad B}]
      (fun ω => bm_path P n a b B ω t) := by
  classical
  have e : (fun ω => bm_path P n a b B ω t)
      = fun ω => if ω ∈ bm_bad B then P.X0 else bm_raw P n a b B t ω := by
    funext ω; exact bm_path_apply P n a b B ω t
  rw [e]
  refine Measurable.ite ?_ measurable_const ?_
  · exact (le_sup_right : MeasurableSpace.generateFrom {bm_bad B} ≤ _) _
      (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _))
  · have h1 : Measurable[bm_G B w] (fun ω => bm_raw P n a b B t ω) := by
      unfold bm_raw
      exact (bm_N_meas (bm_q_nonneg P n) (bm_q_mono P n) B _ _ htw).const_add _
    exact h1.mono le_sup_left le_rfl
theorem bm_sup_le (B : BrownianMotion P') (w : ℝ) :
    bm_G B w ⊔ MeasurableSpace.generateFrom {bm_bad B} ≤ mΩ' :=
  sup_le (bm_G_le B w) (MeasurableSpace.generateFrom_le fun t ht => by
    rw [Set.mem_singleton_iff] at ht; subst ht; exact bm_bad_meas B)
theorem bm_path_meas (P : Params N d) (n : ℕ) (a : ℕ → Fin N → ℝ) (b : ℕ → Fin d → ℝ)
    (B : BrownianMotion P') : Measurable (bm_path P n a b B) := by
  refine measurable_iff_comap_le.2 ?_
  show MeasurableSpace.comap _ (⨆ t : Set.Icc (0 : ℝ) P.T,
    MeasurableSpace.comap (fun ω : PathSpace P.T => ω t) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun t => ?_
  rw [MeasurableSpace.comap_comp]
  exact ((bm_path_eval_meas P n a b B t le_rfl).mono (bm_sup_le B t) le_rfl).comap_le
theorem bm_path_filt (P : Params N d) (n : ℕ) (a : ℕ → Fin N → ℝ) (b : ℕ → Fin d → ℝ)
    (B : BrownianMotion P') (i : Set.Icc (0 : ℝ) P.T) :
    Measurable[bm_G B i ⊔ MeasurableSpace.generateFrom {bm_bad B}, canonFilt P.T i]
      (bm_path P n a b B) := by
  refine measurable_iff_comap_le.2 ?_
  show MeasurableSpace.comap _ (⨆ (s : Set.Icc (0 : ℝ) P.T) (_ : s ≤ i),
    MeasurableSpace.comap (fun ω : PathSpace P.T => ω s) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun s => ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun hs => ?_
  rw [MeasurableSpace.comap_comp]
  exact (bm_path_eval_meas P n a b B s (Subtype.coe_le_coe.2 hs)).comap_le
theorem bm_mart (P : Params N d) (B : BrownianMotion P') (Y : Ω' → PathSpace P.T) (hY : Measurable Y)
    (hYf : ∀ i : Set.Icc (0 : ℝ) P.T,
      Measurable[bm_G B i ⊔ MeasurableSpace.generateFrom {bm_bad B}, canonFilt P.T i] Y)
    (F : Set.Icc (0 : ℝ) P.T → PathSpace P.T → ℝ)
    (hF : ∀ t, StronglyMeasurable[canonFilt P.T t] (F t))
    (G : Set.Icc (0 : ℝ) P.T → Ω' → ℝ) (hFG : ∀ t, ∀ᵐ ω ∂P', F t (Y ω) = G t ω)
    (hG : ∀ t, Integrable (G t) P')
    (hGeq : ∀ i j : Set.Icc (0 : ℝ) P.T, i ≤ j → ∀ A, MeasurableSet[bm_G B i] A →
      ∫ ω in A, G j ω ∂P' = ∫ ω in A, G i ω ∂P') :
    Martingale F (canonFilt P.T) (P'.map Y) := by
  have : IsProbabilityMeasure (P'.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
  have hFsm : ∀ t, StronglyMeasurable (F t) := fun t => (hF t).mono ((canonFilt P.T).le t)
  have hFint : ∀ t, Integrable (F t) (P'.map Y) := fun t =>
    (integrable_map_measure (hFsm t).aestronglyMeasurable hY.aemeasurable).2
      ((hG t).congr (by filter_upwards [hFG t] with ω h; exact h.symm))
  refine ⟨fun t => hF t, fun i j hij => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((canonFilt P.T).le i) (hFint j)
    (fun s _ _ => (hFint i).integrableOn) ?_ (hF i).aestronglyMeasurable).symm
  intro S hS _
  have hSm : MeasurableSet S := (canonFilt P.T).le i S hS
  have e1 : ∫ ω in Y ⁻¹' S, F i (Y ω) ∂P' = ∫ ω in Y ⁻¹' S, G i ω ∂P' :=
    setIntegral_congr_ae (hY hSm) (by filter_upwards [hFG i] with ω h _; exact h)
  have e2 : ∫ ω in Y ⁻¹' S, F j (Y ω) ∂P' = ∫ ω in Y ⁻¹' S, G j ω ∂P' :=
    setIntegral_congr_ae (hY hSm) (by filter_upwards [hFG j] with ω h _; exact h)
  rw [setIntegral_map hSm (hFsm i).aestronglyMeasurable hY.aemeasurable,
    setIntegral_map hSm (hFsm j).aestronglyMeasurable hY.aemeasurable, e1, e2]
  obtain ⟨A', hA', hAA⟩ := bm_modnull (bm_G B i) (bm_bad B) (bm_bad_null B) _
    (hYf i hS)
  rw [setIntegral_congr_set hAA, setIntegral_congr_set hAA]
  exact (hGeq i j hij A' hA').symm
end Path
section Adm
open LevyStochCalc.Brownian
variable {Ω' : Type} [mΩ' : MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
theorem bm_min_sub {q : ℕ → ℝ} (hqm : Monotone q) (k : ℕ) (r : ℝ) :
    min (q (k + 1)) r - min (q k) r = bm_cl q k r - q k := by
  have hk : q k ≤ q (k + 1) := hqm (Nat.le_succ k)
  rcases le_total r (q k) with h | h
  · rw [min_eq_right (h.trans hk), min_eq_right h]
    simp [bm_cl, min_eq_right (h.trans hk), h]
  · simp only [bm_cl]
    rw [min_eq_left h, max_eq_right (le_min hk h)]
theorem bm_eval_meas_filt (P : Params N d) (t : Set.Icc (0 : ℝ) P.T) :
    Measurable[canonFilt P.T t] (fun ω : PathSpace P.T => ω t) := by
  refine Measurable.of_comap_le ?_
  show _ ≤ ⨆ (s : Set.Icc (0 : ℝ) P.T) (_ : s ≤ t),
    MeasurableSpace.comap (fun ω : PathSpace P.T => ω s) inferInstance
  exact le_iSup₂ (f := fun (s : Set.Icc (0 : ℝ) P.T) (_ : s ≤ t) =>
    MeasurableSpace.comap (fun ω : PathSpace P.T => ω s) inferInstance) t le_rfl
theorem bm_alpha_int (P : Params N d) (n : ℕ) (a : ℕ → Fin N → ℝ) (b : ℕ → Fin d → ℝ)
    (ha : ∀ k, a k ∈ EffA P) (hb : ∀ k, b k ∈ EffB P) (t : Set.Icc (0 : ℝ) P.T)
    (ω : PathSpace P.T) :
    (∫ s in (0 : ℝ)..(t : ℝ), ∑ i, (stepControl P n a b ha hb).α (clampT P s) ω i)
      = bm_cum P n (bm_e a) t :=
  bm_step_int P n (bm_e a) t.2.1 t.2.2
theorem bm_qv_eq (P : Params N d) (n : ℕ) (a : ℕ → Fin N → ℝ) (b : ℕ → Fin d → ℝ)
    (ha : ∀ k, a k ∈ EffA P) (hb : ∀ k, b k ∈ EffB P) (t : Set.Icc (0 : ℝ) P.T)
    (ω : PathSpace P.T) :
    qvIntegral P (stepControl P n a b ha hb) t ω = bm_cum P n (fun k => sigmaSq P (b k)) t :=
  bm_step_int P n (fun k => sigmaSq P (b k)) t.2.1 t.2.2
theorem bm_dc_eq (P : Params N d) (n : ℕ) (a : ℕ → Fin N → ℝ) (b : ℕ → Fin d → ℝ)
    (ha : ∀ k, a k ∈ EffA P) (hb : ∀ k, b k ∈ EffB P) (t : Set.Icc (0 : ℝ) P.T) :
    driftCompensated P (stepControl P n a b ha hb) t
      = fun ω => ω t - P.X0 + bm_cum P n (bm_e a) t := by
  funext ω
  unfold driftCompensated
  rw [bm_alpha_int]
theorem bm_dc_path (P : Params N d) (n : ℕ) (a : ℕ → Fin N → ℝ) (b : ℕ → Fin d → ℝ)
    (ha : ∀ k, a k ∈ EffA P) (hb : ∀ k, b k ∈ EffB P) (B : BrownianMotion P')
    (t : Set.Icc (0 : ℝ) P.T) {ω : Ω'} (h : ω ∉ bm_bad B) :
    driftCompensated P (stepControl P n a b ha hb) t (bm_path P n a b B ω)
      = bm_N B (bm_q P n) (bm_c P b) (2 ^ n) t ω := by
  rw [bm_dc_eq]
  beta_reduce
  rw [bm_path_apply, if_neg h]
  unfold bm_raw; ring
theorem bm_ae_not_bad (B : BrownianMotion P') : ∀ᵐ ω ∂P', ω ∉ bm_bad B :=
  ae_iff.2 (by simpa using bm_bad_null B)
omit [IsProbabilityMeasure P'] in
theorem bm_setInt (A : Set Ω') (hA : MeasurableSet A) (g : Ω' → ℝ) :
    ∫ ω in A, g ω ∂P' = ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω * g ω ∂P' := by
  rw [← integral_indicator hA]
  congr 1; funext ω
  by_cases h : ω ∈ A <;> simp [h]
theorem bm_ind_meas (B : BrownianMotion P') {w : ℝ} {A : Set Ω'} (hA : MeasurableSet[bm_G B w] A) :
    Measurable[bm_G B w] (A.indicator (fun _ => (1 : ℝ))) :=
  measurable_const.indicator hA
omit mΩ' [IsProbabilityMeasure P'] in
theorem bm_ind_bdd (A : Set Ω') (ω : Ω') : |A.indicator (fun _ => (1 : ℝ)) ω| ≤ 1 := by
  by_cases h : ω ∈ A <;> simp [h]
theorem bm_adm (P : Params N d) (n : ℕ) (a : ℕ → Fin N → ℝ) (b : ℕ → Fin d → ℝ)
    (ha : ∀ k, a k ∈ EffA P) (hb : ∀ k, b k ∈ EffB P) (B : BrownianMotion P') :
    IsAdmissible P (stepControl P n a b ha hb) (P'.map (bm_path P n a b B)) := by
  have hY := bm_path_meas P n a b B
  have hq0 := bm_q_nonneg P n
  have hqm := bm_q_mono P n
  have huu : ∀ k, 0 ≤ sigmaSq P (b k) := fun k =>
    Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (P.hε.le.trans ((hb k) j).1)
  have hNi : ∀ t : ℝ, Integrable (bm_N B (bm_q P n) (bm_c P b) (2 ^ n) t) P' := fun t =>
    (bm_N_memLp hq0 hqm B _ _ t).integrable (by norm_num)
  refine ⟨Measure.isProbabilityMeasure_map hY.aemeasurable, ?_, ?_, ?_⟩
  · 
    refine (ae_map_iff hY.aemeasurable
      (measurableSet_eq_fun ((bm_eval_meas_filt P (initT P)).mono ((canonFilt P.T).le _) le_rfl)
        measurable_const)).2 ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [bm_path_apply]
    split_ifs
    · rfl
    · have h0 : ((initT P : Set.Icc (0 : ℝ) P.T) : ℝ) = 0 := rfl
      simp only [bm_raw, bm_cum, bm_N, h0]
      simp [min_eq_right (hq0 _)]
  · 
    refine bm_mart P B _ hY (bm_path_filt P n a b B) _ (fun t => ?_)
      (fun t => bm_N B (bm_q P n) (bm_c P b) (2 ^ n) t) (fun t => ?_) (fun t => hNi t) ?_
    · rw [bm_dc_eq]
      exact (((bm_eval_meas_filt P t).sub_const _).add_const _).stronglyMeasurable
    · filter_upwards [bm_ae_not_bad B] with ω h
      exact bm_dc_path P n a b ha hb B t h
    · intro i j hij A hA
      have hAm : MeasurableSet A := bm_G_le B i A hA
      have hm := bm_N_mean hq0 hqm B (bm_c P b) (2 ^ n) (Subtype.coe_le_coe.2 hij)
        (A.indicator (fun _ => (1 : ℝ))) (bm_ind_meas B hA)
        (MemLp.of_bound (measurable_const.indicator hAm).aestronglyMeasurable 1
          (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using bm_ind_bdd A ω))
      rw [← sub_eq_zero, ← integral_sub (hNi j).integrableOn (hNi i).integrableOn,
        bm_setInt A hAm]
      exact hm
  · 
    refine bm_mart P B _ hY (bm_path_filt P n a b B) _ (fun t => ?_)
      (fun t ω => bm_N B (bm_q P n) (bm_c P b) (2 ^ n) t ω ^ 2
        - bm_cum P n (fun k => sigmaSq P (b k)) t) (fun t => ?_)
      (fun t => ((bm_N_memLp hq0 hqm B _ _ t).integrable_sq).sub (integrable_const _)) ?_
    · have e : (fun ω => driftCompensated P (stepControl P n a b ha hb) t ω ^ 2
          - qvIntegral P (stepControl P n a b ha hb) t ω)
          = fun ω => (ω t - P.X0 + bm_cum P n (bm_e a) t) ^ 2
            - bm_cum P n (fun k => sigmaSq P (b k)) t := by
        funext ω; rw [bm_dc_eq, bm_qv_eq]
      rw [e]
      exact ((((bm_eval_meas_filt P t).sub_const _).add_const _).pow_const 2
        |>.sub_const _).stronglyMeasurable
    · filter_upwards [bm_ae_not_bad B] with ω h
      show driftCompensated P (stepControl P n a b ha hb) t (bm_path P n a b B ω) ^ 2
          - qvIntegral P (stepControl P n a b ha hb) t (bm_path P n a b B ω) = _
      rw [bm_dc_path P n a b ha hb B t h, bm_qv_eq]
    · intro i j hij A hA
      have hAm : MeasurableSet A := bm_G_le B i A hA
      have hsq := bm_N_sq hq0 hqm B (bm_c P b) (2 ^ n) (Subtype.coe_le_coe.2 hij)
        (A.indicator (fun _ => (1 : ℝ))) (bm_ind_meas B hA) 1 (bm_ind_bdd A)
      have hU : ∑ k ∈ Finset.range (2 ^ n), bm_c P b k ^ 2
          * (bm_cl (bm_q P n) k j - bm_cl (bm_q P n) k i)
          = bm_cum P n (fun k => sigmaSq P (b k)) j
            - bm_cum P n (fun k => sigmaSq P (b k)) i := by
        unfold bm_cum
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [bm_c, Real.sq_sqrt (huu k), bm_min_sub hqm k j, bm_min_sub hqm k i]
        ring
      have hone : ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω ∂P' = P'.real A :=
        integral_indicator_one hAm
      rw [hU, hone] at hsq
      have hI : ∀ t : ℝ, Integrable (fun ω => bm_N B (bm_q P n) (bm_c P b) (2 ^ n) t ω ^ 2) P' :=
        fun t => (bm_N_memLp hq0 hqm B _ _ t).integrable_sq
      have key : ∀ t : ℝ, ∫ ω in A, (bm_N B (bm_q P n) (bm_c P b) (2 ^ n) t ω ^ 2
          - bm_cum P n (fun k => sigmaSq P (b k)) t) ∂P'
          = ∫ ω in A, bm_N B (bm_q P n) (bm_c P b) (2 ^ n) t ω ^ 2 ∂P'
            - P'.real A * bm_cum P n (fun k => sigmaSq P (b k)) t := fun t => by
        rw [integral_sub (hI t).integrableOn (integrable_const _).integrableOn,
          setIntegral_const, smul_eq_mul]
      have hdiff : ∫ ω in A, bm_N B (bm_q P n) (bm_c P b) (2 ^ n) j ω ^ 2 ∂P'
          - ∫ ω in A, bm_N B (bm_q P n) (bm_c P b) (2 ^ n) i ω ^ 2 ∂P'
          = P'.real A * (bm_cum P n (fun k => sigmaSq P (b k)) j
            - bm_cum P n (fun k => sigmaSq P (b k)) i) := by
        rw [← integral_sub (hI j).integrableOn (hI i).integrableOn, bm_setInt A hAm]
        exact hsq
      rw [key j, key i]
      linarith
end Adm
theorem exists_adm_step (P : Params N d) (n : ℕ) (a : ℕ → Fin N → ℝ) (b : ℕ → Fin d → ℝ)
    (ha : ∀ k, a k ∈ EffA P) (hb : ∀ k, b k ∈ EffB P) :
    ∃ Q : Measure (PathSpace P.T), IsAdmissible P (stepControl P n a b ha hb) Q := by
  obtain ⟨Ω', mΩ', P', hP', ⟨B⟩⟩ := LevyStochCalc.Brownian.BrownianMotion.exists_readable.{0}
  exact ⟨_, bm_adm P n a b ha hb B⟩
end DRX
end DemandResponse.SecondBest


