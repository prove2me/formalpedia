-- Prove2me | solution 1 for RecGaussColoring.Main.T15K.lemma_2_8_robust
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:31:26.391498+00:00
-- url     : https://prove2.me/submissions/4c1c7821-add2-4822-988e-f4e4d63b909b

import Definitions.hex_51.hex_34.Def_RecGaussColoring_T15K_Robust
import Theorems.hex_1b.hex_45.Thm_RecGaussColoring_Main_fact_2_3
import Theorems.hex_4a.hex_a1.Thm_RecGaussColoring_Main_lemma_2_1
import Theorems.hex_ba.hex_dc.Thm_RecGaussColoring_Main_lemma_2_5

open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace RecGaussColoring.Main.RK
open RecGaussColoring.Main RecGaussColoring.Main.T15K Cohen2019.Robust

/-! ## Gaussian facts -/

theorem map_inner_unit {d : ℕ} (w : Space d) (hw : ‖w‖ = 1) :
    (stdGaussian (Space d)).map (fun g => ⟪g, w⟫) = gaussianReal 0 1 := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (Space d)) ((innerSL ℝ w))
  have hf : (⇑(innerSL ℝ w) : Space d → ℝ) = fun g => ⟪g, w⟫ := by
    funext g; simp [innerSL_apply_apply, real_inner_comm]
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm, hw, hf] at h
  rw [h]
  simp

theorem prob_inner_ge {d : ℕ} (w : Space d) (hw : ‖w‖ = 1) (ε : ℝ) :
    gaussProb {g : Space d | ε ≤ ⟪g, w⟫} = PhiTail ε := by
  unfold gaussProb PhiTail Phi
  have hm : Measurable (fun g : Space d => ⟪g, w⟫) := by fun_prop
  have : {g : Space d | ε ≤ ⟪g, w⟫} = (fun g => ⟪g, w⟫) ⁻¹' Set.Ici ε := rfl
  rw [this, ← map_measureReal_apply hm measurableSet_Ici, map_inner_unit w hw]
  have h1 : (gaussianReal 0 1).real (Set.Ici ε) = (gaussianReal 0 1).real (Set.Ioi ε) := by
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
    simp only [measureReal_def]
    rw [measure_congr Ioi_ae_eq_Ici.symm]
  rw [h1, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]

theorem phiTail_le_exp (s : ℝ) (hs : 0 < s) : PhiTail s ≤ Real.exp (-s^2/2) :=
  (fact_2_3 s hs).2

/-- Upper tail of a single direction of norm at most `R`. -/
theorem prob_inner_ge_le {d : ℕ} (r : Space d) (R s : ℝ) (hR : 0 < R) (hr : ‖r‖ ≤ R) (hs : 0 < s) :
    gaussProb {g : Space d | s ≤ ⟪g, r⟫} ≤ Real.exp (-s^2/(2*R^2)) := by
  by_cases h0 : r = 0
  · have : {g : Space d | s ≤ ⟪g, r⟫} = ∅ := by
      ext g; simp [h0, not_le.2 hs]
    rw [this]; simp [gaussProb]; positivity
  have hn : 0 < ‖r‖ := norm_pos_iff.2 h0
  set w : Space d := ‖r‖⁻¹ • r
  have hw : ‖w‖ = 1 := by
    simp only [w, norm_smul, norm_inv, norm_norm]; field_simp
  have hset : {g : Space d | s ≤ ⟪g, r⟫} = {g : Space d | s / ‖r‖ ≤ ⟪g, w⟫} := by
    ext g; simp only [Set.mem_setOf_eq, w, real_inner_smul_right]
    rw [div_le_iff₀ hn]; constructor <;> intro h <;> nlinarith [inv_mul_cancel₀ hn.ne']
  rw [hset, prob_inner_ge w hw]
  refine (phiTail_le_exp _ (by positivity)).trans ?_
  apply Real.exp_le_exp.2
  rw [div_pow, neg_div, neg_div, neg_le_neg_iff, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : ‖r‖^2 ≤ R^2 := by gcongr
  nlinarith [sq_nonneg s]

/-- Negation invariance. -/
theorem gaussProb_neg {d : ℕ} (A : Set (Space d)) :
    gaussProb {g | -g ∈ A} = gaussProb A := by
  unfold gaussProb
  have h := stdGaussian_map (E := Space d) (LinearIsometryEquiv.neg ℝ (E := Space d))
  have h' : (stdGaussian (Space d)).map (MeasurableEquiv.neg (Space d)) = stdGaussian (Space d) := h
  conv_rhs => rw [← h']
  simp only [measureReal_def]
  rw [MeasurableEquiv.map_apply]
  rfl

/-- Union bound over a finset of events. -/
theorem gaussProb_biUnion_le {d : ℕ} {ι : Type*} (T : Finset ι) (E : ι → Set (Space d)) :
    gaussProb (⋃ i ∈ T, E i) ≤ ∑ i ∈ T, gaussProb (E i) := by
  unfold gaussProb
  exact measureReal_biUnion_finset_le T E

theorem gaussProb_mono {d : ℕ} {A B : Set (Space d)} (h : A ⊆ B) : gaussProb A ≤ gaussProb B := by
  unfold gaussProb; exact measureReal_mono h

theorem gaussProb_le_one {d : ℕ} (A : Set (Space d)) : gaussProb A ≤ 1 := by
  unfold gaussProb; exact measureReal_le_one

end RecGaussColoring.Main.RK


open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace RecGaussColoring.Main.RK
open RecGaussColoring.Main RecGaussColoring.Main.T15K Cohen2019.Robust

variable {n d : ℕ}

/-- normalized direction from `j` back to the root `i`. -/
def zdir (v : Fin n → Space d) (i j : Fin n) : Space d :=
  (1 / Real.sqrt (1 - ⟪v i, v j⟫^2)) • (v i - ⟪v i, v j⟫ • v j)

/-- type of the extension `j → k` (robust: normalized edge direction). -/
def typ (v : Fin n → Space d) (i j k : Fin n) : ℝ := ⟪normalizedDirection v j k, zdir v i j⟫

/-- projected edge direction. -/
def rdir (v : Fin n → Space d) (i j k : Fin n) : Space d :=
  projectOff (zdir v i j) (normalizedDirection v j k)

/-- the coefficient `√(1-⟪v_j,v_k⟫²)` (equal to `√3/2` for a strict coloring). -/
def bco (v : Fin n → Space d) (j k : Fin n) : ℝ := Real.sqrt (1 - ⟪v j, v k⟫^2)

/-- the coefficient of `-x` in the decomposition (equal to `transA` for a strict coloring). -/
def coefA (v : Fin n → Space d) (i j k : Fin n) : ℝ :=
  bco v j k * ⟪v i, v j⟫ * typ v i j k - ⟪v j, v k⟫ * Real.sqrt (1 - ⟪v i, v j⟫^2)

section
variable (v : Fin n → Space d) (i j k : Fin n)

lemma sqrt3_ne : Real.sqrt 3 ≠ 0 := by positivity

lemma norm_normalizedDirection (v : Fin n → Space d) (i j : Fin n) (hi : ‖v i‖ = 1)
    (hj : ‖v j‖ = 1) (ha : |⟪v i, v j⟫| < 1) : ‖normalizedDirection v i j‖ = 1 := by
  have ha2 : ⟪v i, v j⟫^2 < 1 := by have := abs_lt.1 ha; nlinarith
  have hp : 0 < Real.sqrt (1 - ⟪v i, v j⟫^2) := Real.sqrt_pos.2 (by linarith)
  have hp2 : Real.sqrt (1 - ⟪v i, v j⟫^2) ^ 2 = 1 - ⟪v i, v j⟫^2 := Real.sq_sqrt (by linarith)
  have hii : ⟪v i, v i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hi]; norm_num
  have hjj : ⟪v j, v j⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hj]; norm_num
  have hsq : ‖normalizedDirection v i j‖^2 = 1 := by
    unfold normalizedDirection
    rw [← real_inner_self_eq_norm_sq]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      hii, hjj, real_inner_comm (v i) (v j)]
    field_simp
    rw [hp2]; ring
  nlinarith [norm_nonneg (normalizedDirection v i j), sq_nonneg (‖normalizedDirection v i j‖ - 1)]


lemma nd_eq (hj : ‖v j‖ = 1) (hjk : |⟪v j, v k⟫| < 1) :
    v k = bco v j k • normalizedDirection v j k + ⟪v j, v k⟫ • v j := by
  have ha2 : ⟪v j, v k⟫^2 < 1 := by have := abs_lt.1 hjk; nlinarith
  have hp : 0 < Real.sqrt (1 - ⟪v j, v k⟫^2) := Real.sqrt_pos.2 (by linarith)
  unfold normalizedDirection bco
  rw [smul_smul, mul_one_div_cancel hp.ne', one_smul]; module

lemma nd_orth (hj : ‖v j‖ = 1) : ⟪normalizedDirection v j k, v j⟫ = 0 := by
  have hjj : ⟪v j, v j⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hj]; norm_num
  unfold normalizedDirection
  simp only [real_inner_smul_left, inner_sub_left, hjj, real_inner_comm (v j) (v k)]
  ring

end

/-- Bundled algebraic facts for an extension `j → k` from root `i`. -/
structure ExtFacts (v : Fin n → Space d) (i j k : Fin n) : Prop where
  ynorm : |typ v i j k| ≤ 1
  rnorm : ‖rdir v i j k‖^2 = 1 - (typ v i j k)^2
  rorth : ⟪rdir v i j k, normalizedDirection v i j⟫ = 0
  corr : ⟪v i, v k⟫ = ⟪v j, v k⟫ * ⟪v i, v j⟫ +
    bco v j k * Real.sqrt (1 - ⟪v i, v j⟫^2) * typ v i j k
  decomp : v k - ⟪v i, v k⟫ • v i =
    (-(coefA v i j k)) • normalizedDirection v i j + bco v j k • rdir v i j k
  znorm : ‖zdir v i j‖ = 1
  enorm : ‖normalizedDirection v j k‖ = 1
  rdef : rdir v i j k = projectOff (zdir v i j) (normalizedDirection v j k)

theorem ext_alg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (vi vj vk x z u r : E) (a p y a' b : ℝ)
    (hii : ⟪vi, vi⟫ = 1) (hjj : ⟪vj, vj⟫ = 1) (ha : ⟪vi, vj⟫ = a)
    (hp : 0 < p) (hp2 : p^2 = 1 - a^2)
    (hx : x = (1/p) • (vj - a • vi)) (hz : z = (1/p) • (vi - a • vj))
    (huj : ⟪u, vj⟫ = 0) (huu : ‖u‖ = 1) (hvk : vk = b • u + a' • vj)
    (hy : y = ⟪u, z⟫) (hr : r = u - y • z) :
    |y| ≤ 1 ∧ ‖r‖^2 = 1 - y^2 ∧ ⟪r, x⟫ = 0 ∧ ⟪vi, vk⟫ = a' * a + b * p * y ∧
    vk - ⟪vi, vk⟫ • vi = (a' * p - b * a * y) • x + b • r ∧
    ‖z‖ = 1 := by
  have hpa : (1:ℝ) = p*p + a*a := by nlinarith
  have hji : ⟪vj, vi⟫ = a := by rw [real_inner_comm]; exact ha
  have hvj : vj = a • vi + p • x := by
    rw [hx, smul_smul, mul_one_div_cancel hp.ne', one_smul]; module
  have hz' : z = p • vi - a • x := by
    have e : vi - a • vj = p • (p • vi - a • x) := by
      rw [hvj]; linear_combination (norm := module) hpa • vi
    rw [hz, e, smul_smul, one_div_mul_cancel hp.ne', one_smul]
  have hvi : vi = a • vj + p • z := by
    rw [hz', hvj]; linear_combination (norm := module) hpa • vi
  have hx2 : x = p • vj - a • z := by
    rw [hz', hvj]; linear_combination (norm := module) hpa • x
  have hxi : ⟪x, vi⟫ = 0 := by
    rw [hx, real_inner_smul_left, inner_sub_left, real_inner_smul_left, hji, hii]; ring
  have hix : ⟪vi, x⟫ = 0 := by rw [real_inner_comm]; exact hxi
  have hxx : ⟪x, x⟫ = 1 := by
    have h1 : ⟪vj, vj⟫ = ⟪a • vi + p • x, a • vi + p • x⟫ := by rw [← hvj]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hii, hxi, hix, hjj] at h1
    have : p^2 * (⟪x, x⟫ - 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · nlinarith
    · linarith
  have hzi : ⟪z, vi⟫ = p := by
    rw [hz', inner_sub_left, real_inner_smul_left, real_inner_smul_left, hii, hxi]; ring
  have hzx : ⟪z, x⟫ = -a := by
    rw [hz', inner_sub_left, real_inner_smul_left, real_inner_smul_left, hix, hxx]; ring
  have hzz : ⟪z, z⟫ = 1 := by
    have : ⟪z, z⟫ = ⟪z, p • vi - a • x⟫ := by rw [← hz']
    rw [this, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hzi, hzx]
    nlinarith
  have hzj : ⟪z, vj⟫ = 0 := by
    rw [hvj, inner_add_right, real_inner_smul_right, real_inner_smul_right, hzi, hzx]; ring
  have huu' : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, huu]; norm_num
  have hznorm : ‖z‖ = 1 := by
    have : ‖z‖^2 = 1 := by rw [← real_inner_self_eq_norm_sq, hzz]
    nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]
  have hiu : ⟪vi, u⟫ = p * y := by
    rw [hvi, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm u vj, huj, real_inner_comm u z, ← hy]; ring
  have hcorr : ⟪vi, vk⟫ = a' * a + b * p * y := by
    rw [hvk, inner_add_right, real_inner_smul_right, real_inner_smul_right, hiu, ha]; ring
  refine ⟨?_, ?_, ?_, hcorr, ?_, hznorm⟩
  · rw [hy]
    calc |⟪u, z⟫| ≤ ‖u‖ * ‖z‖ := abs_real_inner_le_norm u z
      _ = 1 := by rw [huu, hznorm, one_mul]
  · rw [hr, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      huu', hzz]
    rw [show ⟪z, u⟫ = y by rw [hy, real_inner_comm], show ⟪u, z⟫ = y by rw [hy]]
    ring
  · rw [hr, hx2]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      huj, hzj, hzz, ← hy]
    ring
  · rw [hcorr, hvk]
    have e1 : b • u + a' • vj = b • (u - y • z) + (b * y) • z + a' • vj := by
      rw [smul_sub, smul_smul]; module
    rw [e1, ← hr, hz', hvj]
    module

theorem extFacts (v : Fin n → Space d) (i j k : Fin n)
    (hi : ‖v i‖ = 1) (hj : ‖v j‖ = 1) (hk : ‖v k‖ = 1) (hjk : |⟪v j, v k⟫| < 1)
    (ha : |⟪v i, v j⟫| < 1) : ExtFacts v i j k := by
  have ha2 : ⟪v i, v j⟫^2 < 1 := by
    have := abs_lt.1 ha; nlinarith
  have hp : 0 < Real.sqrt (1 - ⟪v i, v j⟫^2) := Real.sqrt_pos.2 (by linarith)
  have hp2 : Real.sqrt (1 - ⟪v i, v j⟫^2) ^ 2 = 1 - ⟪v i, v j⟫^2 := Real.sq_sqrt (by linarith)
  have hii : ⟪v i, v i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hi]; norm_num
  have hjj : ⟪v j, v j⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hj]; norm_num
  have hen := norm_normalizedDirection v j k hj hk hjk
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ext_alg (v i) (v j) (v k) (normalizedDirection v i j)
    (zdir v i j) (normalizedDirection v j k) (rdir v i j k) ⟪v i, v j⟫ (Real.sqrt (1 - ⟪v i, v j⟫^2))
    (typ v i j k) ⟪v j, v k⟫ (bco v j k) hii hjj rfl hp hp2 rfl rfl (nd_orth v j k hj) hen
    (nd_eq v j k hj hjk) rfl rfl
  refine ⟨h1, h2, h3, h4, ?_, h6, hen, rfl⟩
  rw [h5]; unfold coefA; congr 1; ring

/-- the inner product of a Gaussian vector with the new normalized direction. -/
theorem inner_new_dir (v : Fin n → Space d) (i j k : Fin n) (h : ExtFacts v i j k) (g : Space d) :
    ⟪g, normalizedDirection v i k⟫ =
      (1 / Real.sqrt (1 - ⟪v i, v k⟫^2)) *
        (coefA v i j k * ⟪g, -normalizedDirection v i j⟫ +
          bco v j k * ⟪g, rdir v i j k⟫) := by
  unfold normalizedDirection
  rw [real_inner_smul_right]
  congr 1
  have := h.decomp
  unfold normalizedDirection at this
  rw [this]
  simp only [inner_add_right, real_inner_smul_right, inner_neg_right]
  ring

end RecGaussColoring.Main.RK


open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace RecGaussColoring.Main.RK
open RecGaussColoring.Main RecGaussColoring.Main.T15K Cohen2019.Robust

/-- endpoints of the `m`-th of `M` consecutive closed intervals of `[-1,1]`. -/
def ilo (M m : ℕ) : ℝ := -1 + 2 * (m : ℝ) / M
def ihi (M m : ℕ) : ℝ := -1 + 2 * ((m : ℝ) + 1) / M

def idx (M : ℕ) (y : ℝ) : ℕ := min ⌊(y + 1) * M / 2⌋₊ (M - 1)

lemma ihi_sub_ilo (M m : ℕ) : ihi M m - ilo M m = 2 / M := by
  unfold ihi ilo; ring

lemma idx_spec (M : ℕ) (hM : 0 < M) (y : ℝ) (hy : |y| ≤ 1) :
    idx M y < M ∧ ilo M (idx M y) ≤ y ∧ y ≤ ihi M (idx M y) := by
  have hy1 := abs_le.1 hy
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  set q := (y + 1) * M / 2 with hq
  have hq0 : 0 ≤ q := by
    rw [hq]; have : 0 ≤ y + 1 := by linarith
    positivity
  have hqM : q ≤ M := by rw [hq]; nlinarith
  refine ⟨by unfold idx; omega, ?_, ?_⟩
  · unfold ilo idx
    have h1 : ((min ⌊q⌋₊ (M - 1) : ℕ) : ℝ) ≤ q :=
      le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le hq0)
    rw [← hq]
    rw [show -1 + 2 * ((min ⌊q⌋₊ (M - 1) : ℕ) : ℝ) / M ≤ y ↔
        2 * ((min ⌊q⌋₊ (M - 1) : ℕ) : ℝ) / M ≤ y + 1 by constructor <;> intro h <;> linarith,
      div_le_iff₀ hMr]
    rw [hq] at h1; nlinarith
  · unfold ihi idx
    rw [← hq]
    have h2 : q ≤ ((min ⌊q⌋₊ (M - 1) : ℕ) : ℝ) + 1 := by
      rcases le_total ⌊q⌋₊ (M - 1) with h | h
      · rw [min_eq_left h]; exact (Nat.lt_floor_add_one q).le
      · rw [min_eq_right h]
        have : ((M - 1 : ℕ) : ℝ) = (M:ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [this]; linarith
    rw [show y ≤ -1 + 2 * (((min ⌊q⌋₊ (M - 1) : ℕ) : ℝ) + 1) / M ↔
        y + 1 ≤ 2 * (((min ⌊q⌋₊ (M - 1) : ℕ) : ℝ) + 1) / M by constructor <;> intro h <;> linarith,
      le_div_iff₀ hMr]
    rw [hq] at h2; nlinarith

/-- Pigeonhole for Gaussian probabilities of finite unions. -/
theorem pigeon {d : ℕ} {ι : Type*} (T : Finset ι) (E : ι → Set (Space d)) (m : ι → ℕ) (M : ℕ)
    (hM : 0 < M) (hm : ∀ i ∈ T, m i < M) (δ : ℝ) (h : δ ≤ gaussProb (⋃ i ∈ T, E i)) :
    ∃ m0 < M, δ / M ≤ gaussProb (⋃ i ∈ T.filter (fun i => m i = m0), E i) := by
  by_contra hcon
  push Not at hcon
  have hsub : (⋃ i ∈ T, E i) ⊆ ⋃ m0 ∈ Finset.range M, ⋃ i ∈ T.filter (fun i => m i = m0), E i := by
    intro g hg
    simp only [Set.mem_iUnion] at hg ⊢
    obtain ⟨i, hi, hgi⟩ := hg
    exact ⟨m i, Finset.mem_range.2 (hm i hi), i, Finset.mem_filter.2 ⟨hi, rfl⟩, hgi⟩
  have h1 := (gaussProb_mono hsub).trans (gaussProb_biUnion_le _ _)
  have h2 : ∑ m0 ∈ Finset.range M, gaussProb (⋃ i ∈ T.filter (fun i => m i = m0), E i) <
      ∑ _m0 ∈ Finset.range M, δ / M := by
    apply Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 hM⟩
    intro m0 hm0; exact hcon m0 (Finset.mem_range.1 hm0)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have hMr : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [mul_div_cancel₀ _ hMr] at h2
  linarith

lemma cover_event_eq {d : ℕ} {ι : Type*} (T : Finset ι) (f : ι → Space d) (s : ℝ) :
    {g : Space d | ∃ x ∈ T.image f, s ≤ ⟪g, x⟫} = ⋃ i ∈ T, {g | s ≤ ⟪g, f i⟫} := by
  ext g; simp

lemma cover_event_eq' {d : ℕ} {ι : Type*} (T : Finset ι) (f : ι → Space d) (s : ℝ) :
    {g : Space d | ∃ i ∈ T, s ≤ ⟪g, f i⟫} = ⋃ i ∈ T, {g | s ≤ ⟪g, f i⟫} := by
  ext g; simp

variable {I : Graph3} {d : ℕ}

/-- the neighbours of `j` in `W` whose type lies in `[lo, hi]`. -/
def Nb (I : Graph3) (v : Fin I.n → Space d) (W : Finset (Fin I.n)) (i j : Fin I.n) (lo hi : ℝ) :
    Finset (Fin I.n) := by
  classical exact W.filter (fun k => I.G.Adj j k ∧ typ v i j k ∈ Set.Icc lo hi)

lemma mem_Nb {v : Fin I.n → Space d} {W : Finset (Fin I.n)} {i j k : Fin I.n} {lo hi : ℝ} :
    k ∈ Nb I v W i j lo hi ↔ k ∈ W ∧ I.G.Adj j k ∧ typ v i j k ∈ Set.Icc lo hi := by
  classical
  unfold Nb; simp only [Finset.mem_filter]

/-- Double pigeonhole selection (interval selection in the proofs of Lemmas 2.7 and 2.8). -/
theorem select (v : Fin I.n → Space d) (W S : Finset (Fin I.n)) (i : Fin I.n) (M : ℕ) (hM : 0 < M)
    (t s δ : ℝ)
    (hloc : ∀ j ∈ S, IsCover (robustDirections I v W j) (Real.sqrt 3 * t) (1/8))
    (htyp : ∀ j ∈ S, ∀ k ∈ W, I.G.Adj j k → |typ v i j k| ≤ 1)
    (hout : δ ≤ gaussProb {g | ∃ j ∈ S, s ≤ ⟪g, -normalizedDirection v i j⟫}) :
    ∃ m < M, ∃ Smid ⊆ S,
      δ / M ≤ gaussProb {g | ∃ j ∈ Smid, s ≤ ⟪g, -normalizedDirection v i j⟫} ∧
      ∀ j ∈ Smid, 1 / (8 * M) ≤ gaussProb {g | ∃ k ∈ Nb I v W i j (ilo M m) (ihi M m),
        Real.sqrt 3 * t ≤ ⟪g, normalizedDirection v j k⟫} := by
  classical
  -- inner selection for each j
  have hin : ∀ j ∈ S, ∃ m0 < M, 1 / (8 * M) ≤ gaussProb {g | ∃ k ∈ Nb I v W i j (ilo M m0) (ihi M m0),
        Real.sqrt 3 * t ≤ ⟪g, normalizedDirection v j k⟫} := by
    intro j hj
    have hc := hloc j hj
    unfold IsCover robustDirections at hc
    rw [cover_event_eq] at hc
    obtain ⟨m0, hm0, hp⟩ := pigeon (W.filter fun k => I.G.Adj j k)
      (fun k => {g | Real.sqrt 3 * t ≤ ⟪g, normalizedDirection v j k⟫}) (fun k => idx M (typ v i j k)) M hM
      (fun k hk => (idx_spec M hM _ (htyp j hj k (Finset.mem_filter.1 hk).1
        (Finset.mem_filter.1 hk).2)).1) _ hc
    refine ⟨m0, hm0, ?_⟩
    rw [cover_event_eq']
    refine le_trans (by rw [div_div]) (hp.trans (gaussProb_mono ?_))
    intro g hg
    simp only [Set.mem_iUnion, Finset.mem_filter] at hg ⊢
    obtain ⟨k, ⟨⟨hkW, hadj⟩, hidx⟩, hgk⟩ := hg
    have hsp := idx_spec M hM _ (htyp j hj k hkW hadj)
    refine ⟨k, mem_Nb.2 ⟨hkW, hadj, ?_⟩, hgk⟩
    rw [← hidx]; exact ⟨hsp.2.1, hsp.2.2⟩
  choose! mj hmjM hmj using hin
  rw [cover_event_eq'] at hout
  obtain ⟨m0, hm0, hp⟩ := pigeon S (fun j => {g | s ≤ ⟪g, -normalizedDirection v i j⟫}) mj M hM
    hmjM δ hout
  refine ⟨m0, hm0, S.filter (fun j => mj j = m0), Finset.filter_subset _ _, ?_, ?_⟩
  · rw [cover_event_eq']; exact hp
  · intro j hj
    obtain ⟨hjS, hjm⟩ := Finset.mem_filter.1 hj
    have := hmj j hjS
    rw [hjm] at this; exact this

end RecGaussColoring.Main.RK


open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace RecGaussColoring.Main.RK
open RecGaussColoring.Main RecGaussColoring.Main.T15K Cohen2019.Robust

lemma phiTail_antitone : Antitone PhiTail := by
  intro x y hxy
  unfold PhiTail Phi
  have := (cdf (gaussianReal 0 1)).mono hxy
  linarith

lemma phiTail_pos_of_pos (x : ℝ) (hx : 0 < x) : 0 < PhiTail x := by
  have := (fact_2_3 x hx).1
  refine lt_of_lt_of_le ?_ this
  positivity

lemma phiTail_pos (x : ℝ) : 0 < PhiTail x := by
  rcases lt_or_ge 0 x with h | h
  · exact phiTail_pos_of_pos x h
  · exact lt_of_lt_of_le (phiTail_pos_of_pos 1 one_pos) (phiTail_antitone (by linarith))

lemma tendsto_of_phiTail (t : ℕ → ℝ) (hP : Tendsto (fun k => PhiTail (t k)) atTop (𝓝 0)) :
    Tendsto t atTop atTop := by
  rw [tendsto_atTop]
  intro T
  have hpos := phiTail_pos T
  filter_upwards [hP.eventually (gt_mem_nhds hpos)] with k hk
  by_contra hlt
  push Not at hlt
  have := phiTail_antitone hlt.le
  linarith

/-- the logarithmic correction in the Gaussian lower tail bound. -/
def hfun (t : ℝ) : ℝ := Real.log (Real.sqrt (2 * Real.pi) * (1 + t^2) / t)

lemma hfun_pos (t : ℝ) (ht : 0 < t) : 0 < hfun t := by
  unfold hfun
  apply Real.log_pos
  rw [lt_div_iff₀ ht]
  have h1 : 1 < Real.sqrt (2 * Real.pi) := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_three])
  have h2 : t ≤ 1 + t^2 := by nlinarith [sq_nonneg (t - 1)]
  nlinarith

lemma logn_le (c : ℝ) (hc : 0 ≤ c) (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : 0 < t)
    (h : PhiTail t = (n : ℝ)^(-1/(5+3*c))) :
    Real.log n ≤ (5 + 3*c) * (t^2/2 + hfun t) := by
  have hlow := (fact_2_3 t ht).1
  rw [h] at hlow
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hL : 0 < t / (1 + t^2) * (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-t^2/2) := by positivity
  have hlog := Real.log_le_log hL hlow
  rw [Real.log_rpow hn0, Real.log_mul (by positivity) (by positivity), Real.log_exp] at hlog
  have e : Real.log (t / (1 + t^2) * (1 / Real.sqrt (2 * Real.pi))) = - hfun t := by
    unfold hfun
    rw [← Real.log_inv]; congr 1; field_simp
  rw [e] at hlog
  have h53 : (0:ℝ) < 5 + 3*c := by linarith
  have : -1 / (5 + 3*c) * Real.log n = -(Real.log n / (5 + 3*c)) := by ring
  rw [this] at hlog
  have : Real.log n / (5 + 3*c) ≤ t^2/2 + hfun t := by linarith
  rwa [div_le_iff₀ h53, mul_comm] at this

lemma tendsto_log_div_sq : Tendsto (fun x : ℝ => Real.log x / x^2) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by simpa using h
  have h3 : Tendsto (fun x : ℝ => (Real.log x / x) * (1 / x)) atTop (𝓝 (0 * 0)) :=
    h2.mul (tendsto_const_nhds.div_atTop tendsto_id)
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  field_simp

lemma tendsto_logsq_div_sq : Tendsto (fun x : ℝ => (Real.log x)^2 / x^2) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by simpa using h
  have := h2.pow 2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
  refine this.congr' ?_
  filter_upwards with x
  rw [div_pow]

lemma hfun_le (t : ℝ) (ht : 1 ≤ t) : hfun t ≤ Real.log (2 * Real.sqrt (2 * Real.pi)) + Real.log t := by
  unfold hfun
  have ht0 : 0 < t := by linarith
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  rw [div_le_iff₀ ht0]
  have : 1 + t^2 ≤ 2 * t * t := by nlinarith
  have hs : 0 < Real.sqrt (2 * Real.pi) := by positivity
  nlinarith

lemma tendsto_hfun : Tendsto (fun x : ℝ => hfun x / x^2) atTop (𝓝 0) := by
  set K := Real.log (2 * Real.sqrt (2 * Real.pi))
  have hup : Tendsto (fun x : ℝ => K / x^2 + Real.log x / x^2) atTop (𝓝 (0 + 0)) :=
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)).add tendsto_log_div_sq
  rw [add_zero] at hup
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact (div_pos (hfun_pos x hx) (by positivity)).le
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    rw [← add_div]
    exact div_le_div_of_nonneg_right (hfun_le x hx) (by positivity)

/-- number of type intervals. -/
def Mq (t : ℝ) : ℕ := ⌈2 * (Real.log t)^2⌉₊ + 1

lemma Mq_pos (t : ℝ) : 0 < Mq t := by unfold Mq; omega

lemma Mq_le (t : ℝ) : (Mq t : ℝ) ≤ 2 * (Real.log t)^2 + 2 := by
  unfold Mq
  push_cast
  have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 2 * (Real.log t)^2 by positivity)
  linarith

lemma Mq_ge (t : ℝ) : 2 * (Real.log t)^2 ≤ (Mq t : ℝ) := by
  unfold Mq; push_cast
  have := Nat.le_ceil (2 * (Real.log t)^2)
  linarith

lemma width_le (t : ℝ) (ht : 1 < t) : 2 / (Mq t : ℝ) ≤ (Real.log t)^(-2 : ℤ) := by
  have hl : 0 < Real.log t := Real.log_pos ht
  rw [zpow_neg, zpow_ofNat, div_le_iff₀ (by exact_mod_cast Mq_pos t)]
  have := Mq_ge t
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  nlinarith

lemma tendsto_Mq_div : Tendsto (fun x : ℝ => (Mq x : ℝ) / x^2) atTop (𝓝 0) := by
  have hup : Tendsto (fun x : ℝ => 2 * ((Real.log x)^2 / x^2) + 2 / x^2) atTop (𝓝 (2 * 0 + 0)) :=
    (tendsto_logsq_div_sq.const_mul 2).add (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
  rw [mul_zero, add_zero] at hup
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · filter_upwards with x; positivity
  · filter_upwards with x
    rw [mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right (Mq_le x) (by positivity)

lemma tendsto_Mq : Tendsto (fun x : ℝ => (Mq x : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono Mq_ge
  apply Tendsto.const_mul_atTop (by norm_num)
  exact (tendsto_pow_atTop two_ne_zero).comp Real.tendsto_log_atTop

/-- `log (C * M) / t² → 0`. -/
lemma tendsto_logM_div (C : ℝ) (hC : 1 ≤ C) :
    Tendsto (fun x : ℝ => Real.log (C * Mq x) / x^2) atTop (𝓝 0) := by
  have hup := tendsto_Mq_div.const_mul C
  rw [mul_zero] at hup
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · filter_upwards with x
    apply div_nonneg _ (by positivity)
    apply Real.log_nonneg
    have : (1:ℝ) ≤ Mq x := by exact_mod_cast Mq_pos x
    nlinarith
  · filter_upwards with x
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : (0:ℝ) < Mq x := by exact_mod_cast Mq_pos x
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)

/-- the projection loss `ε = √(2 log (32 M))`. -/
def epsq (t : ℝ) : ℝ := Real.sqrt (2 * Real.log (32 * Mq t))

lemma epsq_pos (t : ℝ) : 0 < epsq t := by
  unfold epsq
  apply Real.sqrt_pos.2
  have : (1:ℝ) ≤ Mq t := by exact_mod_cast Mq_pos t
  have := Real.log_pos (show (1:ℝ) < 32 * Mq t by linarith)
  linarith

lemma exp_epsq (t : ℝ) : Real.exp (-(epsq t)^2/2) = 1 / (32 * Mq t) := by
  unfold epsq
  have : (1:ℝ) ≤ Mq t := by exact_mod_cast Mq_pos t
  rw [Real.sq_sqrt (by have := Real.log_pos (show (1:ℝ) < 32 * Mq t by linarith); linarith)]
  rw [show -(2 * Real.log (32 * Mq t)) / 2 = -Real.log (32 * Mq t) by ring, Real.exp_neg,
    Real.exp_log (by positivity), one_div]

lemma tendsto_epsq_div : Tendsto (fun x : ℝ => epsq x / x) atTop (𝓝 0) := by
  have h := (tendsto_logM_div 32 (by norm_num)).const_mul 2
  rw [mul_zero] at h
  have h2 := h.sqrt
  rw [Real.sqrt_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  unfold epsq
  rw [mul_div_assoc', Real.sqrt_div' _ (by positivity), Real.sqrt_sq hx.le]

end RecGaussColoring.Main.RK


open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace RecGaussColoring.Main.RK
open RecGaussColoring.Main RecGaussColoring.Main.T15K Cohen2019.Robust

lemma sqrt_add_le' (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt hx
  have h2 := Real.sq_sqrt hy
  nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y, mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

lemma abs_sqrt_sub_sqrt_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt |x - y| := by
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.sqrt_le_sqrt h)), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 h)]
    have := sqrt_add_le' x (y - x) hx (by linarith)
    rw [add_sub_cancel] at this; linarith
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.sqrt_le_sqrt h)), abs_of_nonneg (sub_nonneg.2 h)]
    have := sqrt_add_le' y (x - y) hy (by linarith)
    rw [add_sub_cancel] at this; linarith

/-- `|√(1-a²) - √(1-b²)| ≤ √(2|a-b|)` for `|a|,|b| ≤ 1`. -/
lemma sqrt_one_sub_sq_lip (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |Real.sqrt (1 - a^2) - Real.sqrt (1 - b^2)| ≤ Real.sqrt (2 * |a - b|) := by
  have ha2 : a^2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
  have hb2 : b^2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg b]
  refine (abs_sqrt_sub_sqrt_le _ _ (by linarith) (by linarith)).trans (Real.sqrt_le_sqrt ?_)
  rw [show 1 - a^2 - (1 - b^2) = (b - a) * (b + a) by ring, abs_mul, abs_sub_comm]
  have : |b + a| ≤ 2 := (abs_add_le b a).trans (by linarith)
  nlinarith [abs_nonneg (a - b)]

/-- clamping onto `[-T, T]`. -/
def clampT (T x : ℝ) : ℝ := max (-T) (min T x)

lemma clampT_abs (T x : ℝ) (hT : 0 ≤ T) : |clampT T x| ≤ T := by
  unfold clampT; rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

lemma clampT_mem (T x : ℝ) (hT : 0 ≤ T) : clampT T x ∈ Set.Icc (-T) T :=
  abs_le.1 (clampT_abs T x hT)

lemma abs_clampT_le (T x : ℝ) (hT : 0 ≤ T) : |clampT T x| ≤ |x| := by
  unfold clampT
  rcases le_total x T with h1 | h1 <;> rcases le_total (-T) x with h2 | h2
  · rw [min_eq_right h1, max_eq_right h2]
  · rw [min_eq_right h1, max_eq_left (by linarith), abs_neg, abs_of_nonneg hT,
      abs_of_nonpos (by linarith)]; linarith
  · rw [min_eq_left h1, max_eq_right (by linarith), abs_of_nonneg hT, abs_of_nonneg (by linarith)]
    exact h1
  · have hT0 : T = 0 := by linarith
    have hx0 : x = 0 := by linarith
    subst hT0; subst hx0; simp

lemma sub_clampT_le (T x : ℝ) (hT : 0 ≤ T) : |x - clampT T x| ≤ max (|x| - T) 0 := by
  unfold clampT
  rcases le_total x T with h1 | h1 <;> rcases le_total (-T) x with h2 | h2
  · rw [min_eq_right h1, max_eq_right h2, sub_self, abs_zero]; exact le_max_right _ _
  · rw [min_eq_right h1, max_eq_left (by linarith), abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    exact le_max_of_le_left (by linarith)
  · rw [min_eq_left h1, max_eq_right (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    exact le_max_of_le_left (by linarith)
  · have hT0 : T = 0 := by linarith
    have hx0 : x = 0 := by linarith
    subst hT0; subst hx0; simp

/-- if `|z - x| ≤ w` then `|clampT T x| ≤ |z| + w`. -/
lemma abs_clampT_le_of_near (T x z w : ℝ) (hT : 0 ≤ T) (h : |z - x| ≤ w) :
    |clampT T x| ≤ |z| + w := by
  have := abs_clampT_le T x hT
  have h2 : |x| ≤ |z| + |z - x| := by
    calc |x| = |z - (z - x)| := by ring_nf
      _ ≤ |z| + |z - x| := abs_sub _ _
  linarith

section params
variable (c : ℝ)

lemma corrBound_sq (hc : 0 < c) : corrBound c ^ 2 = (1 + 4*c) / (4 * (1 + c)) := by
  unfold corrBound
  rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp; norm_num

lemma typeBound_sq (hc : 0 < c) : typeBound c ^ 2 = c / (1 + c) := by
  unfold typeBound; rw [Real.sq_sqrt (by positivity)]

lemma corrBound_nonneg : 0 ≤ corrBound c := by unfold corrBound; positivity
lemma typeBound_nonneg : 0 ≤ typeBound c := by unfold typeBound; positivity

lemma corrBound_lt_one (hc : 0 < c) : corrBound c < 1 := by
  have h := corrBound_sq c hc
  have h0 := corrBound_nonneg c
  have : corrBound c ^ 2 < 1 := by
    rw [h, div_lt_one (by positivity)]; linarith
  nlinarith

lemma typeBound_lt_one (hc : 0 < c) : typeBound c < 1 := by
  have h := typeBound_sq c hc
  have h0 := typeBound_nonneg c
  have : typeBound c ^ 2 < 1 := by
    rw [h, div_lt_one (by positivity)]; linarith
  nlinarith

/-- `A² + B² = 1/4 + 3y²/4`. -/
lemma transAB_sq (a y : ℝ) (ha : a^2 ≤ 1) :
    transA a y ^ 2 + transB a y ^ 2 = 1/4 + 3/4 * y^2 := by
  unfold transA transB
  have h1 := Real.sq_sqrt (show (0:ℝ) ≤ 1 - a^2 by linarith)
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  ring_nf
  rw [h1, h3]; ring

lemma abs_transB_le (hc : 0 < c) (a y : ℝ) (ha : |a| ≤ corrBound c) (hy : |y| ≤ typeBound c) :
    |transB a y| ≤ corrBound c := by
  have ha1 : a^2 ≤ 1 := by
    have := corrBound_lt_one c hc
    rw [← sq_abs]; nlinarith [abs_nonneg a]
  have hy2 : y^2 ≤ c / (1 + c) := by
    rw [← typeBound_sq c hc, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have h := transAB_sq a y ha1
  have hL := corrBound_sq c hc
  have : transB a y ^ 2 ≤ corrBound c ^ 2 := by
    rw [hL]
    have e : (1 + 4*c) / (4 * (1 + c)) = 1/4 + 3/4 * (c / (1 + c)) := by field_simp; ring
    rw [e]; nlinarith [sq_nonneg (transA a y)]
  exact abs_le_of_sq_le_sq' this (corrBound_nonneg c) |> abs_le.2

lemma transA_lower (hc : 0 < c) (a y : ℝ) (ha : |a| ≤ corrBound c) (hy : |y| ≤ typeBound c) :
    nuZero c ≤ transA a y := by
  have hL0 := corrBound_nonneg c
  have hT0 := typeBound_nonneg c
  have hL1 := corrBound_lt_one c hc
  have hLsq := corrBound_sq c hc
  have hTsq := typeBound_sq c hc
  -- lower bound for √(1-a²)
  have ha2 : a^2 ≤ corrBound c ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hs1 : Real.sqrt (1 - corrBound c ^ 2) ≤ Real.sqrt (1 - a^2) := Real.sqrt_le_sqrt (by linarith)
  have hay : -(corrBound c * typeBound c) ≤ a * y := by
    have : |a * y| ≤ corrBound c * typeBound c := by
      rw [abs_mul]; exact mul_le_mul ha hy (abs_nonneg _) hL0
    linarith [neg_abs_le (a * y)]
  have hA : (1/2) * Real.sqrt (1 - corrBound c ^ 2) - Real.sqrt 3 / 2 * (corrBound c * typeBound c)
      ≤ transA a y := by
    unfold transA
    have h3 : 0 ≤ Real.sqrt 3 / 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hay h3]
  refine le_trans ?_ hA
  refine le_trans (min_le_left _ _) (le_of_eq ?_)
  -- identify the first branch of ν₀
  have e1 : 1 - corrBound c ^ 2 = 3 / (4 * (1 + c)) := by rw [hLsq]; field_simp; ring
  have hc1 : 0 < 1 + c := by linarith
  have hs : Real.sqrt (1 - corrBound c ^ 2) = Real.sqrt 3 / (2 * Real.sqrt (1 + c)) := by
    rw [e1, Real.sqrt_div' _ (by positivity), Real.sqrt_mul' _ hc1.le,
      show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hLT : corrBound c * typeBound c = Real.sqrt (c * (1 + 4*c)) / (2 * (1 + c)) := by
    unfold corrBound typeBound
    rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
    have : (1 + 4*c) / (1 + c) * (c / (1 + c)) = (c * (1 + 4*c)) / (1 + c)^2 := by
      field_simp
    rw [this, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hc1.le]; field_simp
  rw [hs, hLT]
  have hsc : Real.sqrt (1 + c) ^ 2 = 1 + c := Real.sq_sqrt hc1.le
  have hsc0 : 0 < Real.sqrt (1 + c) := Real.sqrt_pos.2 hc1
  field_simp
  linear_combination 4 * hsc

end params

/-- `log N ≤ A` from `N ≤ x` and `log x ≤ A` (for `1 ≤ x`), `0 ≤ A`. -/
lemma log_card_le (N : ℕ) (x A : ℝ) (hN : (N:ℝ) ≤ x) (hx : 1 ≤ x → Real.log x ≤ A) (hA : 0 ≤ A) :
    Real.log N ≤ A := by
  rcases Nat.eq_zero_or_pos N with h | h
  · rw [h]; simpa using hA
  · have h1 : (1:ℝ) ≤ N := by exact_mod_cast h
    exact (Real.log_le_log (by linarith) hN).trans (hx (h1.trans hN))

end RecGaussColoring.Main.RK


open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace RecGaussColoring.Main.RK
open RecGaussColoring.Main RecGaussColoring.Main.T15K Cohen2019.Robust

variable {n d : ℕ}

/-- union bound + Gaussian tail for a finite cover. -/
lemma cover_le_card_exp (R : Finset (Space d)) (s δ0 ρ : ℝ) (hcov : IsCover R s δ0)
    (hρ : ∀ r ∈ R, ‖r‖ ≤ ρ) (hρ0 : 0 < ρ) (hs : 0 < s) :
    δ0 ≤ R.card * Real.exp (-s^2/(2*ρ^2)) := by
  unfold IsCover at hcov
  have : {g : Space d | ∃ x ∈ R, s ≤ ⟪g, x⟫} = ⋃ x ∈ R, {g | s ≤ ⟪g, x⟫} := by ext; simp
  rw [this] at hcov
  refine hcov.trans ((gaussProb_biUnion_le _ _).trans ?_)
  calc ∑ x ∈ R, gaussProb {g : Space d | s ≤ ⟪g, x⟫} ≤ ∑ _x ∈ R, Real.exp (-s^2/(2*ρ^2)) :=
        Finset.sum_le_sum fun x hx => prob_inner_ge_le x ρ s hρ0 (hρ x hx) hs
    _ = _ := by simp

/-- the cover of the negated directions. -/
lemma neg_cover {ι : Type*} (T : Finset ι) (f : ι → Space d) (s δ : ℝ)
    (h : IsCover (T.image f) s δ) : δ ≤ gaussProb {g | ∃ j ∈ T, s ≤ ⟪g, -f j⟫} := by
  unfold IsCover at h
  rw [← gaussProb_neg]
  convert h using 2
  ext g; simp [inner_neg_right, inner_neg_left]

/-- Lemma 2.1 applied to the type-`I` neighbours: the projected family is a cover. -/
lemma proj_cover (I : Graph3) (v : Fin I.n → Space d) (W : Finset (Fin I.n)) (i j : Fin I.n)
    (lo hi t : ℝ) (M : ℕ) (hM : 0 < M) (ε : ℝ) (hε : 0 < ε)
    (hεM : Real.exp (-ε^2/2) = 1 / (32 * M))
    (hz : ‖zdir v i j‖ = 1)
    (hu : ∀ u ∈ Nb I v W i j lo hi, ‖normalizedDirection v j u‖ = 1)
    (hin : 1 / (8 * M) ≤ gaussProb {g | ∃ u ∈ Nb I v W i j lo hi,
        Real.sqrt 3 * t ≤ ⟪g, normalizedDirection v j u⟫}) :
    IsCover ((Nb I v W i j lo hi).image (rdir v i j)) (Real.sqrt 3 * t - ε) (1 / (16 * M)) := by
  have hc : IsCover ((Nb I v W i j lo hi).image (fun u => normalizedDirection v j u))
      (Real.sqrt 3 * t) (1 / (8 * M)) := by
    unfold IsCover; convert hin using 2; ext g; simp
  have h21 := lemma_2_1 d _ _ _ hc (by
    intro x hx; obtain ⟨u, hu', rfl⟩ := Finset.mem_image.1 hx; rw [hu u hu']) (zdir v i j) hz ε hε.le
  rw [Finset.image_image] at h21
  have hPT : PhiTail ε ≤ 1 / (32 * M) := by rw [← hεM]; exact phiTail_le_exp ε hε
  unfold IsCover at h21 ⊢
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  refine le_trans ?_ h21
  have : 1 / (16 * (M:ℝ)) = 1 / (8 * M) - 2 * (1 / (32 * M)) := by field_simp; norm_num
  rw [this]; linarith

/-- the final real inequality (threshold of the new certificate). -/
lemma final_ineq (t lam A A' P P' kap X1 X2 e1 e2 τ ω P0 Qm Λ : ℝ)
    (ht : 0 < t) (hX1 : lam * t - e1 ≤ X1) (hX2 : kap * t - e2 ≤ X2)
    (hA' : 0 ≤ A') (hA'2 : A' ≤ 2) (hAA : |A' - A| ≤ ω) (hPP : |P' - P| ≤ ω)
    (hP0 : P0 ≤ P) (hP0pos : 0 < P0) (hP'pos : 0 < P')
    (hlam0 : 0 ≤ lam) (hlamB : lam ≤ Λ) (hQ : |lam * A + Real.sqrt 3 / 2 * kap| ≤ Qm)
    (hτ : 0 ≤ τ) (hω : 0 ≤ ω)
    (hcond : 2 * |e1| + |e2| + (Qm / P0 + Λ) * ω * t ≤ τ * (P0 - ω) * t) :
    ((lam * A + Real.sqrt 3 / 2 * kap) / P - τ) * t ≤
      (1 / P') * (A' * X1 + Real.sqrt 3 / 2 * X2) := by
  set Q := lam * A + Real.sqrt 3 / 2 * kap with hQdef
  have hPpos : 0 < P := lt_of_lt_of_le hP0pos hP0
  have hs3 : Real.sqrt 3 / 2 ≤ 1 := by
    have : Real.sqrt 3 ≤ 2 := by
      rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hs30 : 0 ≤ Real.sqrt 3 / 2 := by positivity
  -- lower bound for the numerator
  have hN : Q * t - ω * Λ * t - 2 * |e1| - |e2| ≤ A' * X1 + Real.sqrt 3 / 2 * X2 := by
    have h1 : A' * (lam * t - e1) ≤ A' * X1 := mul_le_mul_of_nonneg_left hX1 hA'
    have h2 : Real.sqrt 3 / 2 * (kap * t - e2) ≤ Real.sqrt 3 / 2 * X2 :=
      mul_le_mul_of_nonneg_left hX2 hs30
    have h3 : |(A' - A) * lam * t| ≤ ω * Λ * t := by
      rw [abs_mul, abs_mul, abs_of_nonneg ht.le, abs_of_nonneg hlam0]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hAA hlamB hlam0 hω) ht.le
    have h4 : A' * e1 ≤ 2 * |e1| := by
      calc A' * e1 ≤ A' * |e1| := mul_le_mul_of_nonneg_left (le_abs_self _) hA'
        _ ≤ 2 * |e1| := mul_le_mul_of_nonneg_right hA'2 (abs_nonneg _)
    have h5 : Real.sqrt 3 / 2 * e2 ≤ |e2| := by
      calc Real.sqrt 3 / 2 * e2 ≤ Real.sqrt 3 / 2 * |e2| := mul_le_mul_of_nonneg_left (le_abs_self _) hs30
        _ ≤ 1 * |e2| := mul_le_mul_of_nonneg_right hs3 (abs_nonneg _)
        _ = |e2| := one_mul _
    have h3' := neg_abs_le ((A' - A) * lam * t)
    have : A' * (lam * t - e1) + Real.sqrt 3 / 2 * (kap * t - e2) =
        Q * t + (A' - A) * lam * t - A' * e1 - Real.sqrt 3 / 2 * e2 := by rw [hQdef]; ring
    linarith
  -- upper bound for the scaled target
  have hT : (Q / P - τ) * t * P' ≤ Q * t + Qm / P0 * ω * t - τ * (P0 - ω) * t := by
    have e : (Q / P - τ) * t * P' = Q * t + Q * (P' - P) / P * t - τ * P' * t := by
      field_simp; ring
    rw [e]
    have hb : Q * (P' - P) / P ≤ Qm / P0 * ω := by
      have : |Q * (P' - P) / P| ≤ Qm / P0 * ω := by
        rw [abs_div, abs_mul, abs_of_pos hPpos]
        rw [div_le_iff₀ hPpos]
        have hQm : 0 ≤ Qm := le_trans (abs_nonneg _) hQ
        calc |Q| * |P' - P| ≤ Qm * ω := mul_le_mul hQ hPP (abs_nonneg _) hQm
          _ = Qm / P0 * ω * P0 := by field_simp
          _ ≤ Qm / P0 * ω * P := by
            apply mul_le_mul_of_nonneg_left hP0; positivity
      exact le_trans (le_abs_self _) this
    have hP' : P0 - ω ≤ P' := by
      have := (abs_le.1 hPP).1; linarith
    have : τ * (P0 - ω) * t ≤ τ * P' * t := by
      apply mul_le_mul_of_nonneg_right _ ht.le
      exact mul_le_mul_of_nonneg_left hP' hτ
    nlinarith [mul_le_mul_of_nonneg_right hb ht.le]
  have key : (Q / P - τ) * t * P' ≤ A' * X1 + Real.sqrt 3 / 2 * X2 := by
    have : (Qm / P0 + Λ) * ω * t = Qm / P0 * ω * t + ω * Λ * t := by ring
    linarith
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hP'pos]
  exact key

end RecGaussColoring.Main.RK


open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace RecGaussColoring.Main.RK
open RecGaussColoring.Main RecGaussColoring.Main.T15K Cohen2019.Robust

variable {d : ℕ}

lemma norm_zdir {n : ℕ} (v : Fin n → Space d) (i j : Fin n) (hi : ‖v i‖ = 1)
    (hj : ‖v j‖ = 1) (ha : |⟪v i, v j⟫| < 1) : ‖zdir v i j‖ = 1 := by
  have h := norm_normalizedDirection v j i hj hi (by rwa [real_inner_comm])
  unfold normalizedDirection at h; unfold zdir
  rwa [real_inner_comm (v i) (v j)] at h

lemma extFacts_of (I : Graph3) (v : Fin I.n → Space d) (κ : ℝ) (hv1 : ∀ i, ‖v i‖ = 1)
    (hv : ∀ i j, I.G.Adj i j → |⟪v i, v j⟫ + 1/2| ≤ κ) (hκ : κ < 1/2)
    (i j u : Fin I.n) (hadj : I.G.Adj j u) (ha : |⟪v i, v j⟫| < 1) : ExtFacts v i j u := by
  have h := hv j u hadj
  refine extFacts v i j u (hv1 i) (hv1 j) (hv1 u) ?_ ha
  rw [abs_le] at h; rw [abs_lt]; constructor <;> linarith

lemma sqrt3_half_eq : Real.sqrt (1 - (-(1/2:ℝ))^2) = Real.sqrt 3 / 2 := by
  rw [show (1:ℝ) - (-(1/2:ℝ)) ^ 2 = 3 / 4 by norm_num, Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4),
    show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma bco_err {n : ℕ} (v : Fin n → Space d) (j u : Fin n) (κ : ℝ)
    (hκ : |⟪v j, v u⟫ + 1/2| ≤ κ) (hκ1 : κ ≤ 1/2) :
    |bco v j u - Real.sqrt 3 / 2| ≤ Real.sqrt (2 * κ) := by
  have ha1 : |⟪v j, v u⟫| ≤ 1 := by
    rw [abs_le] at hκ ⊢; constructor <;> linarith
  have := sqrt_one_sub_sq_lip ⟪v j, v u⟫ (-(1/2)) ha1 (by norm_num)
  unfold bco; rw [sqrt3_half_eq] at this
  refine this.trans (Real.sqrt_le_sqrt ?_)
  rw [sub_neg_eq_add]; linarith

lemma bco_nonneg {n : ℕ} (v : Fin n → Space d) (j u : Fin n) : 0 ≤ bco v j u := Real.sqrt_nonneg _

lemma robust_delta {n : ℕ} (v : Fin n → Space d) (i j u : Fin n) (h : ExtFacts v i j u)
    (κ : ℝ) (hjv : |⟪v i, v j⟫| < 1) (hκ : |⟪v j, v u⟫ + 1/2| ≤ κ) (hκ1 : κ ≤ 1/2) :
    |⟪v i, v u⟫ - transB ⟪v i, v j⟫ (typ v i j u)| ≤ κ + Real.sqrt (2 * κ) ∧
    |coefA v i j u - transA ⟪v i, v j⟫ (typ v i j u)| ≤ κ + Real.sqrt (2 * κ) := by
  have hb := bco_err v j u κ hκ hκ1
  have hty := h.ynorm
  set aj := ⟪v i, v j⟫
  set p := Real.sqrt (1 - aj^2) with hp
  have hp1 : p ≤ 1 := by rw [hp, Real.sqrt_le_one]; nlinarith [sq_nonneg aj]
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have haj : |aj| ≤ 1 := hjv.le
  have hpty : |p * typ v i j u| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hp0]; nlinarith [abs_nonneg (typ v i j u)]
  have hajty : |aj * typ v i j u| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg (typ v i j u), abs_nonneg aj]
  constructor
  · rw [h.corr]; unfold transB
    have e : ⟪v j, v u⟫ * aj + bco v j u * p * typ v i j u -
        (-aj / 2 + Real.sqrt 3 / 2 * p * typ v i j u) =
        (⟪v j, v u⟫ + 1/2) * aj + (bco v j u - Real.sqrt 3 / 2) * (p * typ v i j u) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; nlinarith [abs_nonneg (⟪v j, v u⟫ + 1/2)]
    · rw [abs_mul]; nlinarith [abs_nonneg (bco v j u - Real.sqrt 3 / 2), Real.sqrt_nonneg (2 * κ)]
  · unfold coefA transA
    have e : bco v j u * aj * typ v i j u - ⟪v j, v u⟫ * p -
        (1 / 2 * p + Real.sqrt 3 / 2 * aj * typ v i j u) =
        (bco v j u - Real.sqrt 3 / 2) * (aj * typ v i j u) - (⟪v j, v u⟫ + 1/2) * p := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [add_comm κ]
    refine add_le_add ?_ ?_
    · rw [abs_mul]; nlinarith [abs_nonneg (bco v j u - Real.sqrt 3 / 2), Real.sqrt_nonneg (2 * κ)]
    · rw [abs_mul, abs_of_nonneg hp0]; nlinarith [abs_nonneg (⟪v j, v u⟫ + 1/2)]

/-- correlation and `A`-coefficient errors for a retained extension. -/
lemma ext_errors0 (c : ℝ) (hc : 0 < c) {n : ℕ} (v : Fin n → Space d) (i j u : Fin n)
    (h : ExtFacts v i j u) (a e' lo hi : ℝ) (hjv : |⟪v i, v j⟫| < 1) (ha : |a| ≤ 1)
    (hae : |⟪v i, v j⟫ - a| ≤ e') (hty : typ v i j u ∈ Set.Icc lo hi) :
    let ym := (lo + hi) / 2
    let y := clampT (typeBound c) ym
    let ey := (hi - lo) / 2 + max (|ym| - typeBound c) 0
    |typ v i j u - y| ≤ ey ∧
    |transB ⟪v i, v j⟫ (typ v i j u) - transB a y| ≤ e' / 2 + Real.sqrt 3 / 2 * (Real.sqrt (2 * e') + ey) ∧
    |transA ⟪v i, v j⟫ (typ v i j u) - transA a y| ≤ Real.sqrt (2 * e') + e' + ey := by
  intro ym y ey
  have hym : ym = (lo + hi) / 2 := rfl
  have hT := typeBound_nonneg c
  have he0 : 0 ≤ e' := le_trans (abs_nonneg _) hae
  have hyt : |typ v i j u - y| ≤ ey := by
    have h1 : |typ v i j u - ym| ≤ (hi - lo) / 2 := by
      rw [abs_le]; constructor <;> linarith [hty.1, hty.2, hym]
    have h2 := sub_clampT_le (typeBound c) ym hT
    calc |typ v i j u - y| = |(typ v i j u - ym) + (ym - y)| := by ring_nf
      _ ≤ |typ v i j u - ym| + |ym - y| := abs_add_le _ _
      _ ≤ ey := add_le_add h1 h2
  have hty1 := h.ynorm
  have hy1 : |y| ≤ 1 := (clampT_abs _ _ hT).trans (typeBound_lt_one c hc).le
  have haj1 : |⟪v i, v j⟫| ≤ 1 := hjv.le
  have hp := sqrt_one_sub_sq_lip ⟪v i, v j⟫ a haj1 ha
  have hp' : |Real.sqrt (1 - ⟪v i, v j⟫^2) - Real.sqrt (1 - a^2)| ≤ Real.sqrt (2 * e') :=
    hp.trans (Real.sqrt_le_sqrt (by linarith))
  have hpa : Real.sqrt (1 - a^2) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith [sq_nonneg a]
  have hpa0 : 0 ≤ Real.sqrt (1 - a^2) := Real.sqrt_nonneg _
  have key : |Real.sqrt (1 - ⟪v i, v j⟫^2) * typ v i j u - Real.sqrt (1 - a^2) * y| ≤
      Real.sqrt (2 * e') + ey := by
    have e1 : Real.sqrt (1 - ⟪v i, v j⟫^2) * typ v i j u - Real.sqrt (1 - a^2) * y =
        (Real.sqrt (1 - ⟪v i, v j⟫^2) - Real.sqrt (1 - a^2)) * typ v i j u +
          Real.sqrt (1 - a^2) * (typ v i j u - y) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      calc _ ≤ Real.sqrt (2 * e') * 1 := mul_le_mul hp' hty1 (abs_nonneg _) (Real.sqrt_nonneg _)
        _ = _ := mul_one _
    · rw [abs_mul, abs_of_nonneg hpa0]
      calc _ ≤ 1 * ey := mul_le_mul hpa hyt (abs_nonneg _) zero_le_one
        _ = ey := one_mul _
  refine ⟨hyt, ?_, ?_⟩
  · unfold transB
    have e2 : -⟪v i, v j⟫ / 2 + Real.sqrt 3 / 2 * Real.sqrt (1 - ⟪v i, v j⟫ ^ 2) * typ v i j u -
        (-a / 2 + Real.sqrt 3 / 2 * Real.sqrt (1 - a ^ 2) * y) =
        -(⟪v i, v j⟫ - a) / 2 + Real.sqrt 3 / 2 *
          (Real.sqrt (1 - ⟪v i, v j⟫^2) * typ v i j u - Real.sqrt (1 - a^2) * y) := by ring
    rw [e2]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_neg]; norm_num; linarith
    · rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ Real.sqrt 3 / 2)]
      exact mul_le_mul_of_nonneg_left key (by positivity)
  · unfold transA
    have e3 : 1 / 2 * Real.sqrt (1 - ⟪v i, v j⟫ ^ 2) + Real.sqrt 3 / 2 * ⟪v i, v j⟫ * typ v i j u -
        (1 / 2 * Real.sqrt (1 - a ^ 2) + Real.sqrt 3 / 2 * a * y) =
        1 / 2 * (Real.sqrt (1 - ⟪v i, v j⟫ ^ 2) - Real.sqrt (1 - a ^ 2)) +
          Real.sqrt 3 / 2 * ((⟪v i, v j⟫ - a) * typ v i j u + a * (typ v i j u - y)) := by ring
    rw [e3]
    have hs3 : Real.sqrt 3 / 2 ≤ 1 := by
      have : Real.sqrt 3 ≤ 2 := by
        rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have hb1 : |1 / 2 * (Real.sqrt (1 - ⟪v i, v j⟫ ^ 2) - Real.sqrt (1 - a ^ 2))| ≤ Real.sqrt (2 * e') := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      have := Real.sqrt_nonneg (2 * e'); linarith [hp']
    have hb2 : |(⟪v i, v j⟫ - a) * typ v i j u + a * (typ v i j u - y)| ≤ e' + ey := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; calc _ ≤ e' * 1 := mul_le_mul hae hty1 (abs_nonneg _) he0
          _ = e' := mul_one _
      · rw [abs_mul]; calc _ ≤ 1 * ey := mul_le_mul ha hyt (abs_nonneg _) zero_le_one
          _ = ey := one_mul _
    refine (abs_add_le _ _).trans ?_
    have : |Real.sqrt 3 / 2 * ((⟪v i, v j⟫ - a) * typ v i j u + a * (typ v i j u - y))| ≤ e' + ey := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ Real.sqrt 3 / 2)]
      calc _ ≤ 1 * (e' + ey) := mul_le_mul hs3 hb2 (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    linarith

lemma ext_errors (c : ℝ) (hc : 0 < c) {n : ℕ} (v : Fin n → Space d) (i j u : Fin n)
    (h : ExtFacts v i j u) (a e' lo hi κ : ℝ) (hjv : |⟪v i, v j⟫| < 1) (ha : |a| ≤ 1)
    (hae : |⟪v i, v j⟫ - a| ≤ e') (hty : typ v i j u ∈ Set.Icc lo hi)
    (hκ : |⟪v j, v u⟫ + 1/2| ≤ κ) (hκ1 : κ ≤ 1/2) :
    let ym := (lo + hi) / 2
    let y := clampT (typeBound c) ym
    let ey := (hi - lo) / 2 + max (|ym| - typeBound c) 0
    |typ v i j u - y| ≤ ey ∧
    |⟪v i, v u⟫ - transB a y| ≤
      e' / 2 + Real.sqrt 3 / 2 * (Real.sqrt (2 * e') + ey) + (κ + Real.sqrt (2 * κ)) ∧
    |coefA v i j u - transA a y| ≤ Real.sqrt (2 * e') + e' + (ey + (κ + Real.sqrt (2 * κ))) := by
  dsimp only
  obtain ⟨h1, h2, h3⟩ := ext_errors0 c hc v i j u h a e' lo hi hjv ha hae hty
  obtain ⟨d1, d2⟩ := robust_delta v i j u h κ hjv hκ hκ1
  refine ⟨h1, ?_, ?_⟩
  · have := abs_sub_le ⟪v i, v u⟫ (transB ⟪v i, v j⟫ (typ v i j u)) (transB a (clampT (typeBound c) ((lo + hi) / 2)))
    linarith
  · have := abs_sub_le (coefA v i j u) (transA ⟪v i, v j⟫ (typ v i j u)) (transA a (clampT (typeBound c) ((lo + hi) / 2)))
    linarith

/-- norm of the projected direction against `U = √(1-y²)`. -/
lemma rnorm_le (c : ℝ) (hc : 0 < c) {n : ℕ} (v : Fin n → Space d) (i j u : Fin n) (h : ExtFacts v i j u)
    (lo hi : ℝ) (hty : typ v i j u ∈ Set.Icc lo hi) (hw : hi - lo ≤ 2) :
    ‖rdir v i j u‖ ≤ Real.sqrt (1 - (clampT (typeBound c) ((lo + hi) / 2))^2) +
      Real.sqrt (2 * (hi - lo)) := by
  set y := clampT (typeBound c) ((lo + hi) / 2)
  set w := hi - lo
  have hT := typeBound_nonneg c
  have hnear : |typ v i j u - (lo + hi) / 2| ≤ w / 2 := by
    rw [abs_le]; constructor <;> linarith [hty.1, hty.2]
  have hyz := abs_clampT_le_of_near (typeBound c) ((lo + hi) / 2) (typ v i j u) (w/2) hT hnear
  have hw0 : 0 ≤ w := by linarith [hty.1, hty.2]
  have hyt1 := h.ynorm
  have hsq : (1 - y^2) + 2 * w ≥ ‖rdir v i j u‖^2 := by
    rw [h.rnorm]
    have : y^2 ≤ (|typ v i j u| + w/2)^2 := by
      rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg _) hyz 2
    have h2 : (|typ v i j u| + w/2)^2 ≤ (typ v i j u)^2 + 2 * w := by
      rw [add_sq, sq_abs]; nlinarith [abs_nonneg (typ v i j u)]
    linarith
  have hy1 : y^2 ≤ 1 := by
    have := (clampT_abs (typeBound c) ((lo+hi)/2) hT).trans (typeBound_lt_one c hc).le
    nlinarith [abs_nonneg y, sq_abs y]
  calc ‖rdir v i j u‖ = Real.sqrt (‖rdir v i j u‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((1 - y^2) + 2 * w) := Real.sqrt_le_sqrt (by linarith)
    _ ≤ _ := sqrt_add_le' _ _ (by linarith) (by linarith)

end RecGaussColoring.Main.RK


open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace RecGaussColoring.Main.RK
open RecGaussColoring.Main RecGaussColoring.Main.T15K Cohen2019.Robust

def newSet (D : CertificateData) (k : ℕ) (Smid : Finset (Fin (D.graph k).n)) (lo hi : ℝ) :
    Finset (Fin (D.graph k).n) := by
  classical exact (D.region k).filter (fun u => ∃ j ∈ Smid, (D.graph k).G.Adj j u ∧
    typ (D.vectors k) (D.root k) j u ∈ Set.Icc lo hi)

lemma mem_newSet {D : CertificateData} {k : ℕ} {Smid : Finset (Fin (D.graph k).n)} {lo hi : ℝ}
    {u : Fin (D.graph k).n} : u ∈ newSet D k Smid lo hi ↔ u ∈ D.region k ∧
      ∃ j ∈ Smid, (D.graph k).G.Adj j u ∧ typ (D.vectors k) (D.root k) j u ∈ Set.Icc lo hi := by
  classical
  unfold newSet; simp only [Finset.mem_filter]

lemma walk_mem (I : Graph3) (W : Finset (Fin I.n)) (l : ℕ) (hl : 1 ≤ l) (i j : Fin I.n)
    (h : WalkEndpoint I W l i j) : j ∈ W := by
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  exact h.1

lemma ilo_ihi (M m : ℕ) (hm : m < M) : -1 ≤ ilo M m ∧ ilo M m ≤ ihi M m ∧ ihi M m ≤ 1 := by
  have hM : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hm1 : ((m:ℝ) + 1) ≤ M := by exact_mod_cast hm
  unfold ilo ihi
  have h0 : 0 ≤ 2 * (m:ℝ) / M := by positivity
  refine ⟨by linarith, ?_, ?_⟩
  · have : 2 * (m:ℝ) / M ≤ 2 * ((m:ℝ) + 1) / M := by
      apply div_le_div_of_nonneg_right _ hM.le; linarith
    linarith
  · have : 2 * ((m:ℝ) + 1) / M ≤ 2 := by rw [div_le_iff₀ hM]; linarith
    linarith

lemma vanishes_sqrt (e : ℕ → ℝ) (he : Vanishes e) : Vanishes (fun k => Real.sqrt (2 * e k)) := by
  unfold Vanishes at *
  have := ((he.const_mul 2).sqrt)
  simpa using this

end RecGaussColoring.Main.RK


open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace RecGaussColoring.Main.RK
open RecGaussColoring.Main RecGaussColoring.Main.T15K Cohen2019.Robust

/-- the degree argument in real form. -/
lemma ybound_real (c t ε M Δ h q w : ℝ) (hc : 0 < c) (ht : 0 < t) (hε : 0 ≤ ε)
    (hs : 0 < Real.sqrt 3 * t - ε) (hM : 1 ≤ M) (hh : 0 ≤ h) (hq : 0 ≤ q)
    (hρ : 0 < 1 - q^2 + w)
    (hcov : 1 / (16 * M) ≤ Δ * Real.exp (-(Real.sqrt 3 * t - ε)^2 / (2 * (1 - q^2 + w))))
    (hΔ : 0 < Δ → Real.log Δ ≤ 3 * (1 + c) * (t^2/2 + h)) :
    q^2 ≤ c / (1 + c) + w +
      (6 * (1 + c) * h + 2 * Real.log (16 * M) + 2 * Real.sqrt 3 * t * ε) / (3 * (1 + c) * t^2) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hlogM : 0 ≤ Real.log (16 * M) := Real.log_nonneg (by linarith)
  have hR : 0 ≤ 6 * (1 + c) * h + 2 * Real.log (16 * M) + 2 * Real.sqrt 3 * t * ε := by
    have : 0 ≤ (1 + c) * h := by nlinarith
    have : 0 ≤ Real.sqrt 3 * t * ε := by positivity
    linarith
  have hct : 0 < 3 * (1 + c) * t^2 := by positivity
  set R := 6 * (1 + c) * h + 2 * Real.log (16 * M) + 2 * Real.sqrt 3 * t * ε with hRdef
  have hRk : 0 ≤ R / (3 * (1 + c) * t^2) := div_nonneg hR hct.le
  have hcc : 0 ≤ c / (1 + c) := by positivity
  by_cases hqw : q^2 ≤ w
  · linarith
  push Not at hqw
  set ρ2 := 1 - q^2 + w with hρ2
  have hρ1 : ρ2 < 1 := by linarith
  have hΔpos : 0 < Δ := by
    by_contra hneg; push Not at hneg
    have : Δ * Real.exp (-(Real.sqrt 3 * t - ε)^2 / (2 * ρ2)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg (Real.exp_pos _).le
    have : (0:ℝ) < 1 / (16 * M) := by positivity
    linarith
  set X := (Real.sqrt 3 * t - ε)^2 / (2 * ρ2) with hX
  have hlog : Real.log (1 / (16 * M)) ≤ Real.log Δ - X := by
    have := Real.log_le_log (by positivity) hcov
    rw [Real.log_mul hΔpos.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    have e : -(Real.sqrt 3 * t - ε)^2 / (2 * ρ2) = -X := by rw [hX, neg_div]
    linarith
  rw [one_div, Real.log_inv] at hlog
  have hX2 : X ≤ 3 * (1 + c) * (t^2/2 + h) + Real.log (16 * M) := by
    have := hΔ hΔpos; linarith
  set K := 3 * (1 + c) * t^2 + 6 * (1 + c) * h + 2 * Real.log (16 * M) with hK
  have hsq : (Real.sqrt 3 * t - ε)^2 ≤ ρ2 * K := by
    have h2 : (Real.sqrt 3 * t - ε)^2 = X * (2 * ρ2) := by
      rw [hX]; field_simp
    rw [h2]
    have : X * (2 * ρ2) ≤ (3 * (1 + c) * (t^2/2 + h) + Real.log (16 * M)) * (2 * ρ2) :=
      mul_le_mul_of_nonneg_right hX2 (by linarith)
    linarith
  have hexp : (Real.sqrt 3 * t - ε)^2 = 3 * t^2 - 2 * Real.sqrt 3 * t * ε + ε^2 := by
    ring_nf; rw [h3]; ring
  -- 3t² - R ≤ 3(1+c)t² ρ2
  have hkey : 3 * t^2 - R ≤ 3 * (1 + c) * t^2 * ρ2 := by
    have hR' : 0 ≤ R - 2 * Real.sqrt 3 * t * ε := by
      rw [hRdef]; have : 0 ≤ (1 + c) * h := by nlinarith
      linarith
    have : K = 3 * (1 + c) * t^2 + (R - 2 * Real.sqrt 3 * t * ε) := by rw [hK, hRdef]; ring
    rw [this] at hsq
    have hm : ρ2 * (R - 2 * Real.sqrt 3 * t * ε) ≤ R - 2 * Real.sqrt 3 * t * ε := by
      have : (1 - ρ2) * (R - 2 * Real.sqrt 3 * t * ε) ≥ 0 := mul_nonneg (by linarith) hR'
      linarith
    nlinarith [sq_nonneg ε]
  have hgoal : 1 - ρ2 ≤ c / (1 + c) + R / (3 * (1 + c) * t^2) := by
    rw [div_add_div _ _ (by positivity) hct.ne', le_div_iff₀ (by positivity)]
    have : (1 + c) > 0 := by linarith
    nlinarith
  linarith

/-- elementary: from the bound on `q` to the bound on the type error. -/
lemma ey_le_real (T q ym w s : ℝ) (hT : 0 ≤ T) (hw : 0 ≤ w) (hq : q = max (|ym| - w/2) 0)
    (h : q^2 ≤ T^2 + s) : w/2 + max (|ym| - T) 0 ≤ w + Real.sqrt s := by
  have hq0 : 0 ≤ q := by rw [hq]; exact le_max_right _ _
  have hqle : q ≤ T + Real.sqrt s := by
    have h1 : q ≤ Real.sqrt (T^2 + max s 0) := by
      rw [← Real.sqrt_sq hq0]; exact Real.sqrt_le_sqrt (h.trans (by linarith [le_max_left s 0]))
    have h2 := sqrt_add_le' (T^2) (max s 0) (sq_nonneg _) (le_max_right _ _)
    rw [Real.sqrt_sq hT] at h2
    have h3 : Real.sqrt (max s 0) = Real.sqrt s := by
      rcases le_total s 0 with hs | hs
      · rw [max_eq_right hs, Real.sqrt_zero, Real.sqrt_eq_zero'.2 hs]
      · rw [max_eq_left hs]
    linarith
  have hy : |ym| - w/2 ≤ q := by rw [hq]; exact le_max_left _ _
  have hs0 := Real.sqrt_nonneg s
  have : max (|ym| - T) 0 ≤ w/2 + Real.sqrt s := max_le (by linarith) (by linarith)
  linarith

def sfun (c x : ℝ) : ℝ := 2 / (Mq x : ℝ) +
  (6 * (1 + c) * hfun x + 2 * Real.log (16 * Mq x) + 2 * Real.sqrt 3 * x * epsq x) / (3 * (1 + c) * x^2)

def eyB (c x : ℝ) : ℝ := 2 / (Mq x : ℝ) + Real.sqrt (sfun c x)

lemma tendsto_sfun (c : ℝ) (hc : 0 < c) : Tendsto (fun x => sfun c x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => 2 / (Mq x : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_Mq
  have h2 : Tendsto (fun x : ℝ => (6 * (1 + c) / (3 * (1 + c))) * (hfun x / x^2) +
      (2 / (3 * (1 + c))) * (Real.log (16 * Mq x) / x^2) +
      (2 * Real.sqrt 3 / (3 * (1 + c))) * (epsq x / x)) atTop (𝓝 0) := by
    have := ((tendsto_hfun.const_mul (6 * (1 + c) / (3 * (1 + c)))).add
      ((tendsto_logM_div 16 (by norm_num)).const_mul (2 / (3 * (1 + c))))).add
      (tendsto_epsq_div.const_mul (2 * Real.sqrt 3 / (3 * (1 + c))))
    simpa using this
  have h := h1.add h2
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  unfold sfun
  congr 1
  have : (1 + c) ≠ 0 := by linarith
  field_simp

lemma tendsto_eyB (c : ℝ) (hc : 0 < c) : Tendsto (fun x => eyB c x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => 2 / (Mq x : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_Mq
  have h2 := (tendsto_sfun c hc).sqrt
  rw [Real.sqrt_zero] at h2
  have := h1.add h2
  rw [add_zero] at this
  exact this

lemma card_Nb_le {d : ℕ} (I : Graph3) (v : Fin I.n → Space d) (W : Finset (Fin I.n))
    (i j : Fin I.n) (lo hi : ℝ) : (Nb I v W i j lo hi).card ≤ maxDeg I := by
  classical
  unfold maxDeg
  calc (Nb I v W i j lo hi).card ≤ (I.G.neighborFinset j).card := by
        apply Finset.card_le_card
        intro u hu
        rw [SimpleGraph.mem_neighborFinset]
        exact (mem_Nb.1 hu).2.1
    _ = I.G.degree j := SimpleGraph.card_neighborFinset_eq_degree _ _
    _ ≤ I.G.maxDegree := SimpleGraph.degree_le_maxDegree _ _
    _ = _ := by congr

lemma log_n_le (c : ℝ) (hc : 0 < c) (n N : ℕ) (hNn : N ≤ n) (hn : 1 ≤ n) (t : ℝ) (ht : 0 < t)
    (hphi : PhiTail t = (n : ℝ)^(-1/(5+3*c))) :
    Real.log N ≤ (5 + 3*c) / 2 * t^2 + (5 + 3*c) * hfun t := by
  have h := logn_le c hc.le n hn t ht hphi
  have hh := hfun_pos t ht
  refine log_card_le N n _ (by exact_mod_cast hNn) (fun _ => by linarith) ?_
  have : 0 ≤ (5 + 3*c) * hfun t := by have : (0:ℝ) < 5 + 3*c := by linarith
                                      positivity
  positivity

lemma log_deg_le (c : ℝ) (hc : 0 < c) (I : Graph3) (hn : 1 ≤ I.n) (t : ℝ) (ht : 0 < t)
    (hmax : (maxDeg I : ℝ) ≤ (I.n : ℝ)^(sparseExponent c))
    (hphi : PhiTail t = (I.n : ℝ)^(-1/(5+3*c))) (N : ℕ) (hN : N ≤ maxDeg I) :
    Real.log N ≤ 3 * (1 + c) * (t^2/2 + hfun t) := by
  have h := logn_le c hc.le I.n hn t ht hphi
  have hh := hfun_pos t ht
  have h53 : (0:ℝ) < 5 + 3*c := by linarith
  have hn0 : (0:ℝ) < I.n := by exact_mod_cast hn
  refine log_card_le N ((I.n : ℝ)^(sparseExponent c)) _
    ((by exact_mod_cast hN : (N:ℝ) ≤ maxDeg I).trans hmax) (fun _ => ?_) (by positivity)
  rw [Real.log_rpow hn0]
  unfold sparseExponent
  calc 3 * (1 + c) / (5 + 3 * c) * Real.log I.n
      ≤ 3 * (1 + c) / (5 + 3 * c) * ((5 + 3*c) * (t^2/2 + hfun t)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

lemma abs_transA_le (a y : ℝ) (ha : |a| ≤ 1) (hy : |y| ≤ 1) : |transA a y| ≤ 2 := by
  unfold transA
  have ha2 : a^2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
  have hs : Real.sqrt (1 - a^2) ≤ 1 := by rw [Real.sqrt_le_one]; nlinarith [sq_nonneg a]
  have hs0 := Real.sqrt_nonneg (1 - a^2)
  have h3 : Real.sqrt 3 ≤ 2 := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hay : |a * y| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg y]
  have h30 := Real.sqrt_nonneg 3
  rw [abs_le] at hay ⊢
  constructor <;> nlinarith

/-- per-index type-error bound (the degree argument). -/
lemma ey_bound_k {d : ℕ} (c : ℝ) (hc : 0 < c) (I : Graph3) (v : Fin I.n → Space d)
    (κ : ℝ) (hv1 : ∀ i, ‖v i‖ = 1) (hv : ∀ i j, I.G.Adj i j → |⟪v i, v j⟫ + 1/2| ≤ κ)
    (hκ : κ < 1/2) (W : Finset (Fin I.n)) (i j : Fin I.n)
    (hij : |⟪v i, v j⟫| < 1) (t : ℝ) (ht : 1 < t) (hεt : epsq t < t) (lo hi : ℝ)
    (hw : hi - lo = 2 / (Mq t : ℝ))
    (hin : 1 / (8 * (Mq t : ℝ)) ≤ gaussProb {g | ∃ u ∈ Nb I v W i j lo hi,
        Real.sqrt 3 * t ≤ ⟪g, normalizedDirection v j u⟫})
    (hn : 1 ≤ I.n) (hmax : (maxDeg I : ℝ) ≤ (I.n : ℝ)^(sparseExponent c))
    (hphi : PhiTail t = (I.n : ℝ)^(-1/(5+3*c))) :
    (hi - lo) / 2 + max (|(lo + hi) / 2| - typeBound c) 0 ≤ eyB c t := by
  classical
  have ht0 : 0 < t := by linarith
  have hM1 : (1:ℝ) ≤ Mq t := by exact_mod_cast Mq_pos t
  have hM0 : (0:ℝ) < Mq t := by linarith
  set w := hi - lo with hwdef
  have hw0 : 0 < w := by rw [hw]; positivity
  set ym := (lo + hi) / 2 with hym
  set q := max (|ym| - w/2) 0 with hq
  have hq0 : 0 ≤ q := le_max_right _ _
  have hzn := norm_zdir v i j (hv1 i) (hv1 j) hij
  have hext : ∀ u ∈ Nb I v W i j lo hi, ExtFacts v i j u := fun u hu =>
    extFacts_of I v κ hv1 hv hκ i j u (mem_Nb.1 hu).2.1 hij
  have hcov := proj_cover I v W i j lo hi t (Mq t) (Mq_pos t) (epsq t) (epsq_pos t)
    (exp_epsq t) hzn (fun u hu => (hext u hu).enorm) hin
  have hs3 : 1 ≤ Real.sqrt 3 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hspos : 0 < Real.sqrt 3 * t - epsq t := by nlinarith
  -- typ² ≥ q²
  have htq : ∀ u ∈ Nb I v W i j lo hi, q^2 ≤ (typ v i j u)^2 := by
    intro u hu
    have hty := (mem_Nb.1 hu).2.2
    have h1 : |typ v i j u - ym| ≤ w / 2 := by
      rw [abs_le]; constructor <;> linarith [hty.1, hty.2]
    have h2 : q ≤ |typ v i j u| := by
      apply max_le _ (abs_nonneg _)
      have : |ym| ≤ |typ v i j u| + |typ v i j u - ym| := by
        calc |ym| = |typ v i j u - (typ v i j u - ym)| := by ring_nf
          _ ≤ _ := abs_sub _ _
      linarith
    rw [← sq_abs (typ v i j u)]; exact pow_le_pow_left₀ hq0 h2 2
  -- norms bounded
  have hqle1 : q^2 ≤ 1 ∨ (Nb I v W i j lo hi) = ∅ := by
    rcases (Nb I v W i j lo hi).eq_empty_or_nonempty with h | ⟨u, hu⟩
    · exact Or.inr h
    · left; have := htq u hu; have := (hext u hu).ynorm
      nlinarith [abs_nonneg (typ v i j u), sq_abs (typ v i j u)]
  have hρ : 0 < 1 - q^2 + w := by
    rcases hqle1 with h | h
    · linarith
    · exfalso
      have he : {g : Space d | ∃ u ∈ Nb I v W i j lo hi,
          Real.sqrt 3 * t ≤ ⟪g, normalizedDirection v j u⟫} = ∅ := by ext; simp [h]
      rw [he] at hin
      unfold gaussProb at hin; simp at hin
      have : (0:ℝ) < (↑(Mq t))⁻¹ * 8⁻¹ := by positivity
      linarith
  have hnorm : ∀ r ∈ (Nb I v W i j lo hi).image (rdir v i j), ‖r‖ ≤ Real.sqrt (1 - q^2 + w) := by
    intro r hr
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hr
    rw [← Real.sqrt_sq (norm_nonneg _), (hext u hu).rnorm]
    apply Real.sqrt_le_sqrt; have := htq u hu; linarith
  have hcard := cover_le_card_exp _ _ _ _ hcov hnorm (Real.sqrt_pos.2 hρ) hspos
  rw [Real.sq_sqrt hρ.le, show 1 / (16 * (Mq t : ℝ)) = 1 / (16 * (Mq t : ℝ)) from rfl] at hcard
  have hlogd : 0 < ((Nb I v W i j lo hi).image (rdir v i j)).card →
      Real.log (((Nb I v W i j lo hi).image (rdir v i j)).card : ℝ) ≤ 3 * (1 + c) * (t^2/2 + hfun t) :=
    fun _ => log_deg_le c hc I hn t ht0 hmax hphi _
      ((Finset.card_image_le).trans (card_Nb_le I v W i j lo hi))
  have hyb := ybound_real c t (epsq t) (Mq t) _ (hfun t) q w hc ht0 (epsq_pos t).le hspos hM1
    (hfun_pos t ht0).le hq0 hρ hcard (fun h => hlogd (by exact_mod_cast h))
  have hT2 := typeBound_sq c hc
  have hfin := ey_le_real (typeBound c) q ym w (sfun c t) (typeBound_nonneg c) hw0.le hq
    (by rw [hT2]; unfold sfun; rw [← hw]; linarith)
  unfold eyB; rw [← hw]; exact hfin

end RecGaussColoring.Main.RK


open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace RecGaussColoring.Main.RK
open RecGaussColoring.Main RecGaussColoring.Main.T15K Cohen2019.Robust

lemma b_lt_one (b' B ec L : ℝ) (hb : |b' - B| ≤ ec) (hB : |B| ≤ L) (hec : ec < 1 - L) : |b'| < 1 := by
  have : |b'| ≤ |b' - B| + |B| := by
    have := abs_add_le (b' - B) B
    rwa [sub_add_cancel] at this
  linarith

/-- the real inequality closing the new certificate at a single index. -/
lemma final_k (c : ℝ) (hc : 0 < c) (τ : ℝ) (hτ0 : 0 < τ) (hτν : τ < nuZero c / 2)
    (a lam y t e1 e2 e' eyv ecorr ω X1 X2 b' A' : ℝ)
    (ha : |a| ≤ corrBound c) (hlam0 : 0 ≤ lam) (hlamB : lam ≤ Real.sqrt (5 + 3*c))
    (hy : |y| ≤ typeBound c) (ht0 : 0 < t) (hA2 : |A'| ≤ 2)
    (hb' : |b' - transB a y| ≤ ecorr)
    (hA : |A' - transA a y| ≤ Real.sqrt (2 * e') + e' + eyv)
    (hey0 : 0 ≤ eyv) (he'0 : 0 ≤ e')
    (hω : ω = Real.sqrt (2 * e') + e' + eyv + Real.sqrt (2 * ecorr))
    (hωs : ω ≤ nuZero c / 2) (hecs : ecorr < 1 - corrBound c)
    (hF : 2 * |e1 / t| + |e2 / t| + ((3 * Real.sqrt (5 + 3*c) + 2) / Real.sqrt (1 - corrBound c ^ 2)
      + Real.sqrt (5 + 3*c)) * ω + τ * ω < τ * Real.sqrt (1 - corrBound c ^ 2))
    (hX1 : lam * t - e1 ≤ X1)
    (hX2 : (Real.sqrt 3 - Real.sqrt ((5 + 3*c - lam^2) * (Real.sqrt (1 - y^2) ^ 2 - 1 / (1 + c))))
      * t - e2 ≤ X2) :
    nextLambda c a lam y τ * t - 0 ≤ 1 / Real.sqrt (1 - b'^2) * (A' * X1 + Real.sqrt 3 / 2 * X2) := by
  have hL0 := corrBound_nonneg c
  have hL1 := corrBound_lt_one c hc
  have hT1 := typeBound_lt_one c hc
  have h53 : (0:ℝ) < 5 + 3*c := by linarith
  set L := corrBound c with hLdef
  have hP0pos : 0 < 1 - L^2 := by
    have : L^2 < 1 := pow_lt_one₀ hL0 hL1 two_ne_zero
    linarith
  set P0 := Real.sqrt (1 - L^2) with hP0def
  have hP0 : 0 < P0 := Real.sqrt_pos.2 hP0pos
  set Λ := Real.sqrt (5 + 3*c) with hΛdef
  have hΛ0 : 0 ≤ Λ := Real.sqrt_nonneg _
  set Qm := 3 * Λ + 2 with hQmdef
  have hB := abs_transB_le c hc a y ha hy
  have ha1 : |a| ≤ 1 := ha.trans hL1.le
  have hy1 : |y| ≤ 1 := hy.trans hT1.le
  have hy2 : y^2 ≤ c / (1 + c) := by
    rw [← typeBound_sq c hc, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hU : 0 ≤ 1 - y^2 := by
    have : c / (1 + c) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hb'1 : |b'| < 1 := b_lt_one b' _ ecorr L hb' hB hecs
  have h33 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hcy : Real.sqrt (1 - y^2) ^ 2 - 1 / (1 + c) = c / (1 + c) - y^2 := by
    rw [Real.sq_sqrt hU]; field_simp; ring
  set Z := (5 + 3*c - lam^2) * (c / (1 + c) - y^2) with hZ
  have hNL : nextLambda c a lam y τ =
      (lam * transA a y + Real.sqrt 3 / 2 *
        (Real.sqrt 3 - Real.sqrt ((5 + 3*c - lam^2) * (Real.sqrt (1 - y^2) ^ 2 - 1 / (1 + c)))))
        / Real.sqrt (1 - (transB a y)^2) - τ := by
    unfold nextLambda; rw [hcy]
    congr 2; linear_combination (-1/2:ℝ) * h33
  rw [hNL, sub_zero]
  have hsq0 := Real.sqrt_nonneg (2 * e')
  have hsq1 := Real.sqrt_nonneg (2 * ecorr)
  have hω0 : 0 ≤ ω := by rw [hω]; linarith
  have hωge1 : Real.sqrt (2 * e') + e' + eyv ≤ ω := by rw [hω]; linarith
  have hωge2 : Real.sqrt (2 * ecorr) ≤ ω := by rw [hω]; linarith
  have hAlow := transA_lower c hc a y ha hy
  have hA'0 : 0 ≤ A' := by
    have := (abs_le.1 hA).1; linarith
  have hA'2 := (abs_le.1 hA2).2
  have hPP : |Real.sqrt (1 - b'^2) - Real.sqrt (1 - (transB a y)^2)| ≤ ω := by
    refine (sqrt_one_sub_sq_lip _ _ hb'1.le (hB.trans hL1.le)).trans (le_trans ?_ hωge2)
    exact Real.sqrt_le_sqrt (by linarith)
  have hP0le : P0 ≤ Real.sqrt (1 - (transB a y)^2) := by
    apply Real.sqrt_le_sqrt
    have : (transB a y)^2 ≤ L^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hB 2
    linarith
  have hP'pos : 0 < Real.sqrt (1 - b'^2) := by
    apply Real.sqrt_pos.2
    have : b'^2 < 1 := by
      rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg _) hb'1 two_ne_zero
    linarith
  have hQ : |lam * transA a y + Real.sqrt 3 / 2 *
      (Real.sqrt 3 - Real.sqrt ((5 + 3*c - lam^2) * (Real.sqrt (1 - y^2) ^ 2 - 1 / (1 + c))))|
      ≤ Qm := by
    rw [hcy]
    have hQe : lam * transA a y + Real.sqrt 3 / 2 * (Real.sqrt 3 - Real.sqrt Z) =
        lam * transA a y + 3/2 - Real.sqrt 3 / 2 * Real.sqrt Z := by
      linear_combination (1/2:ℝ) * h33
    rw [hQe]
    have hl2 : lam^2 ≤ 5 + 3*c := by
      calc lam^2 ≤ Λ^2 := pow_le_pow_left₀ hlam0 hlamB 2
        _ = 5 + 3*c := Real.sq_sqrt h53.le
    have hcy1 : c / (1 + c) - y^2 ≤ 1 := by
      have : c / (1 + c) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith [sq_nonneg y]
    have hcy0 : 0 ≤ c / (1 + c) - y^2 := by linarith
    have hZle : Z ≤ 5 + 3*c := by
      rw [hZ]
      calc (5 + 3*c - lam^2) * (c / (1 + c) - y^2) ≤ (5 + 3*c - lam^2) * 1 :=
            mul_le_mul_of_nonneg_left hcy1 (by linarith)
        _ ≤ 5 + 3*c := by linarith [sq_nonneg lam]
    have hsZ : Real.sqrt Z ≤ Λ := Real.sqrt_le_sqrt hZle
    have hsZ0 := Real.sqrt_nonneg Z
    have hs3 : Real.sqrt 3 / 2 ≤ 1 := by
      have : Real.sqrt 3 ≤ 2 := by
        rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have hsZ' : Real.sqrt 3 / 2 * Real.sqrt Z ≤ Λ := by
      calc Real.sqrt 3 / 2 * Real.sqrt Z ≤ 1 * Λ := mul_le_mul hs3 hsZ hsZ0 zero_le_one
        _ = Λ := one_mul _
    have hsZ0' : 0 ≤ Real.sqrt 3 / 2 * Real.sqrt Z := by positivity
    have hlA : |lam * transA a y| ≤ 2 * Λ := by
      rw [abs_mul, abs_of_nonneg hlam0]
      calc lam * |transA a y| ≤ Λ * 2 :=
            mul_le_mul hlamB (abs_transA_le _ _ ha1 hy1) (abs_nonneg _) hΛ0
        _ = 2 * Λ := by ring
    have := abs_le.1 hlA
    rw [abs_le]; constructor <;> linarith
  have hcond : 2 * |e1| + |e2| + (Qm / P0 + Λ) * ω * t ≤ τ * (P0 - ω) * t := by
    rw [abs_div, abs_div, abs_of_pos ht0] at hF
    have key := mul_le_mul_of_nonneg_right hF.le ht0.le
    have e1' : (2 * (|e1| / t) + |e2| / t + (Qm / P0 + Λ) * ω + τ * ω) * t =
        2 * |e1| + |e2| + (Qm / P0 + Λ) * ω * t + τ * ω * t := by
      field_simp
    rw [e1'] at key
    have : τ * (P0 - ω) * t = τ * P0 * t - τ * ω * t := by ring
    linarith
  exact final_ineq t lam (transA a y) _ _ _ _ _ _ e1 e2 τ ω P0 Qm Λ
    ht0 hX1 hX2 hA'0 hA'2 (hA.trans hωge1) hPP hP0le hP0 hP'pos hlam0 hlamB hQ
    hτ0.le hω0 hcond


/-- robust version: the coefficient of the projected direction is `β ≈ √3/2`. -/
lemma final_k_rob (c : ℝ) (hc : 0 < c) (τ : ℝ) (hτ0 : 0 < τ) (hτν : τ < nuZero c / 2)
    (a lam y t e1 e2 e' eyv ecorr ω X1 X2 b' A' β εb : ℝ)
    (ha : |a| ≤ corrBound c) (hlam0 : 0 ≤ lam) (hlamB : lam ≤ Real.sqrt (5 + 3*c))
    (hy : |y| ≤ typeBound c) (ht0 : 0 < t) (hA2 : |A'| ≤ 2)
    (hb' : |b' - transB a y| ≤ ecorr)
    (hA : |A' - transA a y| ≤ Real.sqrt (2 * e') + e' + eyv)
    (hey0 : 0 ≤ eyv) (he'0 : 0 ≤ e')
    (hω : ω = Real.sqrt (2 * e') + e' + eyv + Real.sqrt (2 * ecorr))
    (hωs : ω ≤ nuZero c / 2) (hecs : ecorr < 1 - corrBound c)
    (hβ : |β - Real.sqrt 3 / 2| ≤ εb) (hβ0 : 0 ≤ β)
    (hF : 2 * |e1 / t| + (|e2 / t| + 2 * εb * (Real.sqrt 3 + Real.sqrt (5 + 3*c) + |e2 / t|)) +
      ((3 * Real.sqrt (5 + 3*c) + 2) / Real.sqrt (1 - corrBound c ^ 2)
      + Real.sqrt (5 + 3*c)) * ω + τ * ω < τ * Real.sqrt (1 - corrBound c ^ 2))
    (hX1 : lam * t - e1 ≤ X1)
    (hX2 : (Real.sqrt 3 - Real.sqrt ((5 + 3*c - lam^2) * (Real.sqrt (1 - y^2) ^ 2 - 1 / (1 + c))))
      * t - e2 ≤ X2) :
    nextLambda c a lam y τ * t - 0 ≤ 1 / Real.sqrt (1 - b'^2) * (A' * X1 + β * X2) := by
  have hT1 := typeBound_lt_one c hc
  have h53 : (0:ℝ) < 5 + 3*c := by linarith
  have hεb : 0 ≤ εb := le_trans (abs_nonneg _) hβ
  set Λ := Real.sqrt (5 + 3*c) with hΛdef
  have hΛ0 : 0 ≤ Λ := Real.sqrt_nonneg _
  have hy2 : y^2 ≤ c / (1 + c) := by
    rw [← typeBound_sq c hc, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hU : 0 ≤ 1 - y^2 := by
    have : c / (1 + c) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hcy : Real.sqrt (1 - y^2) ^ 2 - 1 / (1 + c) = c / (1 + c) - y^2 := by
    rw [Real.sq_sqrt hU]; field_simp; ring
  set K := Real.sqrt 3 - Real.sqrt ((5 + 3*c - lam^2) * (Real.sqrt (1 - y^2) ^ 2 - 1 / (1 + c)))
    with hK
  have hKb : |K| ≤ Real.sqrt 3 + Λ := by
    have hl2 : lam^2 ≤ 5 + 3*c := by
      calc lam^2 ≤ Λ^2 := pow_le_pow_left₀ hlam0 hlamB 2
        _ = 5 + 3*c := Real.sq_sqrt h53.le
    have hcy1 : c / (1 + c) - y^2 ≤ 1 := by
      have : c / (1 + c) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith [sq_nonneg y]
    have hcy0 : 0 ≤ c / (1 + c) - y^2 := by linarith
    have hZle : (5 + 3*c - lam^2) * (c / (1 + c) - y^2) ≤ 5 + 3*c := by
      calc (5 + 3*c - lam^2) * (c / (1 + c) - y^2) ≤ (5 + 3*c - lam^2) * 1 :=
            mul_le_mul_of_nonneg_left hcy1 (by linarith)
        _ ≤ 5 + 3*c := by linarith [sq_nonneg lam]
    have hsZ : Real.sqrt ((5 + 3*c - lam^2) * (Real.sqrt (1 - y^2) ^ 2 - 1 / (1 + c))) ≤ Λ := by
      rw [hcy]; exact Real.sqrt_le_sqrt hZle
    have := Real.sqrt_nonneg ((5 + 3*c - lam^2) * (Real.sqrt (1 - y^2) ^ 2 - 1 / (1 + c)))
    have := Real.sqrt_nonneg 3
    rw [hK, abs_le]; constructor <;> linarith
  have h3 : 0 < Real.sqrt 3 := by positivity
  have h33 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3le : 1 ≤ Real.sqrt 3 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  obtain ⟨R, hR⟩ : ∃ R, R = (Real.sqrt 3 + Λ) * t + |e2| := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hL2 : |K * t - e2| ≤ R := by
    calc |K * t - e2| ≤ |K * t| + |e2| := abs_sub _ _
      _ = |K| * t + |e2| := by rw [abs_mul, abs_of_pos ht0]
      _ ≤ R := by rw [hR]; nlinarith
  clear_value K
  obtain ⟨e2', he2'⟩ : ∃ e2', e2' = e2 + 2 / Real.sqrt 3 * εb * R := ⟨_, rfl⟩
  obtain ⟨X2', hX2'⟩ : ∃ X2', X2' = 2 / Real.sqrt 3 * β * X2 := ⟨_, rfl⟩
  have hβX : β * X2 = Real.sqrt 3 / 2 * X2' := by
    rw [hX2']; field_simp
  have hX2n : K * t - e2' ≤ X2' := by
    have h1 : β * (K * t - e2) ≤ β * X2 := mul_le_mul_of_nonneg_left hX2 hβ0
    have h4 : |(β - Real.sqrt 3 / 2) * (K * t - e2)| ≤ εb * R := by
      rw [abs_mul]; exact mul_le_mul hβ hL2 (abs_nonneg _) hεb
    have h2 := (abs_le.1 h4).1
    have h5 : Real.sqrt 3 / 2 * (K * t - e2') = Real.sqrt 3 / 2 * (K * t - e2) - εb * R := by
      rw [he2']; field_simp; ring
    have h6 : Real.sqrt 3 / 2 * (K * t - e2') ≤ Real.sqrt 3 / 2 * X2' := by
      rw [← hβX, h5]
      have e7 : β * (K * t - e2) = Real.sqrt 3 / 2 * (K * t - e2) +
          (β - Real.sqrt 3 / 2) * (K * t - e2) := by ring
      linarith
    exact le_of_mul_le_mul_left h6 (by positivity)
  have he2'b : |e2' / t| ≤ |e2 / t| + 2 * εb * (Real.sqrt 3 + Λ + |e2 / t|) := by
    have hk : 2 / Real.sqrt 3 ≤ 2 := by rw [div_le_iff₀ h3]; linarith
    have hRt : R / t = Real.sqrt 3 + Λ + |e2 / t| := by
      rw [hR, abs_div, abs_of_pos ht0]; field_simp
    have hsplit : e2' / t = e2 / t + 2 / Real.sqrt 3 * εb * (R / t) := by
      rw [he2']; field_simp
    rw [hsplit, hRt]
    refine (abs_add_le _ _).trans ?_
    have h0 : 0 ≤ Real.sqrt 3 + Λ + |e2 / t| := by positivity
    have hnn : 0 ≤ 2 / Real.sqrt 3 * εb * (Real.sqrt 3 + Λ + |e2 / t|) :=
      mul_nonneg (mul_nonneg (by positivity) hεb) h0
    rw [abs_of_nonneg hnn]
    have := mul_le_mul_of_nonneg_right hk (mul_nonneg hεb h0)
    have e8 : 2 / Real.sqrt 3 * εb * (Real.sqrt 3 + Λ + |e2 / t|) =
        2 / Real.sqrt 3 * (εb * (Real.sqrt 3 + Λ + |e2 / t|)) := by ring
    have e9 : 2 * εb * (Real.sqrt 3 + Λ + |e2 / t|) = 2 * (εb * (Real.sqrt 3 + Λ + |e2 / t|)) := by ring
    linarith
  have hF' : 2 * |e1 / t| + |e2' / t| + ((3 * Real.sqrt (5 + 3*c) + 2) /
      Real.sqrt (1 - corrBound c ^ 2) + Real.sqrt (5 + 3*c)) * ω + τ * ω <
      τ * Real.sqrt (1 - corrBound c ^ 2) := by linarith
  rw [hβX]
  exact final_k c hc τ hτ0 hτν a lam y t e1 e2' e' eyv ecorr ω X1 X2' b' A' ha hlam0 hlamB hy
    ht0 hA2 hb' hA hey0 he'0 hω hωs hecs hF' hX1 (by rw [← hK]; exact hX2n)

end RecGaussColoring.Main.RK


open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace RecGaussColoring.Main.RK
open RecGaussColoring.Main RecGaussColoring.Main.T15K Cohen2019.Robust

lemma coefA_le {n d : ℕ} (v : Fin n → Space d) (i j u : Fin n) (h : ExtFacts v i j u)
    (hjv : |⟪v i, v j⟫| < 1) (hju : |⟪v j, v u⟫| ≤ 1) : |coefA v i j u| ≤ 2 := by
  have hty := h.ynorm
  have hb1 : bco v j u ≤ 1 := by
    unfold bco; rw [Real.sqrt_le_one]; nlinarith [sq_nonneg ⟪v j, v u⟫]
  have hb0 : 0 ≤ bco v j u := Real.sqrt_nonneg _
  have hp1 : Real.sqrt (1 - ⟪v i, v j⟫^2) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith [sq_nonneg ⟪v i, v j⟫]
  have hp0 := Real.sqrt_nonneg (1 - ⟪v i, v j⟫^2)
  unfold coefA
  have e1 : |bco v j u * ⟪v i, v j⟫ * typ v i j u| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hb0]
    have := abs_nonneg ⟪v i, v j⟫; have := abs_nonneg (typ v i j u)
    have h1 : |⟪v i, v j⟫| * |typ v i j u| ≤ 1 := by nlinarith
    nlinarith
  have e2 : |⟪v j, v u⟫ * Real.sqrt (1 - ⟪v i, v j⟫^2)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hp0]; nlinarith [abs_nonneg ⟪v j, v u⟫]
  have := abs_sub (bco v j u * ⟪v i, v j⟫ * typ v i j u) (⟪v j, v u⟫ * Real.sqrt (1 - ⟪v i, v j⟫^2))
  linarith

set_option maxHeartbeats 4000000 in
theorem ext_main (c : ℝ) (hc : 0 < c) (hcD : c < cDagger)
    (D : CertificateData) (t : ℕ → ℝ) (hD : RobustSetting c D t)
    (τ : ℝ) (hτ0 : 0 < τ) (hτν : τ < nuZero c/2)
    (l : ℕ) (hl : 1 ≤ l)
    (S : (k : ℕ) → Finset (Fin (D.graph k).n)) (a lam : ℕ → ℝ)
    (ha : ∀ k, |a k| ≤ corrBound c)
    (hlam : ∀ k, 0 ≤ lam k ∧ lam k ≤ Real.sqrt (5+3*c))
    (hcert : AsymptoticCertificate D t l S a lam) :
    ∃ (y lo hi : ℕ → ℝ) (Sm : (k : ℕ) → Finset (Fin (D.graph k).n)),
      (∀ k, y k ∈ Set.Icc (-typeBound c) (typeBound c)) ∧
      (∀ᶠ k in atTop, Sm k ⊆ S k ∧ -1 ≤ lo k ∧ lo k ≤ hi k ∧ hi k ≤ 1 ∧
        hi k - lo k ≤ (Real.log (t k))^(-2 : ℤ)) ∧
      AsymptoticCertificate D t (l+1) (fun k => newSet D k (Sm k) (lo k) (hi k))
        (fun k => transB (a k) (y k)) (fun k => nextLambda c (a k) (lam k) (y k) τ) := by
  classical
  obtain ⟨hn, κ, hκv, hset⟩ := hD
  have hκs : ∀ᶠ k in atTop, κ k < 1/2 := hκv.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨e, f, he, hf, ⟨⟨_hA1, ⟨e', he', hcorr⟩, hcov⟩, hwalk⟩⟩ := hcert
  have h53 : (0:ℝ) < 5 + 3*c := by linarith
  have hT0 := typeBound_nonneg c
  have hT1 := typeBound_lt_one c hc
  have hL0 := corrBound_nonneg c
  have hL1 := corrBound_lt_one c hc
  set T := typeBound c with hTdef
  set L := corrBound c with hLdef
  -- t → ∞
  have ht : Tendsto t atTop atTop := by
    apply tendsto_of_phiTail
    have h1 : Tendsto (fun k => ((D.graph k).n : ℝ)^(-(1/(5+3*c)))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by positivity)).comp (tendsto_natCast_atTop_atTop.comp hn)
    refine h1.congr' ?_
    filter_upwards [hset] with k hk
    rw [hk.2.2.2.2.1, neg_div]
  -- selection
  have hsel : ∀ k, ∃ m : ℕ, ∃ Sm : Finset (Fin (D.graph k).n),
      ((∀ j ∈ S k, IsCover (robustDirections (D.graph k) (D.vectors k) (D.region k) j)
          (Real.sqrt 3 * t k) (1/8)) ∧
       (∀ j ∈ S k, ∀ u ∈ D.region k, (D.graph k).G.Adj j u →
          |typ (D.vectors k) (D.root k) j u| ≤ 1) ∧
       Real.exp (-f k) ≤ gaussProb {g | ∃ j ∈ S k,
          lam k * t k - e k ≤ ⟪g, -normalizedDirection (D.vectors k) (D.root k) j⟫}) →
      (m < Mq (t k) ∧ Sm ⊆ S k ∧
        Real.exp (-f k) / Mq (t k) ≤ gaussProb {g | ∃ j ∈ Sm,
          lam k * t k - e k ≤ ⟪g, -normalizedDirection (D.vectors k) (D.root k) j⟫} ∧
        ∀ j ∈ Sm, 1 / (8 * (Mq (t k) : ℝ)) ≤ gaussProb {g | ∃ u ∈ Nb (D.graph k) (D.vectors k)
          (D.region k) (D.root k) j (ilo (Mq (t k)) m) (ihi (Mq (t k)) m),
          Real.sqrt 3 * t k ≤ ⟪g, normalizedDirection (D.vectors k) j u⟫}) := by
    intro k
    by_cases h : ((∀ j ∈ S k, IsCover (robustDirections (D.graph k) (D.vectors k) (D.region k) j)
          (Real.sqrt 3 * t k) (1/8)) ∧
       (∀ j ∈ S k, ∀ u ∈ D.region k, (D.graph k).G.Adj j u →
          |typ (D.vectors k) (D.root k) j u| ≤ 1) ∧
       Real.exp (-f k) ≤ gaussProb {g | ∃ j ∈ S k,
          lam k * t k - e k ≤ ⟪g, -normalizedDirection (D.vectors k) (D.root k) j⟫})
    · obtain ⟨m, hm, Sm, hSm, h1, h2⟩ := select (D.vectors k) (D.region k) (S k) (D.root k)
        (Mq (t k)) (Mq_pos _) (t k) _ _ h.1 h.2.1 h.2.2
      exact ⟨m, Sm, fun _ => ⟨hm, hSm, h1, h2⟩⟩
    · exact ⟨0, ∅, fun h' => absurd h' h⟩
  choose m Sm hSm using hsel
  set M : ℕ → ℕ := fun k => Mq (t k) with hMdef
  set lo : ℕ → ℝ := fun k => ilo (M k) (m k) with hlodef
  set hi : ℕ → ℝ := fun k => ihi (M k) (m k) with hhidef
  set ym : ℕ → ℝ := fun k => (lo k + hi k) / 2 with hymdef
  set y : ℕ → ℝ := fun k => clampT T (ym k) with hydef
  have hwid : ∀ k, hi k - lo k = 2 / M k := fun k => ihi_sub_ilo _ _
  have hMpos : ∀ k, (0:ℝ) < M k := fun k => by exact_mod_cast Mq_pos _
  have hyT : ∀ k, |y k| ≤ T := fun k => clampT_abs _ _ hT0
  have hy2 : ∀ k, (y k)^2 ≤ c / (1 + c) := fun k => by
    rw [← typeBound_sq c hc, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hyT k) 2
  -- the good event
  have hgood : ∀ᶠ k in atTop, 1 < t k ∧
      ThreeColorable (D.graph k) ∧ (∀ i, ‖D.vectors k i‖ = 1) ∧
      (∀ i j, (D.graph k).G.Adj i j → |⟪D.vectors k i, D.vectors k j⟫ + 1/2| ≤ κ k) ∧ κ k < 1/2 ∧
      (maxDeg (D.graph k) : ℝ) ≤ ((D.graph k).n : ℝ)^(sparseExponent c) ∧
      PhiTail (t k) = ((D.graph k).n : ℝ)^(-1/(5+3*c)) ∧ 1 ≤ (D.graph k).n ∧
      RobustLocalCovers (D.graph k) (D.vectors k) (D.region k) (t k) ∧
      (∀ j ∈ S k, |⟪D.vectors k (D.root k), D.vectors k j⟫ - a k| ≤ e' k) ∧
      (∀ j ∈ S k, |⟪D.vectors k (D.root k), D.vectors k j⟫| < 1) ∧
      IsCover ((S k).image (normalizedDirection (D.vectors k) (D.root k))) (lam k * t k - e k)
        (Real.exp (-f k)) ∧
      (∀ j ∈ S k, WalkEndpoint (D.graph k) (D.region k) l (D.root k) j) := by
    filter_upwards [ht.eventually (eventually_gt_atTop 1), hset, hcorr, hcov, hwalk,
      hn.eventually (eventually_ge_atTop 1), hκs] with k h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2.1, h2.2.1, h2.2.2.1, h7, h2.2.2.2.1, h2.2.2.2.2.1, h6, h2.2.2.2.2.2.2.2,
      h3, h4.1, h4.2, h5⟩
  -- the selection applies on the good event
  have hselk : ∀ᶠ k in atTop, m k < M k ∧ Sm k ⊆ S k ∧
      Real.exp (-f k) / M k ≤ gaussProb {g | ∃ j ∈ Sm k,
          lam k * t k - e k ≤ ⟪g, -normalizedDirection (D.vectors k) (D.root k) j⟫} ∧
      ∀ j ∈ Sm k, 1 / (8 * (M k : ℝ)) ≤ gaussProb {g | ∃ u ∈ Nb (D.graph k) (D.vectors k)
          (D.region k) (D.root k) j (lo k) (hi k),
          Real.sqrt 3 * t k ≤ ⟪g, normalizedDirection (D.vectors k) j u⟫} := by
    filter_upwards [hgood] with k hk
    obtain ⟨_, _, hv1, hve, hκk, _, _, _, hloc, _, haS, hcv, hwk⟩ := hk
    apply hSm k
    refine ⟨fun j hj => hloc j (walk_mem _ _ l hl _ _ (hwk j hj)), ?_, neg_cover _ _ _ _ hcv⟩
    intro j hj u _ hadj
    exact (extFacts_of _ _ (κ k) hv1 hve hκk _ j u hadj (haS j hj)).ynorm
  have hSmS : ∀ᶠ k in atTop, Sm k ⊆ S k := hselk.mono fun k h => h.2.1
  -- epsilon smaller than t
  have hev2 : ∀ᶠ k in atTop, epsq (t k) < t k := by
    have h1 := (tendsto_epsq_div.comp ht).eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
    filter_upwards [h1, ht.eventually (eventually_gt_atTop 0)] with k hk htk
    simp only [Function.comp] at hk
    rwa [div_lt_one htk] at hk
  -- the type error
  set ey : ℕ → ℝ := fun k => (hi k - lo k) / 2 + max (|ym k| - T) 0 with heydef
  have hey0 : ∀ k, 0 ≤ ey k := fun k => by
    have : 0 ≤ hi k - lo k := by rw [hwid]; exact (div_pos two_pos (hMpos k)).le
    have := le_max_right (|ym k| - T) 0
    simp only [heydef]; linarith
  have hSmne : ∀ᶠ k in atTop, (Sm k).Nonempty := by
    filter_upwards [hselk] with k hs
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h := hs.2.2.1
    have he : {g : Space (D.dim k) | ∃ j ∈ Sm k,
        lam k * t k - e k ≤ ⟪g, -normalizedDirection (D.vectors k) (D.root k) j⟫} = ∅ := by
      ext; simp [hne]
    rw [he] at h
    unfold gaussProb at h; simp at h
    have : 0 < Real.exp (-f k) / M k := div_pos (Real.exp_pos _) (hMpos k)
    linarith
  have heyB : ∀ᶠ k in atTop, ey k ≤ eyB c (t k) := by
    filter_upwards [hgood, hselk, hev2, hSmne] with k hk hs hε hne
    obtain ⟨h1, _, hv1, hve, hκk, hmax, hphi, hn1, _, _, haS, _, _⟩ := hk
    obtain ⟨j, hj⟩ := hne
    exact ey_bound_k c hc (D.graph k) (D.vectors k) (κ k) hv1 hve hκk (D.region k) (D.root k) j
      (haS j (hs.2.1 hj)) (t k) h1 hε (lo k) (hi k) (hwid k) (hs.2.2.2 j hj) hn1 hmax hphi
  have hey : Tendsto ey atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall hey0) heyB ((tendsto_eyB c hc).comp ht)
  -- error terms
  set κ2 : ℕ → ℝ := fun k => κ k + Real.sqrt (2 * κ k) with hκ2def
  have hκ2 : Tendsto κ2 atTop (𝓝 0) := by
    have := hκv.add (vanishes_sqrt κ hκv)
    rw [show (0:ℝ) = 0 + 0 by simp]; exact this
  set ecorr : ℕ → ℝ := fun k => e' k / 2 + Real.sqrt 3 / 2 * (Real.sqrt (2 * e' k) + ey k) + κ2 k
    with hecdef
  set ω : ℕ → ℝ := fun k => Real.sqrt (2 * e' k) + e' k + (ey k + κ2 k) + Real.sqrt (2 * ecorr k)
    with hωdef
  have hsq' := vanishes_sqrt e' he'
  have hecorr : Tendsto ecorr atTop (𝓝 0) := by
    have := ((he'.div_const 2).add ((hsq'.add hey).const_mul (Real.sqrt 3 / 2))).add hκ2
    rw [show (0:ℝ) = 0 / 2 + Real.sqrt 3 / 2 * (0 + 0) + 0 by simp]; exact this
  have hω : Tendsto ω atTop (𝓝 0) := by
    have := ((hsq'.add he').add (hey.add hκ2)).add (vanishes_sqrt ecorr hecorr)
    rw [show (0:ℝ) = 0 + 0 + (0 + 0) + 0 by simp]; exact this
  have hsκ : Tendsto (fun k => Real.sqrt (2 * κ k)) atTop (𝓝 0) := vanishes_sqrt κ hκv
  -- the families for Lemma 2.5
  set X : (k : ℕ) → Finset (Space (D.dim k)) := fun k =>
    (Sm k).image (fun j => -normalizedDirection (D.vectors k) (D.root k) j) with hXdef
  set Y : (k : ℕ) → Space (D.dim k) → Finset (Space (D.dim k)) := fun k x =>
    if h : ∃ j ∈ Sm k, -normalizedDirection (D.vectors k) (D.root k) j = x then
      (Nb (D.graph k) (D.vectors k) (D.region k) (D.root k) h.choose (lo k) (hi k)).image
        (rdir (D.vectors k) (D.root k) h.choose)
    else ∅ with hYdef
  have hYx : ∀ k, ∀ x ∈ X k, ∃ j ∈ Sm k, -normalizedDirection (D.vectors k) (D.root k) j = x ∧
      Y k x = (Nb (D.graph k) (D.vectors k) (D.region k) (D.root k) j (lo k) (hi k)).image
        (rdir (D.vectors k) (D.root k) j) := by
    intro k x hx
    have h : ∃ j ∈ Sm k, -normalizedDirection (D.vectors k) (D.root k) j = x := by
      simpa [hXdef] using hx
    refine ⟨h.choose, h.choose_spec.1, h.choose_spec.2, ?_⟩
    simp only [hYdef, dif_pos h]
  have h2M : Tendsto (fun k => hi k - lo k) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := (2:ℝ)).div_atTop tendsto_Mq).comp ht
    refine this.congr' (Eventually.of_forall fun k => ?_)
    simp only [Function.comp]; rw [hwid]
  have hfX : SmallOSq (fun k => f k + Real.log (M k)) t := by
    unfold SmallOSq SmallO at *
    have h1 := (tendsto_logM_div 1 le_rfl).comp ht
    have := hf.add h1
    rw [add_zero] at this
    refine this.congr' (Eventually.of_forall fun k => ?_)
    simp only [Function.comp, one_mul]; rw [add_div]
  have hlX : SmallOSq (fun k => (5 + 3*c) * hfun (t k)) t := by
    unfold SmallOSq SmallO
    have := (tendsto_hfun.comp ht).const_mul (5 + 3*c)
    rw [mul_zero] at this
    refine this.congr' (Eventually.of_forall fun k => ?_)
    simp only [Function.comp]; rw [mul_div_assoc]
  have hlY : SmallOSq (fun k => 3 * (1 + c) * hfun (t k)) t := by
    unfold SmallOSq SmallO
    have := (tendsto_hfun.comp ht).const_mul (3 * (1 + c))
    rw [mul_zero] at this
    refine this.congr' (Eventually.of_forall fun k => ?_)
    simp only [Function.comp]; rw [mul_div_assoc]
  have heY : SmallO (fun k => epsq (t k)) t := tendsto_epsq_div.comp ht
  have hfY : SmallOSq (fun k => Real.log (16 * M k)) t := (tendsto_logM_div 16 (by norm_num)).comp ht
  have hnY : Vanishes (fun k => Real.sqrt (2 * (hi k - lo k))) := vanishes_sqrt _ h2M
  have hU : ∀ k, 0 ≤ 1 - (y k)^2 := fun k => by
    have := hy2 k; have : c / (1 + c) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hb : ∃ B : ℝ, ∀ k, |lam k| ≤ B ∧ |(fun _ => 5 + 3*c) k| ≤ B ∧
      |(fun k => Real.sqrt (1 - (y k)^2)) k| ≤ B := by
    refine ⟨Real.sqrt (5 + 3*c) + (5 + 3*c) + 1, fun k => ⟨?_, ?_, ?_⟩⟩
    · rw [abs_of_nonneg (hlam k).1]; have := (hlam k).2; linarith
    · simp only; rw [abs_of_pos h53]; have := Real.sqrt_nonneg (5 + 3*c); linarith
    · simp only; rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      have : Real.sqrt (1 - (y k)^2) ≤ 1 := by
        rw [Real.sqrt_le_one]; nlinarith [sq_nonneg (y k)]
      have := Real.sqrt_nonneg (5 + 3*c); linarith
  have hdata : ∀ᶠ k in atTop,
      0 ≤ (fun _ => 5 + 3*c) k ∧ 0 ≤ lam k ∧ lam k ≤ Real.sqrt ((fun _ => 5 + 3*c) k) ∧
      1/(1+c) ≤ ((fun k => Real.sqrt (1 - (y k)^2)) k)^2 ∧
      IsCover (X k) (lam k*t k-e k) (Real.exp (-(fun k => f k + Real.log (M k)) k)) ∧
      (∀ x ∈ X k, ‖x‖ ≤ 1) ∧
      Real.log ((X k).card : ℝ) ≤ (fun _ => 5 + 3*c) k/2*(t k)^2+(fun k => (5 + 3*c) * hfun (t k)) k ∧
      ∀ x ∈ X k,
        (∀ yv ∈ Y k x, ⟪yv,x⟫ = 0) ∧
        IsCover (Y k x) (Real.sqrt 3*t k-(fun k => epsq (t k)) k)
          (Real.exp (-(fun k => Real.log (16 * M k)) k)) ∧
        (∀ yv ∈ Y k x, ‖yv‖ ≤ (fun k => Real.sqrt (1 - (y k)^2)) k +
          (fun k => Real.sqrt (2 * (hi k - lo k))) k) ∧
        Real.log ((Y k x).card : ℝ) ≤ 3*(1+c)/2*(t k)^2+(fun k => 3 * (1 + c) * hfun (t k)) k := by
    filter_upwards [hgood, hselk] with k hk hs
    obtain ⟨h1, _, hv1, hve, hκk, hmax, hphi, hn1, _, _, haS, _, _⟩ := hk
    have ht0 : 0 < t k := by linarith
    have hM1 : (1:ℝ) ≤ M k := by exact_mod_cast Mq_pos (t k)
    refine ⟨h53.le, (hlam k).1, (hlam k).2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Real.sq_sqrt (hU k)]
      have := hy2 k
      have e1 : 1 / (1 + c) = 1 - c / (1 + c) := by field_simp; ring
      linarith
    · unfold IsCover
      skip
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log (hMpos k), ← div_eq_mul_inv]
      refine hs.2.2.1.trans (le_of_eq ?_)
      congr 1; ext g; simp [hXdef]
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      rw [norm_neg, norm_normalizedDirection _ _ _ (hv1 _) (hv1 _) (haS j (hs.2.1 hj))]
    · skip
      have := log_n_le c hc (D.graph k).n (X k).card
        (Finset.card_image_le.trans ((Finset.card_le_univ _).trans (by simp))) hn1 (t k) ht0 hphi
      linarith
    · intro x hx
      obtain ⟨j, hj, rfl, hY⟩ := hYx k x hx
      have hjS := haS j (hs.2.1 hj)
      have hext : ∀ u ∈ Nb (D.graph k) (D.vectors k) (D.region k) (D.root k) j (lo k) (hi k),
          ExtFacts (D.vectors k) (D.root k) j u := fun u hu =>
        extFacts_of _ _ (κ k) hv1 hve hκk _ j u (mem_Nb.1 hu).2.1 hjS
      rw [hY]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro yv hyv
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hyv
        rw [inner_neg_right, (hext u hu).rorth, neg_zero]
      · skip
        rw [Real.exp_neg, Real.exp_log (by positivity), ← one_div]
        exact proj_cover _ _ _ _ j (lo k) (hi k) (t k) (M k) (Mq_pos _) (epsq (t k)) (epsq_pos _)
          (exp_epsq _) (norm_zdir _ _ _ (hv1 _) (hv1 _) hjS) (fun u hu => (hext u hu).enorm)
          (hs.2.2.2 j hj)
      · intro yv hyv
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hyv
        have hw2 : hi k - lo k ≤ 2 := by
          rw [hwid, div_le_iff₀ (hMpos k)]; linarith
        exact rnorm_le c hc _ _ _ _ (hext u hu) (lo k) (hi k) (mem_Nb.1 hu).2.2 hw2
      · have := log_deg_le c hc (D.graph k) hn1 (t k) ht0 hmax hphi _
          ((Finset.card_image_le (s := Nb (D.graph k) (D.vectors k) (D.region k) (D.root k) j
            (lo k) (hi k)) (f := rdir (D.vectors k) (D.root k) j)).trans
            (card_Nb_le _ _ _ _ _ _ _))
        linarith
  obtain ⟨e₁, e₂, f₂, he₁, he₂, hf₂, hev⟩ := lemma_2_5 c hc D.dim t lam (fun _ => 5 + 3*c)
    (fun k => Real.sqrt (1 - (y k)^2)) ht hb X Y e (fun k => f k + Real.log (M k))
    (fun k => (5 + 3*c) * hfun (t k)) (fun k => epsq (t k)) (fun k => Real.log (16 * M k))
    (fun k => Real.sqrt (2 * (hi k - lo k))) (fun k => 3 * (1 + c) * hfun (t k))
    he hfX hlX heY hfY hnY hlY hdata
  -- eventual smallness
  have hP0pos : 0 < 1 - L^2 := by nlinarith
  set P0 := Real.sqrt (1 - L^2) with hP0def
  have hP0 : 0 < P0 := Real.sqrt_pos.2 hP0pos
  set Λ := Real.sqrt (5 + 3*c) with hΛdef
  have hΛ0 : 0 ≤ Λ := Real.sqrt_nonneg _
  set Qm := 3 * Λ + 2 with hQmdef
  have hν : 0 < nuZero c / 2 := by linarith
  have hωs : ∀ᶠ k in atTop, ω k ≤ nuZero c / 2 :=
    hω.eventually (ge_mem_nhds hν)
  have hecs : ∀ᶠ k in atTop, ecorr k < 1 - L :=
    hecorr.eventually (gt_mem_nhds (by linarith))
  have hF : ∀ᶠ k in atTop, 2 * |e₁ k / t k| + (|e₂ k / t k| + 2 * Real.sqrt (2 * κ k) *
      (Real.sqrt 3 + Real.sqrt (5 + 3*c) + |e₂ k / t k|)) + (Qm / P0 + Λ) * ω k + τ * ω k
      < τ * P0 := by
    have h := (((he₁.abs.const_mul 2).add (he₂.abs.add ((hsκ.const_mul 2).mul
      ((tendsto_const_nhds (x := Real.sqrt 3 + Real.sqrt (5 + 3*c))).add he₂.abs)))).add
      (hω.const_mul (Qm / P0 + Λ))).add (hω.const_mul τ)
    exact h.eventually (gt_mem_nhds (by norm_num; exact mul_pos hτ0 hP0))
  refine ⟨y, lo, hi, Sm, fun k => clampT_mem _ _ hT0, ?_, ?_⟩
  · filter_upwards [hselk, hgood] with k hs hk
    obtain ⟨h1, -⟩ := hk
    obtain ⟨a1, a2, a3⟩ := ilo_ihi (M k) (m k) hs.1
    refine ⟨hs.2.1, a1, a2, a3, ?_⟩
    rw [hwid]; exact width_le (t k) h1
  refine ⟨fun _ => 0, f₂, by unfold SmallO; simp, hf₂, ⟨⟨?_, ⟨ecorr, hecorr, ?_⟩, ?_⟩, ?_⟩⟩
  · refine Eventually.of_forall fun k => ?_
    have := abs_transB_le c hc (a k) (y k) (ha k) (hyT k)
    rw [abs_le] at this; constructor <;> linarith
  · filter_upwards [hgood, hselk] with k hk hs
    obtain ⟨_, _, hv1, hve, hκk, _, _, _, _, hcr, haS, _, _⟩ := hk
    intro u hu
    obtain ⟨_, j, hj, hadj, hty⟩ := mem_newSet.1 hu
    have hjS := hs.2.1 hj
    obtain ⟨_, h2, _⟩ := ext_errors c hc _ _ j u
      (extFacts_of _ _ (κ k) hv1 hve hκk _ j u hadj (haS j hjS))
      (a k) (e' k) (lo k) (hi k) (κ k) (haS j hjS) ((ha k).trans hL1.le) (hcr j hjS) hty
      (hve j u hadj) hκk.le
    exact h2
  · filter_upwards [hgood, hselk, hev, hωs, hecs, hF] with k hk hs hevk hωk heck hFk
    obtain ⟨h1, _, hv1, hve, hκk, _, _, _, _, hcr, haS, _, _⟩ := hk
    have ht0 : 0 < t k := by linarith
    have hB := abs_transB_le c hc (a k) (y k) (ha k) (hyT k)
    have ha1 : |a k| ≤ 1 := (ha k).trans hL1.le
    -- per-neighbour facts
    have hper : ∀ j ∈ Sm k, ∀ u, (D.graph k).G.Adj j u →
        typ (D.vectors k) (D.root k) j u ∈ Set.Icc (lo k) (hi k) →
        ExtFacts (D.vectors k) (D.root k) j u ∧ 0 ≤ e' k ∧
        |⟪D.vectors k (D.root k), D.vectors k u⟫ - transB (a k) (y k)| ≤ ecorr k ∧
        |coefA (D.vectors k) (D.root k) j u -
          transA (a k) (y k)| ≤ Real.sqrt (2 * e' k) + e' k + (ey k + κ2 k) ∧
        |⟪D.vectors k (D.root k), D.vectors k j⟫| < 1 ∧
        |coefA (D.vectors k) (D.root k) j u| ≤ 2 ∧
        |bco (D.vectors k) j u - Real.sqrt 3 / 2| ≤ Real.sqrt (2 * κ k) := by
      intro j hj u hadj hty
      have hjS := hs.2.1 hj
      have hext := extFacts_of _ _ (κ k) hv1 hve hκk _ j u hadj (haS j hjS)
      obtain ⟨_, h2, h3⟩ := ext_errors c hc _ _ j u hext (a k) (e' k) (lo k) (hi k) (κ k) (haS j hjS)
        ha1 (hcr j hjS) hty (hve j u hadj) hκk.le
      have hju : |⟪D.vectors k j, D.vectors k u⟫| ≤ 1 := by
        have := hve j u hadj; rw [abs_le] at this ⊢; constructor <;> linarith
      exact ⟨hext, le_trans (abs_nonneg _) (hcr j hjS), h2, h3, haS j hjS,
        coefA_le _ _ _ _ hext (haS j hjS) hju, bco_err _ j u (κ k) (hve j u hadj) hκk.le⟩
    refine ⟨fun u hu => ?_, ?_⟩
    · obtain ⟨_, j, hj, hadj, hty⟩ := mem_newSet.1 hu
      exact b_lt_one _ _ _ _ (hper j hj u hadj hty).2.2.1 hB heck
    unfold IsCover
    refine hevk.trans (gaussProb_mono ?_)
    intro g hg
    obtain ⟨x, hx, yv, hyv, hX1, hX2⟩ := hg
    obtain ⟨j, hj, rfl, hY⟩ := hYx k x hx
    rw [hY] at hyv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hyv
    obtain ⟨huW, hadj, hty⟩ := mem_Nb.1 hu
    obtain ⟨hext, he'0, hbc, hAc, haj, hA2, hβ⟩ := hper j hj u hadj hty
    have huN : u ∈ newSet D k (Sm k) (lo k) (hi k) := mem_newSet.2 ⟨huW, j, hj, hadj, hty⟩
    refine ⟨normalizedDirection (D.vectors k) (D.root k) u, Finset.mem_image_of_mem _ huN, ?_⟩
    rw [inner_new_dir _ _ j u hext g]
    have hey0' : 0 ≤ ey k + κ2 k := by
      have := hey0 k; have := Real.sqrt_nonneg (2 * κ k)
      have : 0 ≤ κ k := le_trans (abs_nonneg _) (hve j u hadj)
      simp only [hκ2def]; linarith
    exact final_k_rob c hc τ hτ0 hτν (a k) (lam k) (y k) (t k) (e₁ k) (e₂ k) (e' k) (ey k + κ2 k)
      (ecorr k) (ω k) _ _ _ _ _ (Real.sqrt (2 * κ k)) (ha k) (hlam k).1 (hlam k).2 (hyT k) ht0
      hA2 hbc hAc hey0' he'0 rfl hωk heck hβ (bco_nonneg _ _ _) hFk hX1 hX2
  · filter_upwards [hgood, hselk] with k hk hs
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hwk⟩ := hk
    intro u hu
    obtain ⟨huW, j, hj, hadj, -⟩ := mem_newSet.1 hu
    have hw := hwk j (hs.2.1 hj)
    exact ⟨huW, j, walk_mem _ _ l hl _ _ hw, hw, hadj⟩

end RecGaussColoring.Main.RK


open RecGaussColoring.Main RecGaussColoring.Main.T15K

theorem solution (c : ℝ) (hc : 0 < c) (hcD : c < cDagger)
    (D : CertificateData) (t : ℕ → ℝ) (hD : RobustSetting c D t)
    (τ : ℝ) (hτ0 : 0 < τ) (hτν : τ < nuZero c/2)
    (l : ℕ) (hl : 1 ≤ l)
    (S : (k : ℕ) → Finset (Fin (D.graph k).n)) (a lam : ℕ → ℝ)
    (ha : ∀ k, |a k| ≤ corrBound c)
    (hlam : ∀ k, 0 ≤ lam k ∧ lam k ≤ Real.sqrt (5+3*c))
    (hcert : AsymptoticCertificate D t l S a lam) :
  ∃ y : ℕ → ℝ, (∀ k, y k ∈ Set.Icc (-typeBound c) (typeBound c)) ∧
    ∃ Snew : (k : ℕ) → Finset (Fin (D.graph k).n),
      AsymptoticCertificate D t (l+1) Snew
        (fun k => transB (a k) (y k))
        (fun k => nextLambda c (a k) (lam k) (y k) τ) := by
  obtain ⟨y, lo, hi, Sm, hy, -, hc'⟩ :=
    RecGaussColoring.Main.RK.ext_main c hc hcD D t hD τ hτ0 hτν l hl S a lam ha hlam hcert
  exact ⟨y, hy, _, hc'⟩
