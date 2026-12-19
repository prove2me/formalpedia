-- Prove2me | solution 1 for UniformKIV.lemma_G_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:18:38.760425+00:00
-- url     : https://prove2.me/submissions/be2bb885-66da-4d86-b1c0-a8a2419fb46a

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace Matrix
open MeasureTheory UniformKIV ContinuousLinearMap

section Operators

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private lemma ridge_unit {A : E →L[ℝ] E} (ha : A.IsPositive) {r : ℝ} (hr : 0 < r) :
    IsUnit (A + r • 1) := by
  let L := A + r • (1 : E →L[ℝ] E)
  let B : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ).comp L
  have hc : IsCoercive B := by
    refine ⟨r, hr, fun x => ?_⟩
    change r * ‖x‖ * ‖x‖ ≤ ⟪A x + r • x, x⟫_ℝ
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [ha.inner_nonneg_left x]
  have eq : (⇑L) = ⇑hc.continuousLinearEquivOfBilin := by
    funext x
    exact ext_inner_right ℝ fun y => (hc.continuousLinearEquivOfBilin_apply x y).symm
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  change Function.Bijective L
  rw [eq]
  exact hc.continuousLinearEquivOfBilin.bijective

private lemma inverse_apply {A : E →L[ℝ] E} (hu : IsUnit A) (x : E) :
    A (Ring.inverse A x) = x := by
  change (A * Ring.inverse A) x = x
  rw [Ring.mul_inverse_cancel _ hu, ContinuousLinearMap.one_apply]

private lemma ridge_positive {A : E →L[ℝ] E} (ha : A.IsPositive) {r : ℝ} (hr : 0 < r) :
    (Ring.inverse (A + r • 1)).IsPositive := by
  let B := A + r • (1 : E →L[ℝ] E)
  let R := Ring.inverse B
  have hb : B.IsPositive := ha.add (isPositive_one.smul_of_nonneg hr.le)
  have he : ∀ x, B (R x) = x := inverse_apply (ridge_unit ha hr)
  apply (ContinuousLinearMap.isPositive_iff _).mpr
  constructor
  · intro x y
    have e : ⟪B (R x), R y⟫_ℝ = ⟪R x, B (R y)⟫_ℝ := hb.isSymmetric _ _
    rw [he, he] at e
    exact e.symm
  · intro x
    have e := hb.inner_nonneg_right (R x)
    rw [he] at e
    exact e

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

private lemma outer_integrable {f : Ω → E} {g : Ω → F} (hf : StronglyMeasurable f)
    (hg : StronglyMeasurable g) {a b : ℝ} (hfa : ∀ o, ‖f o‖ ≤ a) (hgb : ∀ o, ‖g o‖ ≤ b) :
    Integrable (fun o => outer (g o) (f o)) P := by
  have hc : Continuous (fun p : E × F => outer p.2 p.1) :=
    ((smulRightL ℝ E F).continuous.comp ((innerSL ℝ).continuous.comp continuous_fst)).clm_apply
      continuous_snd
  refine Integrable.of_bound (hc.comp_stronglyMeasurable (hf.prodMk hg)).aestronglyMeasurable
    (a * b) (Filter.Eventually.of_forall fun o => ?_)
  rw [outer, norm_smulRight_apply]
  have hnorm : ‖innerSL ℝ (f o)‖ ≤ a := calc
    _ ≤ ‖innerSL ℝ (E := E)‖ * ‖f o‖ := (innerSL ℝ).le_opNorm _
    _ ≤ 1 * ‖f o‖ := mul_le_mul_of_nonneg_right (norm_innerSL_le ℝ) (norm_nonneg _)
    _ ≤ a := by simpa using hfa o
  exact mul_le_mul hnorm (hgb o) (norm_nonneg _) ((norm_nonneg _).trans (hfa o))

private lemma outer_integral {f : Ω → E} {g : Ω → F}
    (hi : Integrable (fun o => outer (g o) (f o)) P) (x : E) (y : F) :
    ⟪y, (∫ o, outer (g o) (f o) ∂P) x⟫_ℝ = ∫ o, ⟪x, f o⟫_ℝ * ⟪y, g o⟫_ℝ ∂P := by
  rw [ContinuousLinearMap.integral_apply hi, ← integral_inner (hi.apply_continuousLinearMap x)]
  apply integral_congr_ae
  filter_upwards with o
  change ⟪y, ⟪f o, x⟫_ℝ • g o⟫_ℝ = _
  rw [real_inner_smul_right, real_inner_comm (f o)]

private lemma cov_positive {f : Ω → E} (hi : Integrable (fun o => outer (f o) (f o)) P) :
    (∫ o, outer (f o) (f o) ∂P).IsPositive := by
  let L := ∫ o, outer (f o) (f o) ∂P
  apply (ContinuousLinearMap.isPositive_iff _).mpr
  constructor
  · intro x y
    change ⟪L x, y⟫_ℝ = ⟪x, L y⟫_ℝ
    rw [real_inner_comm, outer_integral hi, outer_integral hi]
    simp only [mul_comm]
  · intro x
    rw [real_inner_comm, outer_integral hi]
    exact integral_nonneg fun _ => mul_self_nonneg _

private lemma eig_upper {A : E →L[ℝ] E} (h : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ) {s : ℕ}
    (V : Submodule ℝ E) (hfin : FiniteDimensional ℝ V) (hd : Module.finrank ℝ V + 1 ≤ s)
    {c : ℝ} (hc : 0 ≤ c) (hup : ∀ x : E, x ∈ Vᗮ → ‖x‖ = 1 → ⟪x, A x⟫_ℝ ≤ c) :
    eigenvalue A s ≤ c := by
  apply ciInf_le_of_le _ ⟨V, hfin, hd⟩
  · exact Real.iSup_le (fun x => hup x x.2.1 x.2.2) hc
  · exact ⟨0, by rintro _ ⟨W, rfl⟩; exact Real.iSup_nonneg fun x => h _⟩

private lemma eig_compare {A B : E →L[ℝ] E} (ha : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ)
    (hb : ∀ x, 0 ≤ ⟪x, B x⟫_ℝ) {c : ℝ} (hc : 0 < c)
    (hle : ∀ x, c * ⟪x, B x⟫_ℝ ≤ ⟪x, A x⟫_ℝ) {s : ℕ} (hs : 1 ≤ s) :
    c * eigenvalue B s ≤ eigenvalue A s := by
  letI : Nonempty {V : Submodule ℝ E // FiniteDimensional ℝ V ∧ Module.finrank ℝ V + 1 ≤ s} :=
    ⟨⟨⊥, inferInstance, by simpa using hs⟩⟩
  apply le_ciInf
  intro W
  let f := fun x : {x : E // x ∈ W.1ᗮ ∧ ‖x‖ = 1} => ⟪x.val, A x.val⟫_ℝ
  change c * eigenvalue B s ≤ iSup f
  rw [mul_comm, ← le_div_iff₀ hc]
  apply eig_upper hb W.1 W.2.1 W.2.2 (div_nonneg (Real.iSup_nonneg fun x => ha _) hc.le)
  intro x hx hx'
  rw [le_div_iff₀ hc, mul_comm]
  apply (hle x).trans
  refine le_ciSup (f := f) ?_ ⟨x, hx, hx'⟩
  refine ⟨‖A‖, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact (real_inner_le_norm _ _).trans (by
    rw [y.2.2, one_mul]
    simpa [y.2.2] using A.le_opNorm y.val)

private lemma harmonic_vectors {A : E →L[ℝ] E} (ha : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ)
    {d : ℝ} (hd : 0 < d) (he : ∀ s : ℕ, 1 ≤ s → d / (s : ℝ) ≤ eigenvalue A s) (n : ℕ) :
    ∃ v : Fin n → E, Orthonormal ℝ v ∧
      d / 2 * ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1)) ≤ ∑ i, ⟪v i, A (v i)⟫_ℝ := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, ?_, by simp⟩
    exact orthonormal_iff_ite.mpr (fun i => Fin.elim0 i)
  | succ n ih =>
    obtain ⟨v, hv, hvsum⟩ := ih
    let V := Submodule.span ℝ (Set.range v)
    have hfin : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite _ (Set.finite_range v)
    have hdv : Module.finrank ℝ V = n := by
      rw [show V = _ from rfl, finrank_span_eq_card hv.linearIndependent, Fintype.card_fin]
    obtain ⟨x, hx, hx', hbig⟩ : ∃ x ∈ Vᗮ, ‖x‖ = 1 ∧
        d / 2 * (1 / ((n : ℝ) + 1)) < ⟪x, A x⟫_ℝ := by
      by_contra! hneg
      have e := (he (n + 1) (by omega)).trans
        (eig_upper ha V hfin (by omega) (by positivity) hneg)
      rw [Nat.cast_add_one] at e
      have hp : 0 < (n : ℝ) + 1 := by positivity
      field_simp at e
      linarith
    have ho (i : Fin n) : ⟪v i, x⟫_ℝ = 0 :=
      (V.mem_orthogonal x).mp hx _ (Submodule.subset_span ⟨i, rfl⟩)
    refine ⟨Fin.cons x v, ?_, ?_⟩
    · apply orthonormal_iff_ite.mpr
      intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · simp [real_inner_self_eq_norm_sq, hx']
      · simp [real_inner_comm _ x, ho, Ne.symm (Fin.succ_ne_zero _)]
      · simp [ho]
      · simpa using orthonormal_iff_ite.mp hv _ _
    · rw [Fin.sum_univ_succ, Finset.sum_range_succ, mul_add]
      simp only [Fin.cons_zero, Fin.cons_succ]
      linarith

private lemma strict_decay (hp : IsProbabilityMeasure P) {f : Ω → E}
    (hi : Integrable (fun o => outer (f o) (f o)) P) {k : ℝ} (hk : ∀ o, ‖f o‖ ≤ k)
    {ρ ω l u : ℝ} (hg : PolyDecay (∫ o, outer (f o) (f o) ∂P) ρ ω l u) : ρ < 2 := by
  obtain ⟨_, hr, hw, hl, _, he⟩ := hg
  apply lt_of_le_of_ne hr
  intro h
  subst ρ
  let A := ∫ o, outer (f o) (f o) ∂P
  have hlow (s : ℕ) (hs : 1 ≤ s) : l * ω / (s : ℝ) ≤ eigenvalue A s := by
    have h := (he s hs).1
    rw [show (-1 : ℝ) / (2 - 1) = -1 by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_one, ← div_eq_mul_inv] at h
    exact h
  have hd : 0 < l * ω := mul_pos hl hw
  obtain ⟨n, hn⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (Filter.eventually_gt_atTop (k ^ 2 / (l * ω / 2)))).exists
  obtain ⟨v, hv, hsum⟩ := harmonic_vectors (cov_positive hi).inner_nonneg_right hd hlow n
  have htop : ∑ i, ⟪v i, A (v i)⟫_ℝ ≤ k ^ 2 := by
    have hsq (i : Fin n) : Integrable (fun o => ⟪v i, f o⟫_ℝ * ⟪v i, f o⟫_ℝ) P := by
      refine ((innerSL ℝ (v i)).integrable_comp (hi.apply_continuousLinearMap (v i))).congr ?_
      filter_upwards with o
      change ⟪v i, ⟪f o, v i⟫_ℝ • f o⟫_ℝ = _
      rw [real_inner_smul_right, real_inner_comm (v i) (f o)]
    simp_rw [show ∀ i, ⟪v i, A (v i)⟫_ℝ = _ from fun i => outer_integral hi (v i) (v i)]
    rw [← integral_finsetSum _ (fun i _ => hsq i)]
    calc
      _ ≤ ∫ _ : Ω, k ^ 2 ∂P := by
        apply integral_mono (integrable_finsetSum _ (fun i _ => hsq i)) (integrable_const _)
        intro o
        have hb := hv.sum_inner_products_le (s := Finset.univ) (f o)
        simp only [Real.norm_eq_abs, sq_abs] at hb
        simp only [sq] at hb
        exact hb.trans (mul_self_le_mul_self (norm_nonneg _) (hk o) |>.trans_eq (sq _).symm)
      _ = k ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  exact (not_lt_of_ge (hsum.trans htop)) ((div_lt_iff₀' (by positivity : 0 < l * ω / 2)).mp hn)

private noncomputable def decayConstant (ρ ω u : ℝ) : ℝ :=
  max 1 (max 1 (u * ω) * (1 - 1 / (-1 / (ρ - 1) + 1)))

private lemma sum_powers {p t : ℝ} (hp : p < -1) (ht : 0 < t) :
    Summable (fun n : ℕ => max t ((n + 1 : ℕ) : ℝ) ^ p) ∧
    (∑' n : ℕ, max t ((n + 1 : ℕ) : ℝ) ^ p) ≤ t ^ (p + 1) * (1 - 1 / (p + 1)) := by
  let f := fun x : ℝ => max t x ^ p
  have hs : AntitoneOn f (Set.Ici 0) := by
    intro x _ y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (ht.trans_le (le_max_left _ _))
      (max_le_max_left _ hxy) (by linarith)
  have hb : Set.EqOn f (fun _ => t ^ p) (Set.Ioc 0 t) :=
    fun x hx => by simp [f, max_eq_left hx.2]
  have he : Set.EqOn f (fun x => x ^ p) (Set.Ioi t) :=
    fun x hx => by simp [f, max_eq_right (Set.mem_Ioi.mp hx).le]
  have hi : IntegrableOn f (Set.Ioc 0 t) volume :=
    (integrableOn_const measure_Ioc_lt_top.ne).congr_fun hb.symm measurableSet_Ioc
  have hj : IntegrableOn f (Set.Ioi t) volume :=
    (integrableOn_Ioi_rpow_of_lt hp ht).congr_fun he.symm measurableSet_Ioi
  have h : IntegrableOn f (Set.Ioi 0) volume := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi ht.le]
    exact hi.union hj
  have hn : ∀ x ∈ Set.Ioi 0, 0 ≤ f x := fun x _ =>
    Real.rpow_nonneg (ht.le.trans (le_max_left _ _)) _
  refine ⟨(summable_nat_add_iff 1).mpr (hs.summable_of_integrableOn_Ioi_zero h hn),
    (hs.tsum_add_one_le_integral h hn).trans_eq ?_⟩
  rw [← Set.Ioc_union_Ioi_eq_Ioi ht.le, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi hi hj, setIntegral_congr_fun measurableSet_Ioc hb,
    setIntegral_congr_fun measurableSet_Ioi he, integral_Ioi_rpow_of_lt hp ht,
    setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left ht.le, smul_eq_mul,
    Real.rpow_add ht, Real.rpow_one]
  ring

private lemma trace_bound {A B : E →L[ℝ] E} (ha : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ)
    {ρ ω l u : ℝ} (hg : PolyDecay A ρ ω l u) (hr : ρ < 2) {r : ℝ} (h : 0 < r)
    (hb : ∀ x, 0 ≤ ⟪x, B x⟫_ℝ ∧ r * ⟪x, B x⟫_ℝ ≤ ‖x‖ ^ 2 ∧
      r ^ 2 * ⟪x, B x⟫_ℝ ≤ ⟪x, A x⟫_ℝ) :
    posTrace B ≤ decayConstant ρ ω u * r ^ (-ρ) := by
  let p := -1 / (ρ - 1)
  let t := r ^ (1 - ρ)
  let d := max 1 (u * ω)
  have hg1 := hg.1
  have hp : p < -1 := (div_lt_iff₀ (by linarith : 0 < ρ - 1)).mpr (by linarith)
  have ht : 0 < t := by unfold t; positivity
  have hd : 1 ≤ d := le_max_left _ _
  have hd' : 0 < d := by linarith
  have ht' : t ^ p = r := by
    rw [show t = _ from rfl, ← Real.rpow_mul h.le]
    have he : (1 - ρ) * p = 1 := by
      unfold p
      field_simp [show ρ - 1 ≠ 0 by linarith]
      ring
    rw [he, Real.rpow_one]
  have hn : ∀ x, 0 ≤ ⟪x, B x⟫_ℝ := fun x => (hb x).1
  have hb' (s : ℕ) (hs : 1 ≤ s) :
      eigenvalue B s ≤ d / r ^ 2 * max t (s : ℝ) ^ p := by
    rcases le_total (s : ℝ) t with hs' | hs'
    · rw [max_eq_left hs', ht']
      apply eig_upper hn ⊥ (by infer_instance) (by simpa using hs) (by positivity)
      intro x _ hx
      have hx' := (hb x).2.1
      rw [hx, one_pow] at hx'
      field_simp
      nlinarith
    · rw [max_eq_right hs', div_mul_eq_mul_div, le_div_iff₀' (by positivity : 0 < r ^ 2)]
      have he := eig_compare ha hn (sq_pos_of_pos h) (fun x => (hb x).2.2) hs
      exact he.trans ((hg.2.2.2.2.2 s hs).2.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  have hc : 0 < decayConstant ρ ω u := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  unfold posTrace localWidthSq
  by_cases hsum : Summable (fun s : ℕ => if 0 < s then eigenvalue B s else 0)
  · rw [hsum.tsum_eq_zero_add, if_neg (lt_irrefl 0), zero_add]
    obtain ⟨hs, hi⟩ := sum_powers hp ht
    refine (Summable.tsum_le_tsum (g := fun i : ℕ => d / r ^ 2 * max t ((i + 1 : ℕ) : ℝ) ^ p)
      (fun i => by simp only [if_pos (Nat.succ_pos i)]; exact hb' _ (Nat.succ_pos i))
      ((summable_nat_add_iff 1).mpr hsum) (hs.mul_left _)).trans ?_
    rw [tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ d / r ^ 2)).trans ?_
    have hrpow : t / r = r ^ (-ρ) := by
      unfold t
      rw [sub_eq_add_neg, Real.rpow_add h, Real.rpow_one]
      field_simp
    rw [Real.rpow_add ht, Real.rpow_one, ht']
    calc
      _ = (d * (1 - 1 / (p + 1))) * (t / r) := by field_simp
      _ ≤ _ := by rw [hrpow]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · rw [tsum_eq_zero_of_not_summable hsum]
    positivity

private lemma inverse_form {A : E →L[ℝ] E} (ha : A.IsPositive) {r : ℝ} (hr : 0 < r)
    (x : E) :
    let R := Ring.inverse (A + r • 1)
    ⟪x, R (R (A x))⟫_ℝ = ⟪R x, A (R x)⟫_ℝ ∧
      r * ⟪R x, A (R x)⟫_ℝ ≤ ‖x‖ ^ 2 ∧ r ^ 2 * ⟪R x, A (R x)⟫_ℝ ≤ ⟪x, A x⟫_ℝ := by
  let L := A + r • (1 : E →L[ℝ] E)
  let R := Ring.inverse L
  let y := R x
  have hu : IsUnit L := ridge_unit ha hr
  have he : A y + r • y = x := inverse_apply hu x
  have comm : R (A x) = A y := by
    apply (ContinuousLinearMap.isUnit_iff_bijective.mp hu).1
    rw [show L (R (A x)) = A x from inverse_apply hu _]
    change A x = A (A y) + r • A y
    rw [← map_smul, ← map_add, he]
  have sym : ⟪A y, y⟫_ℝ = ⟪y, A y⟫_ℝ := real_inner_comm _ _
  have sym' : ⟪y, A (A y)⟫_ℝ = ⟪A y, A y⟫_ℝ := (ha.isSymmetric _ _).symm
  refine ⟨?_, ?_, ?_⟩
  · change ⟪x, R (R (A x))⟫_ℝ = ⟪y, A y⟫_ℝ
    rw [comm]
    exact ((ridge_positive ha hr).isSymmetric x (A y)).symm
  · change r * ⟪y, A y⟫_ℝ ≤ ‖x‖ ^ 2
    rw [← real_inner_self_eq_norm_sq, ← he, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      sym, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    linarith [mul_nonneg hr.le (ha.inner_nonneg_right y), sq_nonneg ‖A y‖,
      mul_nonneg (sq_nonneg r) (sq_nonneg ‖y‖)]
  · change r ^ 2 * ⟪y, A y⟫_ℝ ≤ ⟪x, A x⟫_ℝ
    rw [← he, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      sym', real_inner_self_eq_norm_sq]
    linarith [ha.inner_nonneg_right (A y), mul_nonneg hr.le (sq_nonneg ‖A y‖)]

private lemma cross_covariance {f : Ω → E} {g : Ω → F}
    (hf : Integrable (fun o => outer (f o) (f o)) P)
    (hg : Integrable (fun o => outer (g o) (g o)) P)
    (hfg : Integrable (fun o => outer (g o) (f o)) P) (x : E) (z : F) :
    2 * ⟪z, (∫ o, outer (g o) (f o) ∂P) x⟫_ℝ ≤
      ⟪x, (∫ o, outer (f o) (f o) ∂P) x⟫_ℝ + ⟪z, (∫ o, outer (g o) (g o) ∂P) z⟫_ℝ := by
  have iX : Integrable (fun o => ⟪x, f o⟫_ℝ * ⟪x, f o⟫_ℝ) P := by
    refine ((innerSL ℝ x).integrable_comp (hf.apply_continuousLinearMap x)).congr ?_
    filter_upwards with o
    change ⟪x, ⟪f o, x⟫_ℝ • f o⟫_ℝ = _
    rw [real_inner_smul_right, real_inner_comm x (f o)]
  have iZ : Integrable (fun o => ⟪z, g o⟫_ℝ * ⟪z, g o⟫_ℝ) P := by
    refine ((innerSL ℝ z).integrable_comp (hg.apply_continuousLinearMap z)).congr ?_
    filter_upwards with o
    change ⟪z, ⟪g o, z⟫_ℝ • g o⟫_ℝ = _
    rw [real_inner_smul_right, real_inner_comm z (g o)]
  have iXZ : Integrable (fun o => ⟪x, f o⟫_ℝ * ⟪z, g o⟫_ℝ) P := by
    refine ((innerSL ℝ z).integrable_comp (hfg.apply_continuousLinearMap x)).congr ?_
    filter_upwards with o
    change ⟪z, ⟪f o, x⟫_ℝ • g o⟫_ℝ = _
    rw [real_inner_smul_right, real_inner_comm x (f o)]
  rw [outer_integral hfg, outer_integral hf, outer_integral hg, ← integral_const_mul,
    ← integral_add iX iZ]
  apply integral_mono (iXZ.const_mul _) (iX.add iZ)
  intro o
  dsimp
  linarith [sq_nonneg (⟪x, f o⟫_ℝ - ⟪z, g o⟫_ℝ)]

end Operators

universe u₁ u₂ u₃ u₄

theorem solution :
    ∀ (ρx ρz ωx ωz clx cux clz cuz : ℝ), ∃ Cx > (0 : ℝ), ∃ Cz > (0 : ℝ),
    ∀ {𝒵 : Type u₁} {𝒳 : Type u₂} {Hx : Type u₃} {Hz : Type u₄}
      [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
      [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
      [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
      [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
      [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
      (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar : ℝ), Standing M κx κz σbar →
      PolyDecay (Sx M) ρx ωx clx cux → PolyDecay (Sz M) ρz ωz clz cuz →
      ∀ (lam μ : ℝ), 0 < lam → 0 < μ →
        nz M μ ≤ Cz * μ ^ (-ρz) ∧ mEff M μ lam ≤ Cx * lam ^ (-ρx) ∧
          mtilde M μ lam ≤ Cx * lam ^ (-ρx) := by
  intro ρx ρz ωx ωz clx cux clz cuz
  refine ⟨decayConstant ρx ωx cux, zero_lt_one.trans_le (le_max_left _ _),
    decayConstant ρz ωz cuz, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro 𝒵 𝒳 Hx Hz _ _ _ _ _ _ _ _ _ _ _ _ _ _ M κx κz σbar hm gx gz lam μ hl hμ
  obtain ⟨hp, hx, hz, _, _, _, bx, bz, _⟩ := hm
  let X := fun o : 𝒵 × 𝒳 × ℝ => M.ψ o.2.1
  let Z := fun o : 𝒵 × 𝒳 × ℝ => M.ϕ o.1
  have mx : StronglyMeasurable X := (hx.comp measurable_snd.fst).stronglyMeasurable
  have mz : StronglyMeasurable Z := (hz.comp measurable_fst).stronglyMeasurable
  have bX : ∀ o, ‖X o‖ ≤ κx := fun o => bx o.2.1
  have bZ : ∀ o, ‖Z o‖ ≤ κz := fun o => bz o.1
  have hiX := outer_integrable (P := M.P) mx mx bX bX
  have hiZ := outer_integrable (P := M.P) mz mz bZ bZ
  have hiS := outer_integrable (P := M.P) mx mz bX bZ
  have hxpos : (Sx M).IsPositive := cov_positive hiX
  have hzpos : (Sz M).IsPositive := cov_positive hiZ
  have hxlt := strict_decay hp hiX bX gx
  have hzlt := strict_decay hp hiZ bZ gz
  have hr : (Rz M μ).IsPositive := ridge_positive hzpos hμ
  have ht : (Tmu M μ).IsPositive := hr.adjoint_conj (S M)
  have he (x : Hx) : ⟪x, Tmu M μ x⟫_ℝ = ⟪Rz M μ (S M x), S M x⟫_ℝ := by
    change ⟪x, adjoint (S M) (Rz M μ (S M x))⟫_ℝ = _
    rw [adjoint_inner_right, real_inner_comm]
  have hsmall (x : Hx) :
      ⟪Rz M μ (S M x), Sz M (Rz M μ (S M x))⟫_ℝ ≤ ⟪x, Tmu M μ x⟫_ℝ := by
    let z := Rz M μ (S M x)
    have eq : Sz M z + μ • z = S M x := inverse_apply (ridge_unit hzpos hμ) _
    have hz' := congrArg (fun w => ⟪z, w⟫_ℝ) eq
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hz'
    rw [he]
    change ⟪z, Sz M z⟫_ℝ ≤ ⟪z, S M x⟫_ℝ
    linarith [mul_nonneg hμ.le (sq_nonneg ‖z‖)]
  have hbig (x : Hx) : ⟪x, Tmu M μ x⟫_ℝ ≤ ⟪x, Sx M x⟫_ℝ := by
    have eq := cross_covariance hiX hiZ hiS x (Rz M μ (S M x))
    change 2 * ⟪Rz M μ (S M x), S M x⟫_ℝ ≤ ⟪x, Sx M x⟫_ℝ +
      ⟪Rz M μ (S M x), Sz M (Rz M μ (S M x))⟫_ℝ at eq
    linarith [he x, hsmall x]
  refine ⟨?_, ?_, ?_⟩
  · unfold nz
    apply trace_bound hzpos.inner_nonneg_right gz hzlt hμ
    intro x
    obtain ⟨e, b, c⟩ := inverse_form hzpos hμ x
    simp only [ContinuousLinearMap.comp_apply, Rz, e]
    exact ⟨hzpos.inner_nonneg_right _, b, c⟩
  · unfold mEff
    apply trace_bound hxpos.inner_nonneg_right gx hxlt hl
    intro x
    obtain ⟨e, b, c⟩ := inverse_form ht hl x
    simp only [ContinuousLinearMap.comp_apply, TmlInv, Tml, e]
    exact ⟨ht.inner_nonneg_right _, b, c.trans (hbig x)⟩
  · unfold mtilde
    apply trace_bound hxpos.inner_nonneg_right gx hxlt hl
    intro x
    let y := TmlInv M μ lam x
    let z := Rz M μ (S M y)
    have hm : (TmlInv M μ lam).IsPositive := ridge_positive ht hl
    have e : ⟪x, TmlInv M μ lam (Sstar M (Rz M μ (Sz M z)))⟫_ℝ = ⟪z, Sz M z⟫_ℝ := by
      refine Eq.trans (hm.isSymmetric _ _).symm ?_
      change ⟪y, adjoint (S M) (Rz M μ (Sz M z))⟫_ℝ = _
      rw [adjoint_inner_right]
      exact (hr.isSymmetric _ _).symm
    obtain ⟨_, b, c⟩ := inverse_form ht hl x
    simp only [ContinuousLinearMap.comp_apply]
    rw [e]
    exact ⟨hzpos.inner_nonneg_right z,
      (mul_le_mul_of_nonneg_left (hsmall y) hl.le).trans b,
      (mul_le_mul_of_nonneg_left (hsmall y) (sq_nonneg lam)).trans (c.trans (hbig x))⟩
