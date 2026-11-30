-- Prove2me | solution 1 for FoundationsML.MultiClass.schatten_norm_mcsvm_gaussian_data_dependent_bound_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:31:38.549752+00:00
-- url     : https://prove2.me/submissions/add89ec4-e07e-4103-b4b0-840e31f33548

import Mathlib
import Theorems.hex_1f.hex_da.Thm_FoundationsML_MultiClass_gaussian_complexity_data_dependent_bound_measurable

open MeasureTheory ProbabilityTheory Real Finset Matrix

namespace C4Aux

lemma second_moment : ∫ x, x * x ∂(gaussianReal 0 1) = 1 := by
  have hv := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at hv
  have h0 : ∫ x, id x ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal
  rw [h0] at hv
  simpa [sq] using hv

lemma cov {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) :
    ∫ v : ι → ℝ, v i * v j ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      if i = j then 1 else 0 := by
  classical
  have e : (fun v : ι → ℝ => v i * v j) = fun v => ∏ k, (fun k (x : ℝ) =>
      (if k = i then x else 1) * (if k = j then x else 1)) k (v k) := by
    funext v
    simp only
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i, Finset.prod_ite_eq' Finset.univ j]
    simp
  have hp := integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (fun k (x : ℝ) => (if k = i then x else 1) * (if k = j then x else 1))
    (μ := fun _ : ι => gaussianReal 0 1)
  rw [e, hp]
  split_ifs with hij
  · subst hij
    apply Finset.prod_eq_one
    intro k _
    by_cases hk : k = i
    · subst hk; simp only [if_true]; exact second_moment
    · simp [hk]
  · apply Finset.prod_eq_zero (Finset.mem_univ i)
    have hji : ¬ i = j := hij
    simp only [if_true, hji, if_false, mul_one]
    exact integral_id_gaussianReal

lemma isometry {ι : Type} [Fintype ι] (a : ι → ℝ) :
    ∫ v : ι → ℝ, (∑ i, a i * v i) ^ 2 ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      ∑ i, a i ^ 2 := by
  classical
  have hint : ∀ i j : ι, Integrable (fun v : ι → ℝ => a i * a j * (v i * v j))
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
    intro i j
    apply Integrable.const_mul
    have h2 : MemLp (fun v : ι → ℝ => v i) 2 (Measure.pi fun _ : ι => gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ i)
    have h2' : MemLp (fun v : ι → ℝ => v j) 2 (Measure.pi fun _ : ι => gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ j)
    exact h2.integrable_mul h2'
  have e : (fun v : ι → ℝ => (∑ i, a i * v i) ^ 2) =
      fun v => ∑ i, ∑ j, a i * a j * (v i * v j) := by
    funext v; rw [sq, Finset.sum_mul_sum]; congr 1; funext i; congr 1; funext j; ring
  rw [e, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hint i j)]
  simp_rw [integral_const_mul, cov]
  simp [sq]

noncomputable abbrev γn (ι : Type) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1

lemma coord_integrable (ι : Type) [Fintype ι] (i : ι) : Integrable (fun g : ι → ℝ => g i) (γn ι) :=
  ((memLp_id_gaussianReal 1).comp_measurePreserving (measurePreserving_eval _ i)).integrable le_rfl

lemma coord_mean (ι : Type) [Fintype ι] (i : ι) : ∫ g : ι → ℝ, g i ∂(γn ι) = 0 := by
  have hmp := measurePreserving_eval (μ := fun _ : ι => gaussianReal 0 1) i
  have h0 : ∫ x, id x ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal
  rw [← h0]
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable measurable_id.aestronglyMeasurable]
  rfl

lemma lin_integrable (ι : Type) [Fintype ι] (a : ι → ℝ) :
    Integrable (fun g : ι → ℝ => ∑ i, a i * g i) (γn ι) :=
  integrable_finsetSum _ fun i _ => (coord_integrable ι i).const_mul _

lemma lin_mean (ι : Type) [Fintype ι] (a : ι → ℝ) : ∫ g : ι → ℝ, ∑ i, a i * g i ∂(γn ι) = 0 := by
  rw [integral_finsetSum _ fun i _ => (coord_integrable ι i).const_mul _]
  simp [integral_const_mul, coord_mean]

lemma lin_continuous (ι : Type) [Fintype ι] (a : ι → ℝ) : Continuous (fun g : ι → ℝ => ∑ i, a i * g i) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

lemma sup_integrable {ι : Type} [Fintype ι] {T : Type} [Fintype T] [Nonempty T] (h : T → (ι → ℝ) → ℝ)
    (hc : ∀ t, Continuous (h t)) (hi : ∀ t, Integrable (h t) (γn ι)) :
    Integrable (fun g => Finset.univ.sup' Finset.univ_nonempty (fun t => h t g)) (γn ι) := by
  refine Integrable.mono' (integrable_finsetSum Finset.univ fun t _ => (hi t).abs) ?_ ?_
  · exact (Continuous.finset_sup'_apply Finset.univ_nonempty fun t _ => hc t).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun g => ?_
    rw [Real.norm_eq_abs, abs_le]
    obtain ⟨t0⟩ := (inferInstance : Nonempty T)
    constructor
    · have h1 : h t0 g ≤ Finset.univ.sup' Finset.univ_nonempty (fun t => h t g) :=
        Finset.le_sup' (fun t => h t g) (Finset.mem_univ t0)
      have h2 : |h t0 g| ≤ ∑ t, |h t g| :=
        Finset.single_le_sum (f := fun t => |h t g|) (fun t _ => abs_nonneg _) (Finset.mem_univ t0)
      have := neg_abs_le (h t0 g)
      linarith
    · apply Finset.sup'_le
      intro t _
      exact (le_abs_self _).trans
        (Finset.single_le_sum (f := fun t => |h t g|) (fun t _ => abs_nonneg _) (Finset.mem_univ t))

lemma lin_memLp {ι : Type} [Fintype ι] (a : ι → ℝ) :
    MemLp (fun v : ι → ℝ => ∑ i, a i * v i) 2 (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have e : (fun v : ι → ℝ => ∑ i, a i * v i) = ∑ i, fun v : ι → ℝ => a i * v i := by
    funext v; simp
  rw [e]
  exact memLp_finsetSum' _ fun i _ =>
    ((memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ i)).const_mul (a i)

lemma sqrt_le_amgm (Y s : ℝ) (hY : 0 ≤ Y) (hs : 0 < s) : Real.sqrt Y ≤ (Y / s + s) / 2 := by
  have h1 := Real.sq_sqrt hY
  have h2 : 0 ≤ (Real.sqrt Y - s) ^ 2 := sq_nonneg _
  rw [div_add' _ _ _ hs.ne', div_div, le_div_iff₀ (by positivity)]
  nlinarith

lemma power_mean (c : ℕ) (a : Fin c → ℝ) (ha : ∀ j, 0 ≤ a j) (q : ℝ) (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    (∑ j, a j ^ q) ^ (1 / q) ≤ (c : ℝ) ^ (1 / q - 1 / 2) * Real.sqrt (∑ j, a j ^ 2) := by
  have hq0 : 0 < q := by linarith
  have hr : 1 ≤ 2 / q := by rw [le_div_iff₀ hq0]; linarith
  have key := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := univ) (f := fun j => a j ^ q) hr
    (fun j _ => Real.rpow_nonneg (ha j) _)
  simp only [card_univ, Fintype.card_fin] at key
  have e2 : ∀ j, (a j ^ q) ^ (2 / q) = a j ^ 2 := by
    intro j
    rw [← Real.rpow_mul (ha j), mul_div_cancel₀ _ hq0.ne', Real.rpow_two]
  simp_rw [e2] at key
  have hS : 0 ≤ ∑ j, a j ^ q := sum_nonneg fun j _ => Real.rpow_nonneg (ha j) _
  have hS2 : 0 ≤ ∑ j, a j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have := Real.rpow_le_rpow (Real.rpow_nonneg hS _) key (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_mul hS, Real.mul_rpow (Real.rpow_nonneg hc0 _) hS2, ← Real.rpow_mul hc0,
    ← Real.sqrt_eq_rpow] at this
  convert this using 2 <;> ring


lemma gen_bound {ι T : Type} [Fintype ι] [Fintype T] [Nonempty T] {c d : ℕ}
    (z : ι → Fin c → EuclideanSpace ℝ (Fin d)) (W : T → Fin c → EuclideanSpace ℝ (Fin d))
    (K : ℝ) (hK : 0 ≤ K)
    (hW : ∀ t (u : Fin c → EuclideanSpace ℝ (Fin d)),
      ∑ j, inner ℝ (W t j) (u j) ≤ K * Real.sqrt (∑ j, ‖u j‖ ^ 2)) :
    ∫ ω, univ.sup' univ_nonempty (fun t => ∑ j, inner ℝ (W t j) (∑ a, ω a • z a j)) ∂(γn ι) ≤
      K * Real.sqrt (∑ a, ∑ j, ‖z a j‖ ^ 2) := by
  let v : (ι → ℝ) → Fin c → EuclideanSpace ℝ (Fin d) := fun ω j => ∑ a, ω a • z a j
  let Y : (ι → ℝ) → ℝ := fun ω => ∑ j, ‖v ω j‖ ^ 2
  have hbound : ∀ ω t, ∑ j, inner ℝ (W t j) (v ω j) ≤ K * Real.sqrt (Y ω) := fun ω t => hW t (v ω)
  -- the processes are linear
  have hlin : ∀ t, (fun ω : ι → ℝ => ∑ j, inner ℝ (W t j) (v ω j)) =
      fun ω => ∑ a, (∑ j, inner ℝ (W t j) (z a j)) * ω a := by
    intro t; funext ω
    simp only [v, inner_sum, inner_smul_right]
    rw [sum_comm]; simp only [sum_mul]
    exact sum_congr rfl fun a _ => sum_congr rfl fun j _ => by ring
  have hsupint : Integrable (fun ω => univ.sup' univ_nonempty
      (fun t => ∑ j, inner ℝ (W t j) (v ω j))) (γn ι) := by
    refine sup_integrable (fun t ω => ∑ j, inner ℝ (W t j) (v ω j)) (fun t => ?_) (fun t => ?_)
    · rw [hlin t]; exact continuous_finsetSum _ fun a _ => continuous_const.mul (continuous_apply a)
    · rw [hlin t]; exact integrable_finsetSum _ fun a _ => (coord_integrable ι a).const_mul _
  have hcoord : ∀ ω j (k : Fin d), (v ω j) k = ∑ a, (z a j k) * ω a := by
    intro ω j k
    simp only [v, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun a _ => mul_comm _ _
  have hYeq : ∀ ω, Y ω = ∑ j, ∑ k : Fin d, (∑ a, (z a j k) * ω a) ^ 2 := by
    intro ω
    refine sum_congr rfl fun j _ => ?_
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun k _ => sq_nonneg _)]
    refine sum_congr rfl fun k _ => ?_
    rw [Real.norm_eq_abs, sq_abs, hcoord]
  have hYint : Integrable Y (γn ι) := by
    have : Y = fun ω => ∑ j, ∑ k : Fin d, (∑ a, (z a j k) * ω a) ^ 2 := funext hYeq
    rw [this]
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      (lin_memLp _).integrable_sq
  set S := ∑ a, ∑ j, ‖z a j‖ ^ 2 with hSdef
  have hYmean : ∫ ω, Y ω ∂(γn ι) = S := by
    simp_rw [hYeq]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => (lin_memLp _).integrable_sq]
    simp_rw [integral_finsetSum _ fun k _ => (lin_memLp _).integrable_sq]
    simp only [isometry]
    have hn2 : ∀ a j, ‖z a j‖ ^ 2 = ∑ k : Fin d, (z a j k) ^ 2 := by
      intro a j
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun k _ => sq_nonneg _)]
      simp [Real.norm_eq_abs, sq_abs]
    calc ∑ j, ∑ k : Fin d, ∑ a, (z a j k) ^ 2 = ∑ j, ∑ a, ∑ k : Fin d, (z a j k) ^ 2 :=
          sum_congr rfl fun j _ => sum_comm
      _ = ∑ a, ∑ j, ∑ k : Fin d, (z a j k) ^ 2 := sum_comm
      _ = S := by
          rw [hSdef]; exact sum_congr rfl fun a _ => sum_congr rfl fun j _ => (hn2 a j).symm
  have hYnn : ∀ ω, 0 ≤ Y ω := fun ω => sum_nonneg fun j _ => sq_nonneg _
  have hRcont : Continuous fun ω => Real.sqrt (Y ω) := by
    simp only [Y, v]; fun_prop
  have hRint : Integrable (fun ω => Real.sqrt (Y ω)) (γn ι) := by
    refine Integrable.mono' ((hYint.add (integrable_const 1)).div_const 2)
      hRcont.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have := sqrt_le_amgm (Y ω) 1 (hYnn ω) one_pos
    simpa using this
  have hRmean : ∀ s : ℝ, 0 < s → ∫ ω, Real.sqrt (Y ω) ∂(γn ι) ≤ S / s / 2 + s / 2 := by
    intro s hs
    have h : ∫ ω, Real.sqrt (Y ω) ∂(γn ι) ≤ ∫ ω, (Y ω / s + s) / 2 ∂(γn ι) :=
      integral_mono hRint ((hYint.div_const s |>.add (integrable_const s)).div_const 2)
        (fun ω => sqrt_le_amgm (Y ω) s (hYnn ω) hs)
    rw [integral_div, integral_add (hYint.div_const s) (integrable_const s), integral_div, hYmean,
      integral_const] at h
    have hμ1 : (γn ι).real Set.univ = 1 := by simp [γn]
    rw [hμ1, one_smul] at h
    linarith
  have hS0 : 0 ≤ S := sum_nonneg fun a _ => sum_nonneg fun j _ => sq_nonneg _
  have hRle : ∫ ω, Real.sqrt (Y ω) ∂(γn ι) ≤ Real.sqrt S := by
    rcases hS0.lt_or_eq with hpos | hzero
    · have hs : 0 < Real.sqrt S := Real.sqrt_pos.2 hpos
      have := hRmean _ hs
      have e : S / Real.sqrt S = Real.sqrt S := by
        rw [div_eq_iff hs.ne', Real.mul_self_sqrt hpos.le]
      linarith
    · rw [← hzero, Real.sqrt_zero]
      by_contra hcon
      push Not at hcon
      have := hRmean _ hcon
      rw [← hzero, zero_div, zero_div, zero_add] at this
      linarith
  calc ∫ ω, univ.sup' univ_nonempty (fun t => ∑ j, inner ℝ (W t j) (∑ a, ω a • z a j)) ∂(γn ι)
      ≤ ∫ ω, K * Real.sqrt (Y ω) ∂(γn ι) :=
        integral_mono hsupint (hRint.const_mul K) fun ω => sup'_le _ _ fun t _ => hbound ω t
    _ = K * ∫ ω, Real.sqrt (Y ω) ∂(γn ι) := integral_const_mul _ _
    _ ≤ K * Real.sqrt S := mul_le_mul_of_nonneg_left hRle hK


lemma sch_zero {d c : ℕ} (p : ℝ) (hp : 1 ≤ p) :
    (∑ k, ((isHermitian_conjTranspose_mul_self (0 : Matrix (Fin d) (Fin c) ℝ)).eigenvalues k) ^ (p / 2))
      ^ (1 / p) = 0 := by
  set A := isHermitian_conjTranspose_mul_self (0 : Matrix (Fin d) (Fin c) ℝ)
  have hnn : ∀ k, 0 ≤ A.eigenvalues k :=
    (posSemidef_conjTranspose_mul_self (0 : Matrix (Fin d) (Fin c) ℝ)).eigenvalues_nonneg
  have hsum : ∑ k, A.eigenvalues k = 0 := by
    have h := A.trace_eq_sum_eigenvalues
    have h' : ∑ k, A.eigenvalues k =
        ((0 : Matrix (Fin d) (Fin c) ℝ)ᴴ * (0 : Matrix (Fin d) (Fin c) ℝ)).trace := by
      rw [h]; simp
    rw [h']; simp
  have h0 : ∀ k, A.eigenvalues k = 0 := fun k =>
    (sum_eq_zero_iff_of_nonneg fun k _ => hnn k).1 hsum k (mem_univ k)
  simp only [h0]
  rw [Real.zero_rpow (by linarith), sum_const_zero, Real.zero_rpow (by positivity)]

end C4Aux

namespace C4P8
open Matrix


def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

lemma rad_cov {I : Type} [Fintype I] [DecidableEq I] (a b : I) :
    ∑ ε : I → Bool, sgn (ε a) * sgn (ε b) = if a = b then (2 : ℝ) ^ Fintype.card I else 0 := by
  split_ifs with hab
  · subst hab
    simp [sgn_sq, Fintype.card_fun, Fintype.card_bool]
  · let fl : (I → Bool) ≃ (I → Bool) :=
      { toFun := fun ε => Function.update ε a (!(ε a))
        invFun := fun ε => Function.update ε a (!(ε a))
        left_inv := fun ε => by funext k; by_cases hk : k = a <;> simp [Function.update, hk]
        right_inv := fun ε => by funext k; by_cases hk : k = a <;> simp [Function.update, hk] }
    have h := fl.sum_comp (fun ε => sgn (ε a) * sgn (ε b))
    have hneg : ∀ ε : I → Bool, sgn ((fl ε) a) * sgn ((fl ε) b) = -(sgn (ε a) * sgn (ε b)) := by
      intro ε
      have hb : (fl ε) b = ε b := by simp [fl, Function.update, Ne.symm hab]
      have ha : (fl ε) a = !(ε a) := by simp [fl]
      rw [ha, hb]; cases ε a <;> cases ε b <;> simp [sgn]
    simp only [hneg, sum_neg_distrib] at h
    linarith

lemma sum_sqrt_le {α : Type} (s : Finset α) (Y : α → ℝ) (hY : ∀ a, 0 ≤ Y a) :
    ∑ a ∈ s, Real.sqrt (Y a) ≤ Real.sqrt (s.card * ∑ a ∈ s, Y a) := by
  apply Real.le_sqrt_of_sq_le
  have := sq_sum_le_card_mul_sum_sq (s := s) (f := fun a => Real.sqrt (Y a))
  simpa [Real.sq_sqrt (hY _)] using this
lemma sum_rpow_le {α : Type} (s : Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (r : ℝ) (hr0 : 0 < r)
    (hr1 : r ≤ 1) : (∑ a ∈ s, f a) ^ r ≤ ∑ a ∈ s, f a ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hr0.ne']
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (Real.rpow_add_le_add_rpow (hf a) (sum_nonneg fun b _ => hf b) hr0.le hr1).trans
      (by linarith)

lemma l2_le_lp {c : ℕ} (a : Fin c → ℝ) (ha : ∀ j, 0 ≤ a j) (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    Real.sqrt (∑ j, a j ^ 2) ≤ (∑ j, a j ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have h := sum_rpow_le univ (fun j => a j ^ 2) (fun j => sq_nonneg _) (p / 2) (by positivity)
    (by linarith)
  have e : ∀ j, (a j ^ 2) ^ (p / 2) = a j ^ p := by
    intro j
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ha j)]; norm_num; ring_nf
  simp only [e] at h
  have hS : 0 ≤ ∑ j, a j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  have := Real.rpow_le_rpow (Real.rpow_nonneg hS _) h (by positivity : (0 : ℝ) ≤ 1 / p)
  rw [← Real.rpow_mul hS, show p / 2 * (1 / p) = 1 / 2 by field_simp, ← Real.sqrt_eq_rpow] at this
  exact this

lemma transport1 (n c : ℕ) :
    ∑ ε : Fin n × Fin c → Bool, |∑ a, sgn (ε a)| = ∑ ε : Fin (n * c) → Bool, |∑ k, sgn (ε k)| := by
  let e := (finProdFinEquiv : Fin n × Fin c ≃ Fin (n * c))
  rw [← (e.arrowCongr (Equiv.refl Bool)).sum_comp]
  refine sum_congr rfl fun ε _ => ?_
  congr 1
  rw [← e.sum_comp]
  simp [Equiv.arrowCongr_apply]

lemma rad_sq {I : Type} [Fintype I] [DecidableEq I] (y : I → ℝ) :
    ∑ ε : I → Bool, (∑ a, sgn (ε a) * y a) ^ 2 = (2 : ℝ) ^ Fintype.card I * ∑ a, y a ^ 2 := by
  have e : ∀ ε : I → Bool, (∑ a, sgn (ε a) * y a) ^ 2 =
      ∑ a, ∑ b, (sgn (ε a) * sgn (ε b)) * (y a * y b) := by
    intro ε; rw [sq, sum_mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  simp_rw [e]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (I → Bool))) (t := (univ : Finset I))]
  simp_rw [← sum_mul, rad_cov, ite_mul, zero_mul]
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_ite_eq univ a, if_pos (mem_univ _)]; ring

lemma eig_nonneg {d c : ℕ} (W : Matrix (Fin d) (Fin c) ℝ) (k : Fin c) :
    0 ≤ (isHermitian_conjTranspose_mul_self W).eigenvalues k :=
  (posSemidef_conjTranspose_mul_self W).eigenvalues_nonneg k

lemma eig_sum {d c : ℕ} (W : Matrix (Fin d) (Fin c) ℝ) :
    ∑ k, (isHermitian_conjTranspose_mul_self W).eigenvalues k = ∑ r, ∑ j, W r j ^ 2 := by
  have h := (isHermitian_conjTranspose_mul_self W).trace_eq_sum_eigenvalues
  have h' : ∑ k, (isHermitian_conjTranspose_mul_self W).eigenvalues k = (Wᴴ * W).trace := by
    rw [h]; simp
  rw [h', trace]
  simp only [Matrix.diag, mul_apply, conjTranspose_apply, star_trivial]
  rw [sum_comm]; simp [sq]

lemma eig_dichotomy {c : ℕ} (A : Matrix (Fin c) (Fin c) ℝ) (hA : A.IsHermitian) (t : ℝ)
    (h : A * A = t • A) (k : Fin c) : hA.eigenvalues k = 0 ∨ hA.eigenvalues k = t := by
  have hv := hA.mulVec_eigenvectorBasis k
  have hv0 : (⇑(hA.eigenvectorBasis k) : Fin c → ℝ) ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 <| hA.eigenvectorBasis.orthonormal.ne_zero k
  set v : Fin c → ℝ := ⇑(hA.eigenvectorBasis k)
  set l := hA.eigenvalues k
  have h2 : (A * A) *ᵥ v = (l * l) • v := by
    rw [← mulVec_mulVec, hv, mulVec_smul, hv, smul_smul]
  rw [h, smul_mulVec, hv, smul_smul] at h2
  have h3 : (t * l - l * l) • v = 0 := by rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.1 h3 with h4 | h4
  · have : l * (t - l) = 0 := by linarith
    rcases mul_eq_zero.1 this with h5 | h5
    · exact Or.inl h5
    · exact Or.inr (by linarith)
  · exact absurd h4 hv0

lemma sch_of_sq {d c : ℕ} (W : Matrix (Fin d) (Fin c) ℝ) (t : ℝ) (ht : 0 ≤ t) (q : ℝ) (hq : 0 < q)
    (h : (Wᴴ * W) * (Wᴴ * W) = t • (Wᴴ * W)) :
    ∑ k, ((isHermitian_conjTranspose_mul_self W).eigenvalues k) ^ q =
      t ^ (q - 1) * ∑ r, ∑ j, W r j ^ 2 := by
  rw [← eig_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rcases eig_dichotomy _ _ t h k with h0 | ht'
  · rw [h0, Real.zero_rpow hq.ne', mul_zero]
  · rw [ht']
    rcases ht.eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow hq.ne', mul_zero]
    · rw [Real.rpow_sub_one hpos.ne']; field_simp

lemma frob_le {d c : ℕ} (W : Matrix (Fin d) (Fin c) ℝ) (p : ℝ) (hp : 1 ≤ p) :
    Real.sqrt (∑ r, ∑ j, W r j ^ 2) ≤ (if p ≤ 2 then 1 else (min c d : ℝ) ^ (1 / 2 - 1 / p)) *
      (∑ k, ((isHermitian_conjTranspose_mul_self W).eigenvalues k) ^ (p / 2)) ^ (1 / p) := by
  set l := (isHermitian_conjTranspose_mul_self W).eigenvalues with hl
  have hl0 : ∀ k, 0 ≤ l k := eig_nonneg W
  have hp0 : 0 < p := by linarith
  rw [← eig_sum]
  split_ifs with hp2
  · rw [one_mul]
    have h := l2_le_lp (fun k => Real.sqrt (l k)) (fun k => Real.sqrt_nonneg _) p hp hp2
    have e1 : ∀ k, Real.sqrt (l k) ^ 2 = l k := fun k => Real.sq_sqrt (hl0 k)
    have e2 : ∀ k, Real.sqrt (l k) ^ p = l k ^ (p / 2) := fun k => by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hl0 k)]; congr 1; ring
    simp only [e1, e2] at h
    exact h
  · push Not at hp2
    set S := univ.filter (fun k => l k ≠ 0) with hS
    have hsum1 : ∑ k, l k = ∑ k ∈ S, l k := (sum_filter_ne_zero _).symm
    have hsum2 : ∑ k, l k ^ (p / 2) = ∑ k ∈ S, l k ^ (p / 2) := by
      rw [hS, sum_filter]
      refine sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · rfl
      · push Not at hk; rw [hk, Real.zero_rpow (by positivity)]
    have hcard : (S.card : ℝ) ≤ (min c d : ℕ) := by
      have h1 := (isHermitian_conjTranspose_mul_self W).rank_eq_card_non_zero_eigs
      rw [rank_conjTranspose_mul_self] at h1
      have h2 : S.card = W.rank := by rw [h1, Fintype.card_subtype]
      have h3 : W.rank ≤ min c d := le_min (by simpa using W.rank_le_card_width)
        (by simpa using W.rank_le_card_height)
      exact_mod_cast h2 ▸ h3
    have hq : 1 ≤ p / 2 := by linarith
    have hpm := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := S) (f := l) hq
      (fun k _ => hl0 k)
    rw [hsum1, hsum2]
    have hA0 : 0 ≤ ∑ k ∈ S, l k := sum_nonneg fun k _ => hl0 k
    have hB0 : 0 ≤ ∑ k ∈ S, l k ^ (p / 2) := sum_nonneg fun k _ => Real.rpow_nonneg (hl0 k) _
    rw [Real.sqrt_eq_rpow]
    calc (∑ k ∈ S, l k) ^ (1 / 2 : ℝ) = ((∑ k ∈ S, l k) ^ (p / 2)) ^ (1 / p) := by
          rw [← Real.rpow_mul hA0]; congr 1; field_simp
      _ ≤ ((S.card : ℝ) ^ (p / 2 - 1) * ∑ k ∈ S, l k ^ (p / 2)) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hA0 _) hpm (by positivity)
      _ = (S.card : ℝ) ^ (1 / 2 - 1 / p) * (∑ k ∈ S, l k ^ (p / 2)) ^ (1 / p) := by
          rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hB0, ← Real.rpow_mul (Nat.cast_nonneg _)]
          congr 2; field_simp
      _ ≤ ((min c d : ℕ) : ℝ) ^ (1 / 2 - 1 / p) * (∑ k ∈ S, l k ^ (p / 2)) ^ (1 / p) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hB0 _)
          apply Real.rpow_le_rpow (Nat.cast_nonneg _) hcard
          rw [sub_nonneg]; exact one_div_le_one_div_of_le (by norm_num) hp2.le
      _ = _ := by push_cast; rfl

end C4P8

open C4Aux C4P8

theorem solution {n c d : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c)
    (D : Measure (EuclideanSpace ℝ (Fin d) × Fin c)) [IsProbabilityMeasure D]
    (p Λ : ℝ) (hp : 1 ≤ p) (hΛ : 0 ≤ Λ)
    (Ψ : Fin c → (Fin c → ℝ) → ℝ) (L1 L2 : ℝ) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2)
    (hΨ : ∀ y u v, |Ψ y u - Ψ y v| ≤ L1 * Real.sqrt (∑ j, (u j - v j) ^ 2) + L2 * |u y - v y|)
    (BΨ : ℝ) (hBΨ : 0 < BΨ) :
    let mat : (Fin c → EuclideanSpace ℝ (Fin d)) → Matrix (Fin d) (Fin c) ℝ := fun w r j => w j r
    let sch : Matrix (Fin d) (Fin c) ℝ → ℝ := fun W =>
      (∑ k, ((isHermitian_conjTranspose_mul_self W).eigenvalues k) ^ (p / 2)) ^ (1 / p)
    let H : Set (EuclideanSpace ℝ (Fin d) → Fin c → ℝ) :=
      {h | ∃ w : Fin c → EuclideanSpace ℝ (Fin d), sch (mat w) ≤ Λ ∧
        h = fun x j => inner ℝ (w j) x}
    (∀ h ∈ H, ∀ x y, Ψ y (h x) ∈ Set.Icc 0 BΨ) →
    (∀ h ∈ H, Measurable (fun z : EuclideanSpace ℝ (Fin d) × Fin c => Ψ z.2 (h z.1))) →
    Measurable (fun S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c =>
      sSup ((fun h : EuclideanSpace ℝ (Fin d) → Fin c → ℝ => (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1)) '' H)) →
    Measurable (fun W : (Fin n → EuclideanSpace ℝ (Fin d) × Fin c) ×
        (Fin n → EuclideanSpace ℝ (Fin d) × Fin c) =>
      sSup ((fun h : EuclideanSpace ℝ (Fin d) → Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (Ψ (W.2 i).2 (h (W.2 i).1) - Ψ (W.1 i).2 (h (W.1 i).1))) '' H)) →
    (∀ σ : Fin n → Bool, Measurable (fun S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c =>
      sSup ((fun h : EuclideanSpace ℝ (Fin d) → Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * Ψ (S i).2 (h (S i).1)) '' H))) →
    ∀ δ : ℝ, 0 < δ → δ < 1 →
    1 - δ ≤ (Measure.pi (fun _ : Fin n => D)
      {S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c | ∀ h ∈ H, (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1) -
        3 * BΨ * Real.sqrt (Real.log (2 / δ) / (2 * n)) ≤
        2 * Λ * Real.sqrt Real.pi / n * Real.sqrt (∑ i, ‖(S i).1‖ ^ 2) *
          (if p ≤ 2 then 1 else (min c d : ℝ) ^ (1 / 2 - 1 / p)) *
          (L1 * Real.sqrt c + L2)}).toReal := by
  intro mat sch H hb hm hΦ hghost hrad δ hδ hδ1
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  set κ : ℝ := if p ≤ 2 then 1 else (min c d : ℝ) ^ (1 / 2 - 1 / p) with hκ
  have hκ0 : 0 ≤ κ := by rw [hκ]; split_ifs <;> positivity
  have hmat0 : mat 0 = 0 := by ext r j; simp [mat]
  have hHne : H.Nonempty := ⟨fun x j => inner ℝ ((0 : Fin c → EuclideanSpace ℝ (Fin d)) j) x,
    0, by show sch (mat 0) ≤ Λ; rw [hmat0, show sch 0 = 0 from sch_zero p hp]; exact hΛ, rfl⟩
  set M : (Fin n → EuclideanSpace ℝ (Fin d) × Fin c) → ℝ := fun S =>
    Λ * κ * (L1 * Real.sqrt c + L2) * Real.sqrt (∑ i, ‖(S i).1‖ ^ 2) with hMdef
  have hM : ∀ (S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c) (T : Type) [Fintype T] [Nonempty T]
      (h : T → EuclideanSpace ℝ (Fin d) → Fin c → ℝ), (∀ t, h t ∈ H) →
      L1 * ∫ ω, Finset.univ.sup' Finset.univ_nonempty
          (fun t => ∑ i, ∑ j, ω (Sum.inr (i, j)) * h t (S i).1 j)
          ∂(Measure.pi fun _ : Fin n ⊕ (Fin n × Fin c) => gaussianReal 0 1) +
      L2 * ∫ ω, Finset.univ.sup' Finset.univ_nonempty
          (fun t => ∑ i, ω (Sum.inl i) * h t (S i).1 (S i).2)
          ∂(Measure.pi fun _ : Fin n ⊕ (Fin n × Fin c) => gaussianReal 0 1) ≤ M S := by
    intro S T _ _ h hmem
    choose W hW hWeq using hmem
    have hK : ∀ t (u : Fin c → EuclideanSpace ℝ (Fin d)),
        ∑ j, inner ℝ (W t j) (u j) ≤ κ * Λ * Real.sqrt (∑ j, ‖u j‖ ^ 2) := by
      intro t u
      have hfro := frob_le (mat (W t)) p hp
      have hnorm : ∑ r, ∑ j, mat (W t) r j ^ 2 = ∑ j, ‖W t j‖ ^ 2 := by
        rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
        rw [EuclideanSpace.norm_sq_eq]; simp [mat, Real.norm_eq_abs, sq_abs]
      rw [hnorm] at hfro
      have hsch : sch (mat (W t)) ≤ Λ := hW t
      calc ∑ j, inner ℝ (W t j) (u j) ≤ ∑ j, ‖W t j‖ * ‖u j‖ :=
            sum_le_sum fun j _ => real_inner_le_norm _ _
        _ ≤ Real.sqrt (∑ j, ‖W t j‖ ^ 2) * Real.sqrt (∑ j, ‖u j‖ ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt _ _ _
        _ ≤ (κ * Λ) * Real.sqrt (∑ j, ‖u j‖ ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
            refine hfro.trans ?_
            exact mul_le_mul_of_nonneg_left hsch hκ0
    obtain rfl : h = fun t x j => inner ℝ (W t j) x := funext fun t => hWeq t
    set x : Fin n → EuclideanSpace ℝ (Fin d) := fun i => (S i).1
    set r : Fin n → Fin c := fun i => (S i).2
    let z1 : Fin n ⊕ (Fin n × Fin c) → Fin c → EuclideanSpace ℝ (Fin d) := fun a j =>
      match a with
      | Sum.inl _ => 0
      | Sum.inr ij => if ij.2 = j then x ij.1 else 0
    let z2 : Fin n ⊕ (Fin n × Fin c) → Fin c → EuclideanSpace ℝ (Fin d) := fun a j =>
      match a with
      | Sum.inl i => if r i = j then x i else 0
      | Sum.inr _ => 0
    have hv1 : ∀ (ω : Fin n ⊕ (Fin n × Fin c) → ℝ) j,
        ∑ a, ω a • z1 a j = ∑ i, ω (Sum.inr (i, j)) • x i := by
      intro ω j
      rw [Fintype.sum_sum_type]
      simp only [z1, smul_zero, sum_const_zero, zero_add]
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_eq_single j (fun j' _ hj' => by simp [hj']) (by simp)]
      simp
    have hv2 : ∀ (ω : Fin n ⊕ (Fin n × Fin c) → ℝ) j,
        ∑ a, ω a • z2 a j = ∑ i, ω (Sum.inl i) • (if r i = j then x i else 0) := by
      intro ω j
      rw [Fintype.sum_sum_type]
      simp only [z2, smul_zero, sum_const_zero, add_zero]
    have e1 : ∀ (ω : Fin n ⊕ (Fin n × Fin c) → ℝ) t,
        ∑ i, ∑ j, ω (Sum.inr (i, j)) * inner ℝ (W t j) (x i) =
          ∑ j, inner ℝ (W t j) (∑ a, ω a • z1 a j) := by
      intro ω t
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [hv1, inner_sum]
      simp [inner_smul_right]
    have e2 : ∀ (ω : Fin n ⊕ (Fin n × Fin c) → ℝ) t,
        ∑ i, ω (Sum.inl i) * inner ℝ (W t (r i)) (x i) =
          ∑ j, inner ℝ (W t j) (∑ a, ω a • z2 a j) := by
      intro ω t
      simp_rw [hv2, inner_sum, inner_smul_right]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_eq_single (r i) (fun j' _ hj' => by simp [Ne.symm hj']) (by simp)]
      simp
    have hn0 : ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 = 0 := by simp
    have S1 : ∑ a, ∑ j, ‖z1 a j‖ ^ 2 = c * ∑ i, ‖x i‖ ^ 2 := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [z1, hn0, sum_const_zero, zero_add]
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_congr rfl fun j' _ => sum_eq_single j' (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
      simp
    have S2 : ∑ a, ∑ j, ‖z2 a j‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
      rw [Fintype.sum_sum_type]
      simp only [z2, hn0, sum_const_zero, add_zero]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_eq_single (r i) (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
      simp
    have B1 := gen_bound z1 W (κ * Λ) (mul_nonneg hκ0 hΛ) hK
    have B2 := gen_bound z2 W (κ * Λ) (mul_nonneg hκ0 hΛ) hK
    simp_rw [← e1] at B1
    simp_rw [← e2] at B2
    rw [S1] at B1
    rw [S2] at B2
    set A := ∑ i, ‖x i‖ ^ 2
    rw [Real.sqrt_mul hc0.le] at B1
    calc L1 * _ + L2 * _ ≤ L1 * (κ * Λ * (Real.sqrt c * Real.sqrt A)) +
          L2 * (κ * Λ * Real.sqrt A) := by
          gcongr
      _ = M S := by rw [hMdef]; ring
  have hT2 := FoundationsML.MultiClass.gaussian_complexity_data_dependent_bound_measurable hn D H hHne Ψ
    L1 L2 hL1 hL2 hΨ BΨ hBΨ hb hm hΦ hghost hrad M hM δ hδ hδ1
  refine hT2.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
  intro S hS h hh
  have := hS h hh
  rw [hMdef] at this
  calc _ ≤ _ := this
    _ = _ := by ring
