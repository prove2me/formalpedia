-- Prove2me | solution 1 for ContrastiveUnsupervised.same_class_loss_le_deviation
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T20:09:25.949512+00:00
-- url     : https://prove2.me/submissions/4a73e8a8-817f-40cf-81d6-2b8e63ad7ae6

import Mathlib
import Definitions.hex_1a.hex_43.Def_ContrastiveUnsupervised_Basic

open MeasureTheory Filter Topology

universe u v

namespace ContrastiveUnsupervised

theorem _root_.solution :
    ∃ c' : ℝ, 0 < c' ∧
      ∀ {X : Type u} [MeasurableSpace X] {C : Type v} [Countable C] {d : ℕ}
        (D : C → Measure X) (ρ : C → ℝ), IsLatentClassModel D ρ →
        ∀ (hinge : Bool) (f : X → Rep d) (R : ℝ), IsBoundedRep f R →
          unsupLossEq hinge D ρ f - 1 ≤ c' * intraclassDeviation D ρ f := by
  classical
  refine ⟨4, by norm_num, ?_⟩
  intro X _ C _ d D ρ hm hinge f R hf
  let V (c : C) := Real.sqrt (specNorm (classCov D f c)) * ∫ x, ‖f x‖ ∂D c
  let F (c : C) := condUnsupLoss hinge D 1 f c (fun _ => c) Finset.univ
  have hpoint (c : C) : F c - 1 ≤ 4 * V c := by
    have hzero : stdLoss hinge (Finset.univ : Finset (Fin 1)) (fun _ => 0) = 1 := by
      cases hinge <;> norm_num [stdLoss, logisticLoss, hingeLoss, Finset.sup'_const, Real.logb, Real.log_ne_zero_of_pos_of_ne_one]
    change condUnsupLoss hinge D 1 f c (fun _ => c) Finset.univ - 1 ≤ _
    rw [← hzero]
    have hhinge {ι : Type} (s : Finset ι) (v : ι → ℝ) :
        hingeLoss s v - hingeLoss s (fun _ => 0) ≤ ∑ i ∈ s, |v i| := by
      classical
      unfold hingeLoss
      split_ifs with h
      · have h0 : s.sup' h (fun _ => -(0 : ℝ)) = 0 := by
          simp [Finset.sup'_const]
        have hmax0 : max (0 : ℝ) (1 + 0) = 1 := by norm_num
        rw [h0, hmax0]
        have hle : s.sup' h (fun i => -v i) ≤ ∑ i ∈ s, |v i| := by
          refine Finset.sup'_le h _ (fun i hi => ?_)
          calc -v i ≤ |v i| := neg_le_abs (v i)
          _ ≤ ∑ j ∈ s, |v j| := Finset.single_le_sum (fun j _ => abs_nonneg (v j)) hi
        have hsum_nonneg : 0 ≤ ∑ i ∈ s, |v i| := Finset.sum_nonneg (fun i _ => abs_nonneg (v i))
        linarith [max_le (by linarith : (0 : ℝ) ≤ 1 + ∑ i ∈ s, |v i|) (by linarith : 1 + s.sup' h (fun i => -v i) ≤ 1 + ∑ i ∈ s, |v i|)]
      · simp [Finset.not_nonempty_iff_eq_empty.mp h]
    have hlog {ι : Type} (s : Finset ι) (v : ι → ℝ) :
        logisticLoss s v - logisticLoss s (fun _ => 0) ≤
          (∑ i ∈ s, |v i|) / Real.log 2 := by
      let A := ∑ i ∈ s, |v i|
      have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => abs_nonneg _
      have he : 1 ≤ Real.exp A := Real.one_le_exp hA
      have hs : (∑ i ∈ s, Real.exp (-v i)) ≤ ∑ _i ∈ s, Real.exp A := by
        apply Finset.sum_le_sum
        intro i hi
        exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (v j)) hi))
      have hb : 1 + (∑ i ∈ s, Real.exp (-v i)) ≤ (1 + (s.card : ℝ)) * Real.exp A := by
        simpa [add_mul] using add_le_add he hs
      have hp : 0 < 1 + (∑ i ∈ s, Real.exp (-v i)) := by positivity
      have h := Real.log_le_log hp hb
      rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp] at h
      simp only [logisticLoss, neg_zero, Real.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one, Real.logb]
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) (Real.log_nonneg (by norm_num))
    let t := 1
    have ht : 1 ≤ t := le_rfl
    have hD := hm.1
    let _ := hD c
    let m := classMean D f c
    let g (y : X) := f y - m
    have hc (p : Rep d → ℝ) (hp : Continuous p) :
        Integrable (fun y => p (f y)) (D c) := by
      obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Rep d) R).exists_bound_of_continuousOn hp.continuousOn
      exact Integrable.of_bound (hp.measurable.comp hf.1).aestronglyMeasurable B
        (ae_of_all _ fun y => hB _ (by simpa using hf.2 y))
    let q (a : Rep d) (y : X) := inner ℝ a (g y)
    let L := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (classCov D f c))
    have hcov (a : Rep d) : (∫ y, q a y ^ 2 ∂D c) = inner ℝ a (L a) := by
      let w (i j : Fin d) (y : X) := g y i * g y j * a j * a i
      have hw (i j) : Integrable (w i j) (D c) :=
        hc (fun z => (z-m) i * (z-m) j * a j * a i) (by fun_prop)
      have hex (y) : q a y ^ 2 = ∑ i, ∑ j, w i j y := by
        simp only [q, PiLp.inner_apply, Real.inner_apply, pow_two, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        dsimp [w]
        ring
      simp_rw [hex]
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hw i j))]
      simp_rw [integral_finsetSum _ (fun j _ => hw _ j)]
      simp only [L, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin_apply,
        PiLp.inner_apply, Real.inner_apply, Matrix.mulVec, dotProduct,
        Finset.mul_sum, w, integral_mul_const]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _
    have hproj (a : Rep d) : (∫ y, |q a y| ∂D c) ≤
        Real.sqrt (specNorm (classCov D f c)) * ‖a‖ := by
      have hq : Integrable (fun y => |q a y|) (D c) :=
        hc (fun z => |inner ℝ a (z-m)|) (by fun_prop)
      have hq2 : Integrable (fun y => |q a y| ^ 2) (D c) :=
        hc (fun z => |inner ℝ a (z-m)| ^ 2) (by fun_prop)
      let b := ∫ y, |q a y| ∂D c
      have hvar : 0 ≤ ∫ y, (|q a y| ^ 2 - (2*b)*|q a y| + b^2) ∂D c :=
        integral_nonneg fun y => by change 0 ≤ |q a y| ^ 2 - (2*b)*|q a y| + b^2; nlinarith [sq_nonneg (|q a y|-b)]
      have hd : Integrable (fun y => |q a y|^2 - (2*b)*|q a y|) (D c) := hq2.sub (hq.const_mul _)
      rw [integral_add hd (integrable_const (b^2)),
        integral_sub hq2 (hq.const_mul _), integral_const_mul, integral_const] at hvar
      simp only [sq_abs, probReal_univ, one_smul, hcov] at hvar
      have hop := (real_inner_le_norm a (L a)).trans
        (mul_le_mul_of_nonneg_left (L.le_opNorm a) (norm_nonneg a))
      change inner ℝ a (L a) ≤ ‖a‖ * (specNorm (classCov D f c) * ‖a‖) at hop
      have hs := Real.sq_sqrt (norm_nonneg L)
      change Real.sqrt (specNorm (classCov D f c)) ^ 2 = specNorm (classCov D f c) at hs
      change b ≤ _
      refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      rw [mul_pow, hs]
      change 0 ≤ inner ℝ a (L a) - 2*b*b + b^2 at hvar
      nlinarith only [hop,hvar]
    let ν := (D c).prod (Measure.pi fun _ : Fin t => D c)
    let μ := (D c).prod ν
    let K := Real.sqrt (specNorm (classCov D f c))
    let B := K * ∫ x, ‖f x‖ ∂D c
    let P (s : X × (Fin t → X) → X) (z : X × X × (Fin t → X)) := |q (f z.1) (s z.2)|
    have hm := hf.1
    have hpI (s : X × (Fin t → X) → X) (hs : MeasurePreserving s ν (D c)) :
        Integrable (P s) μ := by
      have hsm := hs.measurable
      apply Integrable.of_bound (C := R * (R + ‖m‖))
      · apply Measurable.aestronglyMeasurable
        dsimp [P,q,g]
        fun_prop
      · apply ae_of_all
        intro z
        simp only [P, Real.norm_eq_abs, abs_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hf.2 z.1) ((norm_sub_le (f (s z.2)) m).trans (add_le_add (hf.2 (s z.2)) (le_refl ‖m‖)))
            (norm_nonneg (g (s z.2))) ((norm_nonneg _).trans (hf.2 z.1)))
    have hpB (s : X × (Fin t → X) → X) (hs : MeasurePreserving s ν (D c)) :
        (∫ z, P s z ∂μ) ≤ B := by
      rw [integral_prod _ (hpI s hs)]
      dsimp only [B]
      rw [← integral_const_mul]
      apply integral_mono (hpI s hs).integral_prod_left ((hc _ continuous_norm).const_mul K)
      intro x
      change (∫ y, |q (f x) (s y)| ∂ν) ≤ _
      have ha : Measurable (fun y => |q (f x) y|) := by dsimp [q,g]; fun_prop
      rw [← integral_map hs.measurable.aemeasurable ha.aestronglyMeasurable, hs.map_eq]
      exact hproj _
    let n (i : Fin t) (y : X × (Fin t → X)) := y.2 i
    have hpos : MeasurePreserving Prod.fst ν (D c) := measurePreserving_fst
    have hn (i : Fin t) : MeasurePreserving (n i) ν (D c) :=
      (measurePreserving_eval (fun _ : Fin t => D c) i).comp measurePreserving_snd
    let U (i : Fin t) (z : X × X × (Fin t → X)) := P Prod.fst z + P (n i) z
    have hui (i) : Integrable (U i) μ := (hpI _ hpos).add (hpI _ (hn i))
    have hub (i) : (∫ z, U i z ∂μ) ≤ B+B := by
      unfold U
      rw [integral_add (hpI _ hpos) (hpI _ (hn i))]
      exact add_le_add (hpB _ hpos) (hpB _ (hn i))
    have hscore (i) (z) : |contrastScores f z i| ≤ U i z := by
      have he : contrastScores f z i = q (f z.1) z.2.1 - q (f z.1) (z.2.2 i) := by
        simp [contrastScores,q,g,inner_sub_right]
      rw [he,sub_eq_add_neg]
      simpa [U,P,n] using abs_add_le (q (f z.1) z.2.1) (-q (f z.1) (z.2.2 i))
    let Z := stdLoss hinge (Finset.univ : Finset (Fin t)) (fun _ => 0)
    let F (z : X × X × (Fin t → X)) := stdLoss hinge Finset.univ (contrastScores f z)
    have hl (z) : F z ≤ Z + 2 * ∑ i, U i z := by
      let A := ∑ i, |contrastScores f z i|
      have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => abs_nonneg _
      have hS : A ≤ ∑ i, U i z := Finset.sum_le_sum fun i _ => hscore i z
      cases hinge
      · have h := hlog Finset.univ (contrastScores f z)
        change F z - Z ≤ A / Real.log 2 at h
        have hL : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have h' : A / Real.log 2 ≤ 2*A := (div_le_iff₀ (by linarith)).2
          (by nlinarith [mul_nonneg hA (sub_nonneg.mpr hL)])
        linarith
      · have h := hhinge Finset.univ (contrastScores f z)
        change F z - Z ≤ A at h
        linarith
    have hZ : 0 ≤ Z := by
      cases hinge
      · apply Real.logb_nonneg (by norm_num)
        simp
      · simp [Z,stdLoss,hingeLoss] <;> split_ifs <;> positivity
    have hB : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun x => norm_nonneg _)
    change (∫ z, F z ∂μ) - Z ≤ 4 * B
    by_cases hi : Integrable F μ
    · have hsum := integrable_finsetSum Finset.univ (fun i _ => hui i)
      have hh := integral_mono hi ((integrable_const Z).add (hsum.const_mul 2)) hl
      change (∫ z, F z ∂μ) ≤ ∫ z, Z + 2 * ∑ i, U i z ∂μ at hh
      rw [integral_add (integrable_const Z) (hsum.const_mul 2), integral_const_mul,
        integral_finsetSum _ (fun i _ => hui i), integral_const, probReal_univ, one_smul] at hh
      have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hub i)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      simp only [t, Nat.cast_one, one_mul] at h
      linarith
    · rw [integral_undef hi]
      have : 0 ≤ 4 * B := by positivity
      linarith
  have hs (i : C) : ρ i ≤ 1 := by
    rw [← hm.2.2.tsum_eq]
    exact hm.2.2.summable.le_tsum i (fun j _ => hm.2.1 j)
  have hsum : Summable (fun i => ρ i ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => by
      simpa [pow_two] using mul_le_mul_of_nonneg_left (hs i) (hm.2.1 i)) hm.2.2.summable
  have hpos : 0 < collisionProb ρ := by
    obtain ⟨c,hc⟩ : ∃ c, ρ c ≠ 0 := by
      by_contra! hn
      have h := hm.2.2.tsum_eq
      simp [hn] at h
    exact (sq_pos_of_ne_zero hc).trans_le (hsum.le_tsum c (fun i _ => sq_nonneg _))
  letI (c : C) : IsProbabilityMeasure (D c) := hm.1 c
  have hb {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : C) (g : X → E) (a : ℝ)
      (h : ∀ x, ‖g x‖ ≤ a) : ‖∫ x, g x ∂D c‖ ≤ a := by
    simpa using norm_integral_le_of_norm_le_const (ae_of_all (D c) h)
  have hentry (c : C) (i j : Fin d) : ‖classCov D f c i j‖ ≤ (|R| + |R|)^2 := by
    have hcoord (x : X) (k : Fin d) : ‖f x k - classMean D f c k‖ ≤ |R| + |R| := by
      apply (norm_sub_le _ _).trans
      exact add_le_add (((PiLp.norm_apply_le _ _).trans (hf.2 x)).trans (le_abs_self _))
        (((PiLp.norm_apply_le _ _).trans (hb c f R hf.2)).trans (le_abs_self _))
    apply hb
    intro x
    rw [norm_mul, pow_two]
    exact mul_le_mul (hcoord x i) (hcoord x j) (norm_nonneg _) (by positivity)
  let T : (Fin d → Fin d → ℝ) →ₗ[ℝ] (Rep d →L[ℝ] Rep d) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  let K := ‖LinearMap.toContinuousLinearMap T‖ * (|R| + |R|)^2
  have hk (c : C) : specNorm (classCov D f c) ≤ K := by
    apply ((LinearMap.toContinuousLinearMap T).le_opNorm (classCov D f c)).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (pi_norm_le_iff_of_nonneg (sq_nonneg _)).2
    intro i
    exact (pi_norm_le_iff_of_nonneg (sq_nonneg _)).2 (hentry c i)
  have hv (c : C) : 0 ≤ V c := mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
  have hvb (c : C) : V c ≤ Real.sqrt K * |R| := by
    apply mul_le_mul (Real.sqrt_le_sqrt (hk c)) _ (integral_nonneg fun _ => norm_nonneg _) (Real.sqrt_nonneg _)
    apply (le_abs_self _).trans
    exact (hb c (fun x => ‖f x‖) R (fun x => by simpa using hf.2 x)).trans (le_abs_self _)
  have sv : Summable (fun c => ρ c ^ 2 * V c) :=
    Summable.of_nonneg_of_le (fun c => mul_nonneg (sq_nonneg _) (hv c))
      (fun c => mul_le_mul_of_nonneg_left (hvb c) (sq_nonneg _)) (hsum.mul_right _)
  change (∑' c, ρ c ^ 2 * F c) / collisionProb ρ - 1 ≤ 4 * ((∑' c, ρ c ^ 2 * V c) / collisionProb ρ)
  rw [← mul_div_assoc, sub_le_iff_le_add, div_add_one hpos.ne', div_le_div_iff_of_pos_right hpos]
  by_cases sf : Summable (fun c => ρ c ^ 2 * F c)
  · rw [← tsum_mul_left, collisionProb, ← (sv.mul_left 4).tsum_add hsum]
    apply sf.tsum_le_tsum _ ((sv.mul_left 4).add hsum)
    intro c
    nlinarith only [mul_nonneg (sq_nonneg (ρ c)) (sub_nonneg.mpr (hpoint c))]
  · rw [tsum_eq_zero_of_not_summable sf]
    positivity

end ContrastiveUnsupervised
