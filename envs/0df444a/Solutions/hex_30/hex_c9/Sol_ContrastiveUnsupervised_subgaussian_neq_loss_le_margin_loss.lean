-- Prove2me | solution 1 for ContrastiveUnsupervised.subgaussian_neq_loss_le_margin_loss
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-29T00:08:11.730916+00:00
-- url     : https://prove2.me/submissions/840355ec-6318-4181-b2c5-6dce3b89cb02

import Mathlib
import Definitions.hex_1a.hex_43.Def_ContrastiveUnsupervised_Basic

open MeasureTheory Filter Topology

universe u v

namespace ContrastiveUnsupervised

theorem _root_.solution {X : Type*} [MeasurableSpace X] {C : Type*}
    [Countable C] {d : ℕ} (D : C → Measure X) (ρ : C → ℝ) (hDρ : IsLatentClassModel D ρ)
    (hτ : collisionProb ρ < 1) (f : X → Rep d) (R σ : ℝ) (hf : IsBoundedRep f R)
    (hσ : 0 ≤ σ) (hsub : IsSubGaussianRep D f σ) (ε : ℝ) (hε : 0 < ε) :
    unsupLossNeq true D ρ 1 f ≤
      subGaussianMargin R σ ε *
          avgMeanSupLoss (marginHingeLoss (subGaussianMargin R σ ε)) D ρ 1 f + ε := by
  classical
  have hcut (m z a : ℝ) (ha : 0 ≤ a) (hz : z ≤ a) :
      max 0 (1 - m + z) ≤ (1+a) * max 0 (1 - m/(1+a)) := by
    have hp : 0 < 1+a := by linarith
    rw [mul_max_of_nonneg _ _ hp.le, mul_zero]
    apply max_le_max_left
    field_simp
    linarith
  have hscore (x y z : X) : |inner ℝ (f x) (f y - f z)| ≤ 2 * R^2 := by
    calc
      _ ≤ ‖f x‖ * ‖f y - f z‖ := abs_real_inner_le_norm _ _
      _ ≤ R * (R + R) := mul_le_mul (hf.2 x)
        ((norm_sub_le _ _).trans (add_le_add (hf.2 y) (hf.2 z)))
        (norm_nonneg _) ((norm_nonneg _).trans (hf.2 x))
      _ = _ := by ring
  letI : ∀ c, IsProbabilityMeasure (D c) := hDρ.1
  let proj (c : C) (v : Rep d) := fun y => inner ℝ v (f y - classMean D f c)
  let V (v : Rep d) : NNReal := ⟨‖v‖ ^ 2, sq_nonneg _⟩ * Real.toNNReal (σ ^ 2)
  have hp (c : C) (v : Rep d) : ProbabilityTheory.HasSubgaussianMGF (proj c v) (V v) (D c) := by
    by_cases hv : v = 0
    · subst v
      have hv0 : V (0 : Rep d) = 0 := by
        apply NNReal.eq
        change ‖(0 : Rep d)‖ ^ 2 * _ = 0
        simp
      rw [hv0]
      simpa only [proj, inner_zero_left] using (ProbabilityTheory.HasSubgaussianMGF.fun_zero (μ := D c))
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hu : ‖‖v‖⁻¹ • v‖ = 1 := by simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg v), hn]
    apply ((hsub c _ hu).const_mul ‖v‖).congr
    exact ae_of_all _ fun y => by simp [proj, real_inner_smul_left, ← mul_assoc, hn]
  have hnoise (a b : C) (v : Rep d) : ProbabilityTheory.HasSubgaussianMGF
      (fun p : X × X => proj b v p.2 - proj a v p.1) (V v + V v) ((D a).prod (D b)) := by
    have hfst : ProbabilityTheory.HasSubgaussianMGF (proj a v ∘ Prod.fst) (V v) ((D a).prod (D b)) := by
      apply ProbabilityTheory.HasSubgaussianMGF.of_map measurable_fst.aemeasurable
      simpa using hp a v
    have hsnd : ProbabilityTheory.HasSubgaussianMGF (proj b v ∘ Prod.snd) (V v) ((D a).prod (D b)) := by
      apply ProbabilityTheory.HasSubgaussianMGF.of_map measurable_snd.aemeasurable
      simpa using hp b v
    exact hsnd.sub_of_indepFun hfst (ProbabilityTheory.indepFun_prod₀
      (hp a v).aemeasurable (hp b v).aemeasurable).symm
  let K := 3 * (max 1 R)^2
  let L := Real.log (K / ε)
  let A := 2 * R * σ * Real.sqrt L
  have hK : 0 < K := by
    have hm : 0 < max 1 R := lt_max_of_lt_left zero_lt_one
    dsimp [K]; positivity
  have hlog : L = 2 * Real.log (max 1 R) + Real.log (3 / ε) := by
    have hm : 0 < max 1 R := lt_max_of_lt_left zero_lt_one
    dsimp [L,K]
    rw [show 3 * (max 1 R)^2 / ε = (max 1 R)^2 * (3 / ε) by ring,
      Real.log_mul (pow_ne_zero _ hm.ne') (div_ne_zero (by norm_num) hε.ne'), Real.log_pow]
    <;> norm_num
  have hmargin : subGaussianMargin R σ ε = 1 + A := by
    dsimp [subGaussianMargin,A]
    rw [hlog]
    split_ifs with h
    · rw [max_eq_right h]
    · simp [max_eq_left (le_of_not_ge h)]
  let m (a b : C) (x : X) := inner ℝ (f x) (classMean D f a - classMean D f b)
  let loss (x : X) (p : X × X) := max 0 (1 - inner ℝ (f x) (f p.1 - f p.2))
  have hfixed (a b : C) (x : X) : (∫ p, loss x p ∂(D a).prod (D b)) ≤
      (1 + A) * max 0 (1 - m a b x / (1 + A)) + ε := by
    let μ := (D a).prod (D b)
    let z := fun p : X × X => proj b (f x) p.2 - proj a (f x) p.1
    have hR := (norm_nonneg _).trans (hf.2 x)
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hB : 1 + 2 * R^2 ≤ K := by
      have hm : (1:ℝ) ≤ max 1 R := le_max_left _ _
      have hsq := pow_le_pow_left₀ hR (le_max_right 1 R) 2
      dsimp [K]
      nlinarith [sq_nonneg (max 1 R - 1)]
    have hl (p : X × X) : loss x p ≤ K :=
      max_le hK.le ((by linarith [(abs_le.mp (hscore x p.1 p.2)).1]) : _ ≤ K)
    have hfmeas := hf.1
    have hi : Integrable (loss x) μ := by
      apply Integrable.of_bound (by dsimp [loss]; fun_prop) K
      exact ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _ : 0 ≤ loss x p)]
        exact hl p
    have hu : 0 ≤ (1+A) * max 0 (1-m a b x/(1+A)) :=
      mul_nonneg (by linarith) (le_max_left _ _)
    by_cases hlarge : K ≤ ε
    · have h := integral_mono hi (integrable_const K) hl
      simp only [integral_const, probReal_univ, one_smul] at h
      linarith
    have hL : 0 < L := Real.log_pos ((one_lt_div hε).2 (lt_of_not_ge hlarge))
    have hz := hnoise a b (f x)
    have heq (p : X × X) : loss x p = max 0 (1 - m a b x + z p) := by
      dsimp [loss,m,z,proj]
      simp only [inner_sub_right]
      congr 1
      ring
    let S := {p : X × X | A < z p}
    have hs : MeasurableSet S := by
      apply measurableSet_lt measurable_const
      dsimp [z, proj]
      fun_prop
    have hV : (↑(V (f x) + V (f x)) : ℝ) = 2 * ‖f x‖^2 * σ^2 := by
      change ‖f x‖^2 * (↑(Real.toNNReal (σ^2)) : ℝ) + ‖f x‖^2 * (↑(Real.toNNReal (σ^2)) : ℝ) = _
      rw [Real.coe_toNNReal _ (sq_nonneg σ)]
      ring
    have htail : μ.real S ≤ ε/K := by
      by_cases hv : V (f x) + V (f x) = 0
      · rw [hv] at hz
        have hzero := hz.ae_eq_zero_of_hasSubgaussianMGF_zero
        have hnull : μ S = 0 := by
          apply measure_eq_zero_iff_ae_notMem.mpr
          filter_upwards [hzero] with p hp
          change ¬ A < z p
          change z p = 0 at hp
          rw [hp]
          exact not_lt.mpr hA
        simp [measureReal_def,hnull,div_nonneg hε.le hK.le]
      have hvpos : 0 < (↑(V (f x) + V (f x)) : ℝ) := by exact_mod_cast pos_of_ne_zero hv
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hf.2 x) 2
      calc
        μ.real S ≤ μ.real {p | A ≤ z p} := measureReal_mono (fun p (h : A < z p) => (show A ≤ z p from h.le))
        _ ≤ _ := hz.measure_ge_le hA
        _ ≤ Real.exp (-L) := by
          apply Real.exp_le_exp.mpr
          apply (div_le_iff₀ (mul_pos (by norm_num) hvpos)).2
          rw [hV]
          dsimp [A]
          nlinarith only [Real.sq_sqrt hL.le, mul_nonneg (sub_nonneg.mpr hsq) (mul_nonneg (sq_nonneg σ) hL.le),
            show (2*R*σ*Real.sqrt L)^2 = 4*R^2*σ^2*L by rw [mul_pow, Real.sq_sqrt hL.le]; ring]
        _ = ε/K := by rw [Real.exp_neg, Real.exp_log (div_pos hK hε), inv_div]
    have hI := (integrable_const (μ := μ) K).indicator hs
    calc
      _ ≤ ∫ p, ((1+A)*max 0 (1-m a b x/(1+A)) + S.indicator (fun _ => K) p) ∂μ := by
        apply integral_mono hi ((integrable_const _).add hI)
        intro p
        change loss x p ≤ (1+A)*max 0 (1-m a b x/(1+A)) + S.indicator (fun _ => K) p
        by_cases hp : p ∈ S
        · rw [Set.indicator_of_mem hp]; linarith [hl p]
        · rw [Set.indicator_of_notMem hp, add_zero, heq]
          exact hcut _ _ _ hA (le_of_not_gt hp)
      _ ≤ _ := by
        rw [integral_add (integrable_const _) hI, integral_const, integral_indicator_const _ hs]
        simp only [probReal_univ, one_smul, smul_eq_mul]
        linarith [(le_div_iff₀ hK).mp htail]

  let γ := 1 + A
  let φ := fun r : ℝ => max 0 (1 - r / γ)
  have hφ : Continuous φ := by dsimp [φ]; fun_prop
  obtain ⟨B,hB⟩ := (isCompact_Icc (α := ℝ) (a := -(2*R^2)) (b := 2*R^2)).exists_bound_of_continuousOn hφ.continuousOn
  let M := fun a b => ∫ x, φ (m a b x) ∂D a
  have hscoreV (v w u : Rep d) (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ R) (hu : ‖u‖ ≤ R) :
      inner ℝ v (w-u) ∈ Set.Icc (-(2*R^2)) (2*R^2) := by
    apply abs_le.mp
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul hv
      ((norm_sub_le _ _).trans (add_le_add hw hu)) (norm_nonneg _)
      ((norm_nonneg _).trans hv)).trans_eq (by ring))
  have hmean (a : C) : ‖classMean D f a‖ ≤ R := by
    simpa [classMean] using norm_integral_le_of_norm_le_const (ae_of_all (D a) hf.2)
  have hm_int (a b : C) : Integrable (fun x => φ (inner ℝ (f x)
      (classMean D f a - classMean D f b))) (D a) := by
    have hmeas := hf.1
    apply Integrable.of_bound (hφ.measurable.comp (by fun_prop)).aestronglyMeasurable B
    exact ae_of_all _ fun x => hB _ (hscoreV _ _ _ (hf.2 x) (hmean a) (hmean b))

  let U := fun a b => condUnsupLoss true D 1 f a (fun _ => b) Finset.univ
  have hU (a b : C) : U a b ≤ γ * M a b + ε := by
    let ν := Measure.pi fun _ : Fin 1 => D b
    let μ := (D a).prod ((D a).prod ν)
    let F := fun p : X × X × (Fin 1 → X) => loss p.1 (p.2.1,p.2.2 0)
    have hfmeas := hf.1
    have hi : Integrable F μ := by
      apply Integrable.of_bound (by dsimp [F,loss]; fun_prop) (1+2*R^2)
      apply ae_of_all
      intro p
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _ : 0 ≤ F p)]
      exact max_le (by positivity) (by linarith [(abs_le.mp (hscore p.1 p.2.1 (p.2.2 0))).1])
    have he : U a b = ∫ p, F p ∂μ := by
      simp [U,condUnsupLoss, stdLoss, hingeLoss, Finset.univ_unique, F, loss,
        contrastScores, μ, ν, classTupleMeasure, sub_eq_add_neg]
    rw [he, integral_prod _ hi]
    have hcomp := (hm_int a b).const_mul γ
    have he' : γ * M a b + ε = ∫ x, γ * φ (m a b x) + ε ∂D a := by
      rw [integral_add hcomp (integrable_const _), integral_const_mul, integral_const,
        probReal_univ, one_smul]
    rw [he']
    apply integral_mono hi.integral_prod_left (hcomp.add (integrable_const _))
    intro x
    let e := MeasurableEquiv.prodCongr (MeasurableEquiv.refl X)
      (MeasurableEquiv.piUnique (fun _ : Fin 1 => X))
    have hpres : MeasurePreserving e ((D a).prod ν) ((D a).prod (D b)) :=
      (MeasurePreserving.id (D a)).prod
        (measurePreserving_piUnique (fun _ : Fin 1 => D b))
    have hh := hpres.integral_comp e.measurableEmbedding (loss x)
    exact hh.le.trans (hfixed a b x)
  let w := fun p : C × C => ρ p.1 * ρ p.2
  have hw : Summable w := hDρ.2.2.summable.mul_of_nonneg hDρ.2.2.summable hDρ.2.1 hDρ.2.1
  have hw0 (p) : 0 ≤ w p := mul_nonneg (hDρ.2.1 _) (hDρ.2.1 _)
  have hw1 : ∑' p, w p = 1 := by
    simpa [hDρ.2.2.tsum_eq] using (hDρ.2.2.summable.tsum_mul_tsum hDρ.2.2.summable hw).symm
  let diag := fun p : C × C => if p.1 = p.2 then w p else 0
  have hd : Summable diag := Summable.of_nonneg_of_le (fun p => by simp [diag]; split <;> simp [hw0])
    (fun p => by dsimp [diag]; split <;> simp [hw0]) hw
  have hdτ : ∑' p, diag p = collisionProb ρ := by
    rw [hd.tsum_prod]
    unfold collisionProb
    apply tsum_congr
    intro a
    simpa [diag, w, pow_two] using (tsum_eq_single a (f := fun b : C => diag (a,b))
      (fun b hb => by simp [diag, Ne.symm hb]))

  let off := fun p : C × C => w p - diag p
  have hoff : Summable off := hw.sub hd
  have hoff0 (p) : 0 ≤ off p := by dsimp [off,diag]; split <;> simp [hw0]
  have hoff1 : ∑' p, off p = 1 - collisionProb ρ := by
    dsimp only [off]
    rw [hw.tsum_sub hd, hw1, hdτ]
  let t := fun p : C × C => off p * M p.1 p.2
  have ht : Summable t := by
    apply Summable.of_norm_bounded (hoff.mul_right B)
    intro p
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hoff0 p)]
    apply mul_le_mul_of_nonneg_left _ (hoff0 p)
    simpa [M,m, ← Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
      (ae_of_all (D p.1) fun x => hB _ (hscoreV _ _ _ (hf.2 x) (hmean p.1) (hmean p.2)))

  have hsingle (a : C) (v : C → ℝ) : marginHingeLoss γ {a} v = φ (v a) := by
    simp [marginHingeLoss,φ,sub_eq_add_neg,neg_div]
  have htask (a b : C) (hab : a ≠ b) :
      meanSupLoss (marginHingeLoss γ) D {a,b} (uniformOn {a,b}) f = (M a b + M b a)/2 := by
    have herase : ({a,b} : Finset C).erase b = {a} := by
      rw [Finset.pair_comm]; simp [hab.symm]
    simp [herase, meanSupLoss, supLoss, uniformOn, hab, hab.symm, hsingle, M, m, inner_sub_right,
      real_inner_comm (f _)] <;> ring
  have hinj (c : Fin 2 → C) : Function.Injective c ↔ c 0 ≠ c 1 := by
    constructor
    · exact fun h => h.ne (by decide)
    · intro h i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact (h hij).elim | exact (h hij.symm).elim
  let s := fun p : C × C => (t p + t p.swap)/2
  have hden : (∑' c : Fin 2 → C, if Function.Injective c then tupleWeight ρ c else 0) =
      1 - collisionProb ρ := by
    rw [← hw1, ← hdτ, ← hw.tsum_sub hd, ← (finTwoArrowEquiv C).tsum_eq (fun p => w p - diag p)]
    apply tsum_congr
    intro c
    simp only [hinj, tupleWeight, Fin.prod_univ_two, w, diag, finTwoArrowEquiv_apply]
    by_cases h : c 0 = c 1 <;> simp [h]
  have hnum : (∑' c : Fin 2 → C, if Function.Injective c then tupleWeight ρ c *
      meanSupLoss (marginHingeLoss γ) D (Finset.univ.image c) (uniformOn (Finset.univ.image c)) f else 0)
      = ∑' p, s p := by
    rw [← (finTwoArrowEquiv C).tsum_eq s]
    apply tsum_congr
    intro c
    simp only [hinj, tupleWeight, Fin.prod_univ_two, Finset.univ_fin2, Finset.image_insert,
      Finset.image_singleton, s, t, off, diag, w, finTwoArrowEquiv_apply, Prod.swap]
    by_cases h : c 0 = c 1
    · simp [h] <;> ring
    · simp [h, Ne.symm h, htask _ _ h] <;> ring
  have hswap := (Equiv.prodComm C C).tsum_eq t
  have hts : Summable (fun p : C × C => t p.swap) := (Equiv.prodComm C C).summable_iff.mpr ht

  have hsum : ∑' p, s p = ∑' p, t p := by
    unfold s
    rw [tsum_div_const, ht.tsum_add hts]
    change ((∑' p, t p) + ∑' p, t ((Equiv.prodComm C C) p)) / 2 = _
    rw [hswap]
    ring
  let u := fun p : C × C => off p * U p.1 p.2
  let rhs := fun p : C × C => γ * t p + off p * ε
  have hrhs : Summable rhs := (ht.mul_left γ).add (hoff.mul_right ε)
  have hle (p) : u p ≤ rhs p := by
    dsimp [u,rhs,t]
    calc
      _ ≤ off p * (γ * M p.1 p.2 + ε) := mul_le_mul_of_nonneg_left (hU p.1 p.2) (hoff0 p)
      _ = _ := by ring
  have hu : Summable u := Summable.of_nonneg_of_le (fun p => mul_nonneg (hoff0 p)
    (integral_nonneg fun z => by simp [stdLoss,hingeLoss,Finset.univ_unique])) hle hrhs
  have reindex (G : (Fin 1 → C) → ℝ) :
      (∑' cn, G cn) = ∑' b : C, G (fun _ => b) :=
    ((Equiv.funUnique (Fin 1) C).symm.tsum_eq G).symm
  have hcidx (a b : C) : (collisionIdx a (fun _ : Fin 1 => b)).card < 1 ↔ a ≠ b := by
    by_cases h : a = b <;> simp [collisionIdx,Finset.univ_unique,h,Ne.symm]
  have hprob : tupleProb ρ 1 (fun a cn => (collisionIdx a cn).card < 1) = ∑' p, off p := by
    unfold tupleProb
    rw [hoff.tsum_prod]
    apply tsum_congr
    intro a
    rw [reindex]
    apply tsum_congr
    intro b
    by_cases h : a = b <;> simp [hcidx,h,w,off,diag,tupleWeight,Fin.prod_univ_one]
  have hu' : unsupLossNeq true D ρ 1 f = (∑' p, u p) / (1-collisionProb ρ) := by
    unfold unsupLossNeq
    rw [hprob, hoff1, hu.tsum_prod]
    congr 1
    apply tsum_congr
    intro a
    rw [reindex]
    apply tsum_congr
    intro b
    by_cases h : a = b
    · simp [hcidx,h,u,off,diag]
    · simp [hcidx,h,Ne.symm h,u,off,diag,U,w,tupleWeight,Fin.prod_univ_one]
  change unsupLossNeq true D ρ 1 f ≤ _
  rw [hmargin, hu']
  change _ ≤ γ * avgMeanSupLoss (marginHingeLoss γ) D ρ 1 f + ε
  unfold avgMeanSupLoss
  rw [hden,hnum,hsum]
  apply (div_le_iff₀ (sub_pos.mpr hτ)).2
  have hh := hu.tsum_le_tsum hle hrhs
  dsimp only [rhs] at hh
  rw [((ht.mul_left γ).tsum_add (hoff.mul_right ε)), tsum_mul_left, tsum_mul_right, hoff1] at hh
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ (sub_pos.mpr hτ).ne',mul_comm ε]
  exact hh

end ContrastiveUnsupervised
