-- Prove2me | solution 1 for InfoGen.Gibbs.gibbs_gen_bound
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T00:18:12.704848+00:00
-- url     : https://prove2.me/submissions/3ea86ef1-8cd8-43cb-ac9b-f769e09f2cd6

import Mathlib
import Definitions.hex_4d.hex_91.Def_InfoGen_Gibbs_Setting

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal ProbabilityTheory
open InfoGen.Gibbs LearnStability.Characterization Real
noncomputable section
namespace FreeEnergy
set_option maxHeartbeats 1000000
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] {n : ℕ}
lemma bounded {f : W → ℝ} (Q : Measure W) [IsFiniteMeasure Q]
    (hm : Measurable f) (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) : Integrable f Q :=
  Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun w => by
    rw [Real.norm_eq_abs,abs_of_nonneg (h w).1]; exact (h w).2)

lemma normalization {f : W → ℝ} (Q : Measure W) [IsFiniteMeasure Q]
    (hm : Measurable f) (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (β : ℝ) (hβ : 0 < β) :
    Integrable (fun w => exp (-β * f w)) Q := by
  apply bounded Q (measurable_const.mul hm |>.exp)
  exact fun w => ⟨(exp_pos _).le,Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) (h w).1)⟩

lemma riskIcc (ℓ : W → Z → ℝ) (h : ∀ w z, ℓ w z ∈ Set.Icc (0:ℝ) 1)
    (hn : 0 < n) (s : Fin n → Z) (w : W) :
    empRisk ℓ s w ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (Finset.sum_nonneg (fun i _ => (h w (s i)).1)) (by positivity),?_⟩
  rw [empRisk,div_le_iff₀ (by positivity)]
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (h w (s i)).2)

lemma mix (μ : Measure Z) [IsProbabilityMeasure μ] (ν : Measure W) [IsProbabilityMeasure ν]
    (f : Z × W → ℝ) (hm : Measurable f) (c : ℝ≥0)
    (hs : ∀ w, HasSubgaussianMGF (fun z => f (z,w)) c μ) :
    HasSubgaussianMGF f c (μ.prod ν) := by
  have hi (t : ℝ) : Integrable (fun p => exp (t*f p)) (μ.prod ν) := by
    have he : Measurable (fun p => exp (t * f p)) := (measurable_const.mul hm).exp
    rw [integrable_prod_iff' he.aestronglyMeasurable]
    refine ⟨ae_of_all _ (fun w => (hs w).integrable_exp_mul t),?_⟩
    apply Integrable.of_bound (StronglyMeasurable.integral_prod_left'
      he.stronglyMeasurable.norm).aestronglyMeasurable (exp (c*t^2/2))
    apply ae_of_all
    intro w
    simp only [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    rw [abs_of_nonneg (integral_nonneg fun _ => (exp_pos _).le)]
    exact (hs w).mgf_le t
  refine ⟨hi,fun t => ?_⟩
  unfold mgf
  rw [integral_prod_symm _ (hi t)]
  have he := (integrable_prod_iff' (hi t).aestronglyMeasurable).mp (hi t) |>.2
  simp only [Real.norm_eq_abs,abs_of_pos (exp_pos _)] at he
  exact (integral_mono he (integrable_const _) (fun w => (hs w).mgf_le t)).trans_eq (by simp)

lemma single (μ : Measure Z) [IsProbabilityMeasure μ] (hn : 0 < n) (f : Z → ℝ)
    (hf : Measurable f) (σ : ℝ≥0) (h : HasSubgaussianMGF (fun z => f z - ∫ v,f v ∂μ) (σ^2) μ) :
    let F := fun s : Fin n → Z => (∑ i, f (s i))/n - ∫ z,f z ∂μ
    HasSubgaussianMGF F (σ^2/n) (sampleLaw μ n) ∧ (∫ s, F s ∂sampleLaw μ n) = 0 := by
  let g := fun z => f z - ∫ v, f v ∂μ
  have hm : Measurable g := hf.sub measurable_const
  have sub (i : Fin n) : HasSubgaussianMGF (fun s : Fin n → Z => g (s i)) (σ^2) (sampleLaw μ n) := by
    have p := measurePreserving_eval (fun _ : Fin n => μ) i
    exact HasSubgaussianMGF.of_map p.measurable.aemeasurable
      (X:=g) (by rw [show Measure.map (fun s : Fin n → Z => s i) (sampleLaw μ n) = μ from p.map_eq]; exact h)
  have a := HasSubgaussianMGF.sum_of_iIndepFun (s:=Finset.univ)
    (iIndepFun_pi (μ:=fun _ : Fin n => μ) (X:=fun _ => g) (fun _ => hm.aemeasurable))
    (c:=fun _ => σ^2) (fun i _ => sub i)
  have eq (s : Fin n → Z) : (∑ i, f (s i))/n - (∫ z,f z ∂μ) =
      (n:ℝ)⁻¹ * ∑ i, g (s i) := by
    simp [g,Finset.sum_sub_distrib]
    field_simp
  simp only [eq]
  constructor
  · convert a.const_mul ((n:ℝ)⁻¹) using 1
    · apply NNReal.eq
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_pow]
      change (σ:ℝ)^2/n = ((n:ℝ)⁻¹)^2 * ((n:ℝ)*(σ:ℝ)^2)
      field_simp
    · rfl
  · have fi : Integrable f μ := by
      refine (h.integrable.add (integrable_const (∫ v, f v ∂μ))).congr (ae_of_all _ fun z => ?_)
      exact sub_add_cancel _ _
    have ez : (∫ z,g z ∂μ) = 0 := by
      unfold g
      rw [integral_sub fi (integrable_const _)]
      simp
    rw [integral_const_mul,integral_finsetSum _ (fun i _ => (sub i).integrable)]
    have ea (i : Fin n) : (∫ s,g (s i) ∂sampleLaw μ n) = 0 :=
      (integral_comp_eval (μ:=fun _ : Fin n => μ) (i:=i) (f:=g) hm.aestronglyMeasurable).trans ez
    simp [ea]
lemma riskMeas (ℓ : W → Z → ℝ) (hℓ : Measurable (Function.uncurry ℓ)) :
    Measurable (Function.uncurry (empRisk (m:=n) ℓ)) := by
  change Measurable (fun p : (Fin n → Z) × W => (∑ i, ℓ p.2 (p.1 i)) / n)
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro i _
  exact hℓ.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))


lemma logJensen (B : Measure W) [IsProbabilityMeasure B] (u : W → ℝ) (hu : Integrable u B)
    (he : Integrable (fun x => exp (u x)) B) :
    (∫ x,u x ∂B) ≤ log (∫ x,exp (u x) ∂B) :=
  (Real.le_log_iff_exp_le (integral_exp_pos he)).mpr
    (convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (by simp) hu he)

lemma twoTilts (B : Measure W) [IsProbabilityMeasure B] (u : W → ℝ)
    (hm : Measurable u) (b : ℝ) (hb : ∀ x, |u x| ≤ b) (c : ℝ) :
    let G := B.tilted u
    (∫ x, u x ∂B) ≤ (∫ x, u x ∂G) ∧
      (∫ x, u x ∂G) + (∫ x, u x ∂B) ≤
        c + (exp (-c) * (∫ x, exp (2*u x) ∂B) - 1) := by
  have ui (Q : Measure W) [IsProbabilityMeasure Q] : Integrable u Q :=
    Integrable.of_bound hm.aestronglyMeasurable b (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs];exact hb x)
  have ei (Q : Measure W) [IsProbabilityMeasure Q] : Integrable (fun x => exp (u x)) Q := by
    apply Integrable.of_bound hm.exp.aestronglyMeasurable (exp b)
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hb x))
  let G := B.tilted u
  have gp : IsProbabilityMeasure G := isProbabilityMeasure_tilted (ei B)
  have ni : Integrable (fun x => exp ((-u) x)) G := by
    apply Integrable.of_bound hm.neg.exp.aestronglyMeasurable (exp b)
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact Real.exp_le_exp.mpr (neg_le_abs _ |>.trans (hb x))
  have r := logJensen B u (ui B) (ei B)
  have l := logJensen G (-u) (ui G).neg ni
  have h := logJensen G u (ui G) (ei G)
  have hp := integral_exp_pos (ei B)
  unfold G at l h
  rw [integral_exp_tilted,add_neg_cancel] at l
  simp only [Pi.neg_apply,integral_neg] at l
  simp only [Pi.zero_apply,exp_zero, integral_const,probReal_univ,one_smul,one_div,Real.log_inv] at l
  have ep : 0 < ∫ x, exp ((u+u) x) ∂B := by
    have he := integral_exp_pos (ei G)
    unfold G at he
    rw [integral_exp_tilted] at he
    simpa only [zero_mul] using (lt_div_iff₀ hp).mp he
  rw [integral_exp_tilted, Real.log_div ep.ne' hp.ne'] at h
  have up := Real.log_le_sub_one_of_pos (mul_pos (Real.exp_pos (-c)) ep)
  rw [Real.log_mul (exp_pos _).ne' ep.ne', Real.log_exp] at up
  simp only [Pi.add_apply,← two_mul] at h up
  constructor <;> linarith

lemma average (P : Measure Z) [IsProbabilityMeasure P] (B : Measure W) [IsProbabilityMeasure B]
    (G : Kernel Z W) [IsMarkovKernel G] (u : Z × W → ℝ)
    (hm : Measurable u) (b : ℝ) (hb : ∀ p, |u p| ≤ b)
    (hg : ∀ s, G s = B.tilted (fun w => u (s,w))) (c : ℝ)
    (hu : (∫ p,u p ∂P.prod B) = 0)
    (he : Integrable (fun p => exp (2*u p)) (P.prod B))
    (hc : (∫ p,exp (2*u p) ∂P.prod B) ≤ exp c) :
    (∫ p, u p ∂P ⊗ₘ G) ∈ Set.Icc (0:ℝ) c := by
  have ui (Q : Measure (Z × W)) [IsProbabilityMeasure Q] : Integrable u Q :=
    Integrable.of_bound hm.aestronglyMeasurable b (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs];exact hb x)
  let D := fun s => ∫ w, u (s,w) ∂B
  let V := fun s => ∫ w, u (s,w) ∂G s
  let E := fun s => ∫ w, exp (2*u (s,w)) ∂B
  have id : Integrable D P := (ui (P.prod B)).integral_prod_left
  have iv : Integrable V P := (ui (P ⊗ₘ G)).integral_compProd
  have ie : Integrable E P := he.integral_prod_left
  have hd : (∫ s,D s ∂P) = 0 := (integral_prod _ (ui (P.prod B))).symm.trans hu
  have e : exp (-c) * (∫ s,E s ∂P) ≤ 1 := by
    rw [show (∫ s,E s ∂P) = _ from (integral_prod _ he).symm,exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
    exact hc
  have pointwise (s : Z) : D s ≤ V s ∧ V s + D s ≤ c + (exp (-c)*E s - 1) := by
    unfold D V E
    rw [hg]
    exact twoTilts B _ (hm.comp measurable_prodMk_left) b (fun w => hb (s,w)) c
  rw [Measure.integral_compProd (ui (P ⊗ₘ G))]
  refine ⟨hd ▸ integral_mono id iv (fun s => (pointwise s).1),?_⟩
  have r := integral_mono (iv.add id)
    ((integrable_const c).add ((ie.const_mul (exp (-c))).sub (integrable_const (1:ℝ))))
    (fun s => (pointwise s).2)
  simp only [Pi.add_apply,Pi.sub_apply] at r
  rw [integral_add iv id,hd,integral_add (integrable_const c) (show Integrable (fun s => exp (-c)*E s - 1) P from (ie.const_mul _).sub (integrable_const _)),
    integral_sub (ie.const_mul _) (integrable_const _),integral_const_mul] at r
  simp only [integral_const,probReal_univ,one_smul] at r
  change (∫ s,V s ∂P) ≤ c
  linarith

end FreeEnergy
open FreeEnergy

theorem solution {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure Z) [IsProbabilityMeasure μ] (n : ℕ) (hn : 0 < n)
    (ℓ : W → Z → ℝ) (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1)
    (Q : Measure W) [IsProbabilityMeasure Q]
    (β : ℝ) (hβ : 0 < β) :
    |InfoGen.Expected.genError ℓ μ (gibbsKernel (n := n) ℓ Q β)| ≤ β / (2 * (n : ℝ)) := by
  let P := sampleLaw μ n
  let G : Kernel (Fin n → Z) W := gibbsKernel ℓ Q β
  let F : (Fin n → Z) → W → ℝ := empRisk ℓ
  let H := fun s w => exp (-β * F s w)
  let N := fun s => ∫ x, H s x ∂Q
  have mp : IsProbabilityMeasure P := by unfold P sampleLaw; infer_instance
  have fm : Measurable (Function.uncurry F) := riskMeas ℓ hℓ
  have fb : ∀ s x, F s x ∈ Set.Icc (0:ℝ) 1 := riskIcc ℓ hℓ01 hn
  have ms (s) : Measurable (F s) := fm.comp measurable_prodMk_left
  have mh : Measurable (Function.uncurry H) := (measurable_const.mul fm).exp
  have mn : Measurable N := (StronglyMeasurable.integral_prod_right
    (ν:=Q) (f:=H) mh.stronglyMeasurable).measurable
  have kg (s) : G s = Q.tilted (fun x => -β * F s x) := by
    have meas : Measurable (Function.uncurry (fun s x => ENNReal.ofReal (H s x / N s))) :=
      (mh.div (mn.comp measurable_fst)).ennreal_ofReal
    exact Kernel.withDensity_apply (Kernel.const _ Q) meas s
  have gp (s) : IsProbabilityMeasure (G s) := by
    rw [kg]
    exact isProbabilityMeasure_tilted (normalization Q (ms s) (fb s) β hβ)
  have mark : IsMarkovKernel G := ⟨gp⟩
  let L := risk ℓ μ
  have lm : Measurable L :=
    (StronglyMeasurable.integral_prod_right (ν:=μ) (f:=ℓ) hℓ.stronglyMeasurable).measurable
  have lb (w : W) : L w ∈ Set.Icc (0:ℝ) 1 := by
    have hi := bounded μ (hℓ.comp measurable_prodMk_left) (hℓ01 w)
    refine ⟨integral_nonneg (fun z => (hℓ01 w z).1),?_⟩
    have h := integral_mono hi (integrable_const (1:ℝ)) (show ℓ w ≤ fun _ => 1 from fun z => (hℓ01 w z).2)
    simpa [L,risk] using h
  let B := Q.tilted (fun w => -β*L w)
  have bi := normalization Q lm lb β hβ
  have bp : IsProbabilityMeasure B := isProbabilityMeasure_tilted bi
  let d := fun p : (Fin n → Z) × W => F p.1 p.2 - L p.2
  let u := fun p : (Fin n → Z) × W => β * (L p.2 - F p.1 p.2)
  have dm : Measurable d := fm.sub (lm.comp measurable_snd)
  have um : Measurable u := measurable_const.mul ((lm.comp measurable_snd).sub fm)
  have ub (p) : |u p| ≤ β := by
    unfold u
    rw [abs_mul,abs_of_pos hβ]
    apply mul_le_of_le_one_right hβ.le
    exact abs_le.mpr ⟨by linarith [(lb p.2).1,(fb p.1 p.2).2],by linarith [(lb p.2).2,(fb p.1 p.2).1]⟩
  have bg (s) : G s = B.tilted (fun w => u (s,w)) := by
    unfold B
    rw [kg,tilted_tilted bi]
    congr 1
    funext w
    simp only [Pi.add_apply,u]
    ring
  let σ := (1:ℝ≥0)/2
  have fixed (w) : HasSubgaussianMGF (fun s => d (s,w)) (σ^2/n) P ∧
      (∫ s,d (s,w) ∂P) = 0 := by
    have msw : Measurable (ℓ w) := hℓ.comp measurable_prodMk_left
    have h := hasSubgaussianMGF_of_mem_Icc msw.aemeasurable (ae_of_all μ (hℓ01 w))
    exact single μ hn _ msw σ (by simpa [σ] using h)
  have sub := mix P B d dm (σ^2/n) (fun w => (fixed w).1)
  have dz : (∫ p,d p ∂P.prod B) = 0 := by
    rw [integral_prod_symm _ sub.integrable]
    simp [fun w => (fixed w).2]
  have ueq (p) : u p = -β * d p := by unfold u d;ring
  have uz : (∫ p,u p ∂P.prod B) = 0 := by simp_rw [ueq];rw [integral_const_mul,dz,mul_zero]
  let c := β^2/(2*n)
  have e (p) : 2*u p = (-2*β) * d p := by rw [ueq];ring
  have ei : Integrable (fun p => exp (2*u p)) (P.prod B) := by
    simp_rw [e];exact sub.integrable_exp_mul _
  have ec : (∫ p, exp (2*u p) ∂P.prod B) ≤ exp c := by
    simp_rw [e]
    refine (sub.mgf_le (-2*β)).trans_eq ?_
    congr 1
    simp only [σ,NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_pow,NNReal.coe_one,NNReal.coe_ofNat,c]
    ring
  have r := average P B G u um β ub bg c uz ei ec
  change |∫ p, L p.2 - F p.1 p.2 ∂P ⊗ₘ G| ≤ _
  unfold u at r
  rw [integral_const_mul] at r
  rw [abs_of_nonneg (nonneg_of_mul_nonneg_right r.1 hβ)]
  apply le_of_mul_le_mul_left _ hβ
  exact r.2.trans_eq (by unfold c;ring)

end
