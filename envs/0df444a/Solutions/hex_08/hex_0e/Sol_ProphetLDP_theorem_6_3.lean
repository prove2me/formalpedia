-- Prove2me | solution 1 for ProphetLDP.theorem_6_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:43:41.728484+00:00
-- url     : https://prove2.me/submissions/07bc065b-ba9a-4f90-971f-3271b78a1517

import Theorems.hex_5b.hex_5e.Thm_ProphetLDP_private_prophet_bound
import Theorems.hex_6e.hex_59.Thm_ProphetLDP_ratio_one_agent
import Theorems.hex_38.hex_2f.Thm_ProphetLDP_theorem_4_4
import Definitions.hex_2e.hex_86.Def_ProphetLDP_L
import Definitions.hex_fa.hex_b4.Def_ProphetLDP_twoPoint
open MeasureTheory ProbabilityTheory Filter Topology ProphetLDP
open scoped NNReal ENNReal
private lemma markovR (ε : ℝ) (F : Measure ℝ≥0) (w : ℝ≥0∞) : IsMarkovKernel (R ε F w) := by
  have hb (p : ℝ≥0∞) (hp : p ≤ 1) : IsProbabilityMeasure (bern p) := by
    constructor
    simp [bern, add_tsub_cancel_of_le hp]
  unfold R
  split
  · unfold rr
    have h (x : ℝ) (hx : x ≤ 1+Real.exp ε) :
        IsProbabilityMeasure (bern (ENNReal.ofReal (x/(1+Real.exp ε)))) :=
      hb _ (by simpa using ENNReal.ofReal_le_ofReal ((div_le_one (by positivity : 0 < 1 + Real.exp ε)).mpr hx))
    haveI := h (Real.exp ε) (by linarith)
    haveI := h 1 (by linarith [Real.exp_pos ε])
    infer_instance
  · split <;> infer_instance

private lemma step_pay (ε : ℝ) (F : Measure ℝ≥0) (hF : IsValueLaw F) (w : ℝ≥0∞) :
    (∫⁻ x, ∫⁻ b : Bool, if b then (x : ℝ≥0∞) else w ∂(R ε F w x) ∂F) =
    max (max (mean F) w) (∫⁻ x, phi ε x w ∂F) := by
  haveI : IsProbabilityMeasure F := hF.1
  unfold R
  split
  next h =>
    rw [max_eq_right h]
    apply lintegral_congr
    intro x
    have he := Real.exp_pos ε
    let p := Real.exp ε / (1 + Real.exp ε)
    let q := 1 / (1 + Real.exp ε)
    have hp : 0 ≤ p := by dsimp [p]; positivity
    have hq : 0 ≤ q := by dsimp [q]; positivity
    have hpq : p + q = 1 := by dsimp [p,q]; field_simp; ring
    have hsum : ENNReal.ofReal p + ENNReal.ofReal q = 1 := by rw [← ENNReal.ofReal_add hp hq, hpq]; simp
    have hc₁ : 1 - ENNReal.ofReal p = ENNReal.ofReal q := by rw [← hsum, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
    have hc₂ : 1 - ENNReal.ofReal q = ENNReal.ofReal p := by rw [← hsum, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
    simp only [p,q,one_div] at hc₁ hc₂
    unfold rr phi
    simp only [Kernel.piecewise_apply, Set.mem_setOf_eq]
    by_cases h : w ≤ (x : ℝ≥0∞)
    · simp [h, Kernel.const_apply, bern, lintegral_add_measure, lintegral_smul_measure,
        smul_eq_mul, hc₁]
    · have hx := le_of_not_ge h
      simp [h, hx, Kernel.const_apply, bern, lintegral_add_measure, lintegral_smul_measure,
        smul_eq_mul, hc₂, add_comm]
  next h =>
    split
    next h' =>
      have h1 := (le_max_left _ _).trans h'.le
      have h2 := (le_max_right _ _).trans h'.le
      rw [max_eq_left h1, max_eq_left h2]
      simp [Kernel.const_apply, mean]
    next h' =>
      push_neg at h h'
      have hm : mean F ≤ w := by grind
      have hφ : (∫⁻ x, phi ε x w ∂F) ≤ w := by grind
      simp [Kernel.const_apply, max_eq_right hm, max_eq_left hφ]

private lemma privacy (ε : ℝ) (he : 0 ≤ ε) (F : Measure ℝ≥0) (w : ℝ≥0∞) : IsLDP ε (R ε F w) := by
  have he1 := Real.one_le_exp_iff.mpr he
  let E := ENNReal.ofReal (Real.exp ε)
  let p := ENNReal.ofReal (Real.exp ε / (1+Real.exp ε))
  let q := ENNReal.ofReal (1 / (1+Real.exp ε))
  have hE : 1 ≤ E := by simpa [E] using ENNReal.ofReal_le_ofReal he1
  have he0 := Real.exp_pos ε
  have hp : p=E*q := by
    dsimp [p,E,q]; rw [← ENNReal.ofReal_mul he0.le]; congr 1; ring
  have hsum : p+q=1 := by
    dsimp [p,q]; rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [← ENNReal.ofReal_one]; congr 1; field_simp; ring
  have hqp : q ≤ p := by rw [hp]; simpa using mul_le_mul_left hE q
  have hlow : 1-p=q := by rw [← hsum,ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
  have hhigh : 1-q=p := by rw [← hsum,ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  refine ⟨markovR _ _ _, fun x y S hS => ?_⟩
  have same (z : ℝ≥0∞) : z ≤ E*z := by simpa using mul_le_mul_left hE z
  unfold R
  split
  · unfold rr
    simp only [Kernel.piecewise_apply,Set.mem_setOf_eq]
    change (if _ then Kernel.const ℝ≥0 (bern p) x else Kernel.const ℝ≥0 (bern q) x) S ≤
      E*(if _ then Kernel.const ℝ≥0 (bern p) y else Kernel.const ℝ≥0 (bern q) y) S
    have hb (a b : ℝ≥0∞) (h1 : a ≤ E*b) (h2 : 1-a ≤ E*(1-b)) :
        bern a S ≤ E*bern b S := by
      simp only [bern,Measure.add_apply,Measure.smul_apply,smul_eq_mul,mul_add,←mul_assoc]
      exact add_le_add (mul_le_mul_left h1 _) (mul_le_mul_left h2 _)
    split <;> split
    · exact same _
    · exact hb p q hp.le (by rw [hlow,hhigh]; exact hqp.trans (same _))
    · exact hb q p (hqp.trans (same _)) (by rw [hlow,hhigh,hp])
    · exact same _
  · split <;> exact same _
private lemma phi_bound (ε : ℝ) (x w : ℝ≥0∞) : phi ε x w ≤ x+w := by
  have he := Real.exp_pos ε
  have h (a : ℝ) (ha : a ≤ 1 + Real.exp ε) :
      ENNReal.ofReal (a/(1+Real.exp ε)) ≤ 1 := by
    simpa using ENNReal.ofReal_le_ofReal ((div_le_one (by linarith : 0 < 1 + Real.exp ε)).2 ha)
  calc
    phi ε x w ≤ 1 * max x w + 1 * min x w :=
      add_le_add (mul_le_mul_left (h (Real.exp ε) (by linarith)) _) (mul_le_mul_left (h 1 (by linarith)) _)
    _ = x+w := by rcases le_total x w with h|h <;> simp [h, add_comm]


private lemma int_input (F : Measure ℝ≥0) (hF : IsValueLaw F) : Integrable (fun x : ℝ≥0 => (x:ℝ)) F := by
  refine ⟨(by fun_prop : Measurable fun x : ℝ≥0 => (x:ℝ)).aestronglyMeasurable,?_⟩
  simpa [HasFiniteIntegral, Real.enorm_eq_ofReal_abs] using hF.2.lt_top

private lemma int_Xpair {Ω : Type*} [MeasurableSpace Ω] (F : Measure ℝ≥0) (hF : IsValueLaw F)
    (Q : Kernel ℝ≥0 Ω) [IsMarkovKernel Q] :
    Integrable (fun z : ℝ≥0 × Ω => (z.1:ℝ)) (F ⊗ₘ Q) := by
  haveI : IsProbabilityMeasure F := hF.1
  have h : MeasurePreserving Prod.fst (F ⊗ₘ Q) F := ⟨measurable_fst,Measure.fst_compProd _ _⟩
  exact h.integrable_comp_of_integrable (int_input F hF)


private lemma bit_reward (F : Measure ℝ≥0) (hF : IsValueLaw F) (Q : Kernel ℝ≥0 Bool) [IsMarkovKernel Q] :
    (∫⁻ x, ∫⁻ b : Bool, if b then (x : ℝ≥0∞) else 1 ∂Q x ∂F) ≤
      ∫⁻ z, max 1 (ENNReal.ofReal (posteriorMean F Q z)) ∂(F ⊗ₘ Q) := by
  classical
  haveI : IsProbabilityMeasure F := hF.1
  let μ := F ⊗ₘ Q
  let m := MeasurableSpace.comap (Prod.snd : ℝ≥0 × Bool → Bool) inferInstance
  letI : MeasurableSpace (ℝ≥0 × Bool) := Prod.instMeasurableSpace
  let B := {z : ℝ≥0 × Bool | z.2 = true}
  have hB : MeasurableSet[m] B := ⟨{true},measurableSet_singleton _,rfl⟩
  have hm : m ≤ Prod.instMeasurableSpace := measurable_snd.comap_le
  have h0 : 0 ≤ᵐ[μ] (fun z : ℝ≥0 × Bool => (z.1:ℝ)) := ae_of_all _ fun z => z.1.2
  let Y := posteriorMean F Q
  have hY : Integrable Y μ := integrable_condExp
  have hY0 : 0 ≤ᵐ[μ] Y := condExp_nonneg h0
  have he : (∫⁻ z in B, (z.1 : ℝ≥0∞) ∂μ) = ∫⁻ z in B, ENNReal.ofReal (Y z) ∂μ := by
    have hx := ofReal_integral_eq_lintegral_ofReal (int_Xpair F hF Q).integrableOn (ae_restrict_of_ae h0 (s := B))
    have hy := ofReal_integral_eq_lintegral_ofReal (hY.integrableOn (s := B)) (ae_restrict_of_ae hY0)
    rw [← hy]
    erw [setIntegral_condExp hm (int_Xpair F hF Q) hB]
    simpa using hx.symm
  let g (z : ℝ≥0 × Bool) := if z.2 then (z.1:ℝ≥0∞) else 1
  have hg : Measurable g := Measurable.ite (hm _ hB) (measurable_coe_nnreal_ennreal.comp measurable_fst) measurable_const
  change (∫⁻ x, ∫⁻ b, g (x,b) ∂Q x ∂F) ≤ _
  rw [← Measure.lintegral_compProd hg]
  change (∫⁻ z, B.piecewise (fun z => (z.1 : ℝ≥0∞)) (fun _ => 1) z ∂μ) ≤ _
  rw [lintegral_piecewise (hm _ hB), he, ← lintegral_piecewise (hm _ hB)]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ B <;> simp [Set.piecewise,hz,Y]

private noncomputable def spike (q : ℝ) := twoPoint q ((1/q).toNNReal)
private lemma spike_valid {q : ℝ} (hq : q ∈ Set.Ioo 0 1) : IsValueLaw (spike q) := by
  constructor
  · constructor
    simp [spike,twoPoint,← ENNReal.ofReal_add hq.1.le (sub_nonneg.mpr hq.2.le)]
  · simp [spike,twoPoint,lintegral_add_measure,lintegral_smul_measure,smul_eq_mul,ENNReal.mul_ne_top]

private lemma spike_mean {q : ℝ} (hq : q ∈ Set.Ioo 0 1) : mean (spike q) = 1 := by
  have h : ENNReal.ofReal q * ENNReal.ofReal (1/q) = 1 := by
    rw [← ENNReal.ofReal_mul hq.1.le, mul_one_div_cancel hq.1.ne', ENNReal.ofReal_one]
  simp only [mean,spike,twoPoint,lintegral_add_measure,lintegral_smul_measure,smul_eq_mul,lintegral_dirac,ENNReal.coe_zero,mul_zero,add_zero]
  exact h

private lemma spike_phi (ε q : ℝ) (hq : q ∈ Set.Ioo 0 1) :
    let p := Real.exp ε/(1+Real.exp ε)
    (∫⁻ x, phi ε x 1 ∂spike q) = ENNReal.ofReal (2*p-(2*p-1)*q) := by
  let p := Real.exp ε/(1+Real.exp ε)
  let s := 1/(1+Real.exp ε)
  have he := Real.exp_pos ε
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hsub : 0 ≤ 1-q := sub_nonneg.mpr hq.2.le
  have hq0 := hq.1
  have ha : 1 ≤ 1/q := (le_div_iff₀ hq.1).mpr (by linarith [hq.2])
  have ha' : (1:ℝ≥0∞) ≤ ↑(1/q).toNNReal := by simpa [ENNReal.ofReal] using ENNReal.ofReal_le_ofReal ha
  have hps : p+s=1 := by dsimp [p,s]; field_simp; ring
  have eq : q*(p*(1/q)+s)+(1-q)*p = 2*p-(2*p-1)*q := by
    field_simp
    nlinarith [congrArg (fun x => x*q) hps]
  have h := congrArg ENNReal.ofReal eq
  erw [ENNReal.ofReal_add (mul_nonneg hq.1.le (add_nonneg (mul_nonneg hp (by positivity)) hs)) (mul_nonneg hsub hp),
    ENNReal.ofReal_mul hq.1.le, ENNReal.ofReal_mul hsub,ENNReal.ofReal_add (mul_nonneg hp (by positivity)) hs,
    ENNReal.ofReal_mul hp] at h
  simp only [spike,twoPoint,lintegral_add_measure,lintegral_smul_measure,smul_eq_mul,lintegral_dirac,
    phi,max_eq_left ha',min_eq_right ha',ENNReal.coe_zero,max_eq_right (show (0:ℝ≥0∞) ≤ 1 by simp),
    min_eq_left (show (0:ℝ≥0∞) ≤ 1 by simp),mul_one,mul_zero,add_zero]
  convert! h using 1

private noncomputable def family (n : ℕ) (q : ℝ) (i : Fin n) : Measure ℝ≥0 :=
  if i.val+1=n then spike q else Measure.dirac 1

private lemma fam_valid (n : ℕ) (q : ℝ) (hq : q ∈ Set.Ioo 0 1) : InClass (family n q) := by
  intro i
  unfold family
  split
  · exact spike_valid hq
  · exact ⟨inferInstance, by simp⟩

private lemma online (n : ℕ) (q ε : ℝ) (he : 0 ≤ ε) (hq : q ∈ Set.Ioo 0 1) (i : ℕ) (hi : i < n) :
    Wseq ε (family n q) i = 1 := by
  rw [Wseq,dif_pos hi]
  by_cases hlast : i+1=n
  · have ht : Wseq ε (family n q) (i+1) = 0 := by rw [Wseq,dif_neg (by omega)]
    rw [ht]
    simp only [family,hlast,if_true,spike_mean hq]
    have hbound : (∫⁻ x, phi ε x 0 ∂spike q) ≤ mean (spike q) :=
      lintegral_mono fun x => by simpa using phi_bound ε x 0
    simp [max_eq_left (show (∫⁻ x, phi ε x 0 ∂spike q) ≤ 1 by simpa [spike_mean hq] using hbound)]
  · rw [online n q ε he hq (i+1) (by omega)]
    have he0 := Real.exp_pos ε
    have h : ENNReal.ofReal (Real.exp ε/(1+Real.exp ε))+ENNReal.ofReal (1/(1+Real.exp ε)) = 1 := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_one]; congr 1; field_simp; ring
    simp only [family,hlast,if_false,mean,lintegral_dirac,ENNReal.coe_one,phi,max_self,min_self,mul_one,h]
termination_by n-i

private lemma post_dirac (Q : Kernel ℝ≥0 Bool) [IsMarkovKernel Q] :
    posteriorMean (Measure.dirac 1) Q =ᵐ[(Measure.dirac 1) ⊗ₘ Q] fun _ => (1 : ℝ) := by
  have ha : ∀ᵐ z ∂((Measure.dirac (1 : ℝ≥0)) ⊗ₘ Q), z.1 = 1 :=
    Measure.ae_compProd_of_ae_fst (μ := Measure.dirac (1:ℝ≥0)) (p := fun x => x = 1) Q (measurableSet_singleton _) (by simp)
  have h : (fun z : ℝ≥0 × Bool => (z.1:ℝ)) =ᵐ[(Measure.dirac 1) ⊗ₘ Q] fun _ => 1 := by
    filter_upwards [ha] with z hz
    simp [hz]
  exact (condExp_congr_ae h).trans (Filter.EventuallyEq.of_eq (condExp_const measurable_snd.comap_le _))

private lemma fam_prophet (k : ℕ) (ε q : ℝ) (he : 0 ≤ ε) (hq : q ∈ Set.Ioo 0 1) :
    let p := Real.exp ε/(1+Real.exp ε)
    ENNReal.ofReal (2*p-(2*p-1)*q) ≤ Lε ε (family (k+2) q) := by
  let F := family (k+2) q
  let j : Fin (k+2) := Fin.last (k+1)
  let Q := fun i : Fin (k+2) => R ε (F i) 1
  let μ := fun i => F i ⊗ₘ Q i
  have hf := fam_valid (k+2) q hq
  haveI (i : Fin (k+2)) : IsProbabilityMeasure (F i) := (hf i).1
  haveI (i : Fin (k+2)) : IsMarkovKernel (Q i) := markovR _ _ _
  have hj : F j = spike q := by simp [F,j,family]
  have h0 : F 0 = Measure.dirac 1 := by simp [F,family]
  have hAE : posteriorMean (F 0) (Q 0) =ᵐ[μ 0] fun _ => 1 := by
    change _ =ᵐ[(F 0) ⊗ₘ Q 0] _
    generalize hQ : Q 0 = K
    haveI : IsMarkovKernel K := hQ ▸ inferInstanceAs (IsMarkovKernel (Q 0))
    rw [h0]; exact post_dirac K
  have heval := (measurePreserving_eval μ 0).quasiMeasurePreserving.ae_eq_comp hAE
  have hm : Measurable (posteriorMean (F j) (Q j)) :=
    stronglyMeasurable_condExp.measurable.mono measurable_snd.comap_le le_rfl
  have hfeas : L F Q ≤ Lε ε F := le_iSup_of_le Bool (le_iSup_of_le _ (le_iSup_of_le Q
    (le_iSup_of_le (fun i => privacy ε he (F i) 1) le_rfl)))
  apply le_trans _ hfeas
  calc
    _ = ∫⁻ x, phi ε x 1 ∂F j := by rw [hj,spike_phi ε q hq]
    _ ≤ ∫⁻ x, ∫⁻ b : Bool, if b then (x:ℝ≥0∞) else 1 ∂Q j x ∂F j := by
      rw [show Q j = R ε (F j) 1 from rfl,step_pay ε (F j) (hf j) 1]; exact le_max_right _ _
    _ ≤ ∫⁻ z, max 1 (ENNReal.ofReal (posteriorMean (F j) (Q j) z)) ∂μ j := bit_reward _ (hf j) _
    _ = ∫⁻ ω, max 1 (ENNReal.ofReal (posteriorMean (F j) (Q j) (ω j))) ∂Measure.pi μ :=
      ((measurePreserving_eval μ j).lintegral_comp (measurable_const.max (ENNReal.measurable_ofReal.comp hm))).symm
    _ ≤ L F Q := by
      apply lintegral_mono_ae
      filter_upwards [heval] with ω hω
      change posteriorMean (F 0) (Q 0) (ω 0) = 1 at hω
      apply max_le _ (le_iSup (fun i => ENNReal.ofReal (posteriorMean (F i) (Q i) (ω i))) j)
      simpa [hω] using (le_iSup (fun i => ENNReal.ofReal (posteriorMean (F i) (Q i) (ω i))) 0)

private lemma sharp (ε : ℝ) (he : 0 ≤ ε) (n : ℕ) (hn : 2 ≤ n) :
    ratioInf n (W ε) (Lε ε) ≤ ENNReal.ofReal ((1+Real.exp (-ε))/2) := by
  let k := n-2
  have hn' : n=k+2 := by dsimp [k]; omega
  let p := Real.exp ε/(1+Real.exp ε)
  have hE := Real.one_le_exp_iff.mpr he
  have he0 := Real.exp_pos ε
  have hp : 1/2 ≤ p := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hd : 0 < 2*p := by linarith
  have heq : 1/(2*p) = (1+Real.exp (-ε))/2 := by dsimp [p]; rw [Real.exp_neg]; field_simp; ring
  rw [← heq,ENNReal.ofReal_div_of_pos hd,ENNReal.ofReal_one]
  have hlim : Tendsto (fun q : ℝ => ENNReal.ofReal (2*p-(2*p-1)*q)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (2*p))) := by
    have hc : Continuous (fun q : ℝ => ENNReal.ofReal (2*p-(2*p-1)*q)) := ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa [ContinuousWithinAt] using (hc.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (ENNReal.Tendsto.const_div hlim (by simp))
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with q hq0 hq1
  have hq : q ∈ Set.Ioo (0:ℝ) 1 := ⟨hq0,hq1⟩
  have hL : ENNReal.ofReal (2*p-(2*p-1)*q) ≤ Lε ε (family n q) := hn' ▸ fam_prophet k ε q he hq
  have hpos : 0 < ENNReal.ofReal (2*p-(2*p-1)*q) := ENNReal.ofReal_pos.mpr (by
    nlinarith [mul_nonneg (show 0 ≤ 2*p-1 by linarith) (sub_nonneg.mpr hq.2.le)])
  have hw := (theorem_4_4 ε he _ (fam_valid n q hq)).2.2.2.trans (online n q ε he hq 0 (by omega))
  refine iInf_le_of_le (family n q) (iInf_le_of_le (fam_valid n q hq) (iInf_le_of_le (hpos.trans_le hL).ne' ?_))
  rw [hw]
  exact ENNReal.div_le_div_left hL _
private lemma finite_seq {n : ℕ} (ε : ℝ) (F : Fin n → Measure ℝ≥0) (hF : InClass F) (j : ℕ) :
    Wseq ε F j ≠ ∞ := by
  by_cases hj : j < n
  · let i : Fin n := ⟨j,hj⟩
    let w := Wseq ε F (j+1)
    have hw := finite_seq ε F hF (j+1)
    haveI : IsProbabilityMeasure (F i) := (hF i).1
    have hb : (∫⁻ x, phi ε x w ∂F i) ≤ mean (F i) + w := by
      calc
        _ ≤ ∫⁻ x : ℝ≥0, (x : ℝ≥0∞)+w ∂F i := lintegral_mono fun x => phi_bound ε x w
        _ = _ := by simp [lintegral_add_left measurable_coe_nnreal_ennreal, mean]
    rw [Wseq,dif_pos hj]
    exact (max_lt (max_lt (hF i).2.lt_top hw.lt_top) (hb.trans_lt (ENNReal.add_lt_top.mpr ⟨(hF i).2.lt_top,hw.lt_top⟩))).ne
  · simp [Wseq,hj]
termination_by n-j


theorem solution (ε : ℝ) (he : 0 ≤ ε) :
    (∀ n : ℕ, 2 ≤ n → ratioInf n (W ε) (Lε ε) = ENNReal.ofReal ((1 + Real.exp (-ε)) / 2)) ∧
      ratioInf 1 (W ε) (Lε ε) = 1 := by
  refine ⟨fun n hn => le_antisymm (sharp ε he n hn) ?_, ratio_one_agent ε he⟩
  refine le_iInf fun F => le_iInf fun hF => le_iInf fun hL => ?_
  have hlim : W ε F ≠ ∞ := (theorem_4_4 ε he _ hF).2.2.2 ▸ finite_seq ε F hF 0
  apply (ENNReal.le_div_iff_mul_le (.inl hL) (.inr hlim)).2
  apply (mul_le_mul_right (private_prophet_bound ε he F hF) _).trans
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hp := Real.exp_pos ε
  have h : (1+Real.exp (-ε))/2*(2*(Real.exp ε/(1+Real.exp ε))) = 1 := by
    rw [Real.exp_neg]; field_simp; ring
  rw [h,ENNReal.ofReal_one,one_mul]
