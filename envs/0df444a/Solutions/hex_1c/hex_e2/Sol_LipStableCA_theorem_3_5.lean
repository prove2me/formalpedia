-- Prove2me | solution 1 for LipStableCA.theorem_3_5
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:33:04.340018+00:00
-- url     : https://prove2.me/submissions/bbcf0809-fdba-438b-80b8-b201564c2579

import Definitions.hex_75.hex_28.Def_LipStableCA_weightedVCG

open LipStableCA

open ComplementFreeCA.CFRounding
open MeasureTheory

private theorem weight_nn (z : ℝ) : 0 ≤ weightDensity z := by
  unfold weightDensity; split <;> positivity

private theorem density_cap (z : ℝ) : weightDensity z ≤ 15 / 16 := by
  unfold weightDensity
  split
  · next hz =>
      have h : z^2 ≤ 1 := by nlinarith [hz.1,hz.2]
      nlinarith [sq_nonneg z, mul_nonneg (sq_nonneg z) (sub_nonneg.mpr h)]
  · norm_num

private theorem weight_prob : IsProbabilityMeasure weightLaw := by
  let f := fun z : ℝ => (15 : ℝ)/16 * (1 - z^2)^2
  have hf : Continuous f := by unfold f; fun_prop
  have hp : (∫ z in (-1 : ℝ)..1, f z) = 1 := by
    have he : f = fun z : ℝ => (15 : ℝ)/16 * (1 - 2 * z^2 + z^4) := by funext z; unfold f; ring
    rw [he,intervalIntegral.integral_const_mul,intervalIntegral.integral_add,
      intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,integral_pow,integral_pow,
      intervalIntegral.integral_const]
    · norm_num
    all_goals apply Continuous.intervalIntegrable; fun_prop
  have hd : (fun z => ENNReal.ofReal (weightDensity z)) =
      (Set.Icc (-1:ℝ) 1).indicator (fun z => ENNReal.ofReal (f z)) := by
    funext z; simp [weightDensity,f,Set.indicator]; split <;> simp
  constructor
  rw [weightLaw,hd,withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_indicator measurableSet_Icc,← ofReal_integral_eq_lintegral_ofReal hf.integrableOn_Icc
      (Filter.Eventually.of_forall (fun z => by change 0 ≤ f z; unfold f; positivity)),integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),hp,ENNReal.ofReal_one]

local instance wprob : IsProbabilityMeasure weightLaw := weight_prob

local instance wmeasure_prob (n : ℕ) : IsProbabilityMeasure (weightMeasure n) := by
  unfold weightMeasure; infer_instance

private theorem weight_interval {a b : ℝ} (h : a ≤ b) :
    weightLaw.real (Set.Icc a b) ≤ 15/16 * (b-a) := by
  have hle : weightLaw (Set.Icc a b) ≤ ENNReal.ofReal (15/16) * ENNReal.ofReal (b-a) := by
    rw [weightLaw,withDensity_apply _ measurableSet_Icc, ← Real.volume_Icc]
    apply le_trans (lintegral_mono (g := fun _ : ℝ => ENNReal.ofReal (15/16))
      (fun z => ENNReal.ofReal_le_ofReal (density_cap z)))
    simp
  have hh := ENNReal.toReal_mono (by finiteness : ENNReal.ofReal (15/16) * ENNReal.ofReal (b-a) ≠ ⊤) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 15/16),
    ENNReal.toReal_ofReal (sub_nonneg.mpr h)] at hh

private theorem first_spec {α : Type*} (ord : LinearOrder α) (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) : firstMaximizerOn ord s hs f ∈ s ∧
    (∀ b ∈ s, f b ≤ f (firstMaximizerOn ord s hs f)) ∧
    (∀ b ∈ s, (∀ c ∈ s, f c ≤ f b) → ord.le (firstMaximizerOn ord s hs f) b) := by
  classical
  letI := ord
  let D := s.filter fun a => ∀ b ∈ s, f b ≤ f a
  have hd : D.Nonempty := by
    obtain ⟨a,ha,hh⟩ := Finset.exists_max_image s f hs
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,hh⟩⟩
  have hx := Finset.mem_filter.mp (D.min'_mem hd)
  refine ⟨hx.1,hx.2,?_⟩
  intro b hb hh
  exact D.min'_le b (Finset.mem_filter.mpr ⟨hb,hh⟩)

private theorem winner_spec {n m : ℕ} (ord : LinearOrder (Finset (Fin n)))
    (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n)) (τ : ℝ) (z v : Fin n → ℝ) :
    winnerSet ord Q J τ z v ∈ feasibleFamily Q J ∧
    ∀ I ∈ feasibleFamily Q J, weightedValue τ z v I ≤ weightedValue τ z v (winnerSet ord Q J τ z v) := by
  have h := first_spec ord (feasibleFamily Q J) ⟨∅,empty_mem_feasibleFamily Q J⟩ (weightedValue τ z v)
  exact ⟨h.1,h.2.1⟩

private theorem tau_pos {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ < 1) : 0 < tauOf ϵ := by
  have h := Real.log_neg (by linarith : 0 < 1-ϵ) (by linarith)
  unfold tauOf
  linarith

private theorem weighted_guarantee {n m : ℕ} (ord : LinearOrder (Finset (Fin n)))
    (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n)) {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ < 1)
    (z : Fin n → ℝ) (hz : ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1) (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i)
    (I : Finset (Fin n)) (hI : I ∈ feasibleFamily Q J) :
    (1-ϵ) * ∑ i ∈ I, v i ≤ ∑ i ∈ winnerSet ord Q J (tauOf ϵ) z v, v i := by
  let τ := tauOf ϵ
  have ht : 0 < τ := tau_pos h0 h1
  have he : Real.exp τ * (1-ϵ) = Real.exp (-τ) := by
    conv_lhs => rhs; rw [← Real.exp_log (by linarith : 0 < 1-ϵ)]
    rw [← Real.exp_add]
    congr 1
    unfold τ tauOf; ring
  apply le_of_mul_le_mul_left _ (Real.exp_pos τ)
  rw [← mul_assoc,he,Finset.mul_sum,Finset.mul_sum]
  have hw := (winner_spec ord Q J τ z v).2 I hI
  apply le_trans _ (le_trans hw _)
  · apply Finset.sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_right _ (hv i)
    exact Real.exp_le_exp.mpr (by nlinarith [(hz i).1])
  · apply Finset.sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_right _ (hv i)
    exact Real.exp_le_exp.mpr (by nlinarith [(hz i).2])

open MeasureTheory

private theorem measurable_cases {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [Finite A] [MeasurableSingletonClass A] {S : Ω → A} (hs : Measurable S) (f : Ω → A → B)
    (hf : ∀ a, Measurable (fun ω => f ω a)) : Measurable (fun ω => f ω (S ω)) := by
  intro U hU
  have he : (fun ω => f ω (S ω)) ⁻¹' U = ⋃ a, S ⁻¹' {a} ∩ (fun ω => f ω a) ⁻¹' U := by
    ext ω
    simp
  rw [he]
  exact MeasurableSet.iUnion fun a => (hs (measurableSet_singleton a)).inter (hf a hU)

private theorem meas_first {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [Finite A]
    (ord : LinearOrder A) (s : Finset A) (hs : s.Nonempty) (f : Ω → A → ℝ)
    (hf : ∀ a, Measurable fun ω => f ω a) : Measurable fun ω => firstMaximizerOn ord s hs (f ω) := by
  classical
  letI := ord
  let w := fun ω => firstMaximizerOn ord s hs (f ω)
  have hw := fun ω => first_spec ord s hs (f ω)
  apply measurable_to_countable
  intro y
  have he : w ⁻¹' {w y} = ⋂ b : ↥s, {ω | f ω b ≤ f ω (w y)} ∩
      {ω | b.val < w y → f ω b < f ω (w y)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · intro h b
      rw [← h]
      refine ⟨(hw ω).2.1 _ b.property,?_⟩
      intro hb
      by_contra! hge
      exact (not_le.mpr hb) ((hw ω).2.2 _ b.property (fun c hc => ((hw ω).2.1 c hc).trans hge))
    · intro h
      have hle : w ω ≤ w y := (hw ω).2.2 _ (hw y).1 (fun c hc => (h ⟨c,hc⟩).1)
      apply le_antisymm hle
      by_contra! hlt
      exact not_lt_of_ge ((hw ω).2.1 _ (hw y).1) ((h ⟨w ω,(hw ω).1⟩).2 hlt)
  change MeasurableSet (w ⁻¹' {w y})
  rw [he]
  apply MeasurableSet.iInter; intro b
  apply (measurableSet_le (hf b.val) (hf (w y))).inter
  by_cases h : b.val < w y
  · simp only [h,true_implies]
    exact measurableSet_lt (hf b.val) (hf (w y))
  · simp [h]

private theorem measurable_weighted {n : ℕ} (τ : ℝ) (v : Fin n → ℝ) (I : Finset (Fin n)) :
    Measurable (fun z => weightedValue τ z v I) := by
  unfold weightedValue
  fun_prop

private theorem measurable_winner {n m : ℕ} (ord : LinearOrder (Finset (Fin n)))
    (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n)) (τ : ℝ) (v : Fin n → ℝ) :
    Measurable (fun z => winnerSet ord Q J τ z v) :=
  meas_first ord _ _ (fun z => weightedValue τ z v) (measurable_weighted τ v)

private theorem resample {I A : Type} [Fintype I] [DecidableEq I] [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (i : I) :
    MeasurePreserving (fun p : (I → A) × A => Function.update p.1 i p.2)
      ((Measure.pi fun _ : I => μ).prod μ) (Measure.pi fun _ : I => μ) := by
  let f := fun p : (I → A) × A => Function.update p.1 i p.2
  have hf : Measurable f := by
    apply measurable_pi_lambda; intro j
    by_cases h : j = i
    · simp [f,h]; exact measurable_snd
    · simp [f,h]; exact (measurable_pi_apply j).comp measurable_fst
  refine ⟨hf,Eq.symm (Measure.pi_eq ?_)⟩
  intro s hs
  let t := Function.update s i Set.univ
  have he : f ⁻¹' Set.univ.pi s = (Set.univ.pi t) ×ˢ s i := by
    ext p
    change (∀ j ∈ Set.univ, Function.update p.1 i p.2 j ∈ s j) ↔ (∀ j ∈ Set.univ,p.1 j ∈ t j) ∧ p.2 ∈ s i
    constructor
    · intro h
      refine ⟨?_,by simpa using h i (Set.mem_univ _)⟩
      intro j _
      by_cases hj : j = i
      · simp [t,hj]
      · simpa [t,hj] using h j (Set.mem_univ _)
    · rintro ⟨h,h'⟩ j _
      by_cases hj : j = i
      · subst j; simpa using h'
      · simpa [t,hj] using h j (Set.mem_univ _)
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hs), he,Measure.prod_prod,Measure.pi_pi]
  rw [← Finset.prod_erase_mul Finset.univ (fun j => μ (t j)) (Finset.mem_univ i),
      ← Finset.prod_erase_mul Finset.univ (fun j => μ (s j)) (Finset.mem_univ i)]
  have hh : μ (t i) = 1 := by simp [t]
  rw [hh,mul_one]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp [t,(Finset.mem_erase.mp hj).1]

private theorem cond_mass {Ω X A : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace A]
    {μ : Measure Ω} {ν : Measure X} {ρ : Measure A} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω × X → A} (hf : MeasurePreserving f (μ.prod ν) ρ) {E : Set A} (he : MeasurableSet E) :
    Integrable (fun ω => ν.real {x | f (ω,x) ∈ E}) μ ∧
      ρ.real E = ∫ ω, ν.real {x | f (ω,x) ∈ E} ∂μ := by
  let D := f ⁻¹' E
  have hd : MeasurableSet D := hf.measurable he
  have hi := (integrable_const (μ := μ.prod ν) (1:ℝ)).indicator hd
  have hx : (fun ω => ∫ x, D.indicator (fun _ => (1:ℝ)) (ω,x) ∂ν) =
      (fun ω => ν.real {x | f (ω,x) ∈ E}) := by
    funext ω
    exact integral_indicator_one (μ := ν) (measurable_prodMk_left hd)
  refine ⟨hx ▸ hi.integral_prod_left,?_⟩
  rw [← hx, ← integral_prod _ hi, integral_indicator_const _ hd,smul_eq_mul,mul_one,
    measureReal_def,measureReal_def]
  exact congrArg ENNReal.toReal (hf.measure_preimage he.nullMeasurableSet).symm

private theorem unique_max_change {α : Type} (ord : LinearOrder α) (D : Finset α) (hD : D.Nonempty)
    (f g : α → ℝ) (h : firstMaximizerOn ord D hD f ≠ firstMaximizerOn ord D hD g) :
    g (firstMaximizerOn ord D hD f) - f (firstMaximizerOn ord D hD f) <
    g (firstMaximizerOn ord D hD g) - f (firstMaximizerOn ord D hD g) := by
  letI := ord
  by_contra! hn
  obtain ⟨hx,hf,hf'⟩ := first_spec ord D hD f
  obtain ⟨hy,hg,hg'⟩ := first_spec ord D hD g
  have hf0 := hf _ hy
  have hg0 := hg _ hx
  apply h
  apply le_antisymm
  · exact hf' _ hy (fun X hX => by linarith [hf X hX])
  · exact hg' _ hx (fun X hX => by linarith [hg X hX])

private theorem noise_window {τ d a b x : ℝ} (ht : 0 < τ) (ha : 0 < a) (hb : 0 < b)
    (h₁ : Real.exp (τ*x)*a ≤ d) (h₂ : d ≤ Real.exp (τ*x)*b) :
    x ∈ Set.Icc ((Real.log d - Real.log b) / τ) ((Real.log d - Real.log a) / τ) := by
  have hd := (mul_pos (Real.exp_pos _) ha).trans_le h₁
  have hu := Real.log_le_log (mul_pos (Real.exp_pos _) ha) h₁
  have hl := Real.log_le_log hd h₂
  rw [Real.log_mul (Real.exp_pos _).ne' ha.ne',Real.log_exp] at hu
  rw [Real.log_mul (Real.exp_pos _).ne' hb.ne',Real.log_exp] at hl
  exact ⟨(div_le_iff₀ ht).mpr (by linarith),(le_div_iff₀ ht).mpr (by linarith)⟩

private theorem weight_switch {n m : ℕ} (ord : LinearOrder (Finset (Fin n))) (Q : Fin n → Finset (Fin m))
    (J : Finset (Fin n)) {τ : ℝ} (ht : 0 < τ) (v w : Fin n → ℝ) (i : Fin n) (hi : i ∈ J)
    (he : ∀ j, j ≠ i → v j = w j) (hv : 0 < v i) (hw : 0 < w i) (z : Fin n → ℝ) :
    weightLaw.real {x | winnerSet ord Q J τ (Function.update z i x) v ≠
      winnerSet ord Q J τ (Function.update z i x) w} ≤ 15/(16*τ) * (ld (v i) (w i)).toReal := by
  let D := feasibleFamily Q J
  let F := D.filter fun I => i ∈ I
  let G := D.filter fun I => i ∉ I
  let f := fun I : Finset (Fin n) => weightedValue τ z v (I.erase i)
  have hF : F.Nonempty := ⟨{i},by simp [F,D,feasibleFamily,hi]⟩
  have hG : G.Nonempty := ⟨∅,by simp [G,D,feasibleFamily]⟩
  obtain ⟨P,hP,hp⟩ := Finset.exists_max_image F f hF
  obtain ⟨R,hR,hr⟩ := Finset.exists_max_image G f hG
  let d := f R - f P
  let L := (Real.log d - Real.log (max (v i) (w i))) / τ
  let H := (Real.log d - Real.log (min (v i) (w i))) / τ
  have hm : 0 < min (v i) (w i) := lt_min hv hw
  have hM : 0 < max (v i) (w i) := hv.trans_le (le_max_left _ _)
  have hLH : L ≤ H := div_le_div_of_nonneg_right (by
    have h := Real.log_le_log hm (min_le_max : min (v i) (w i) ≤ max (v i) (w i))
    linarith) ht.le
  have hsub : {x | winnerSet ord Q J τ (Function.update z i x) v ≠
      winnerSet ord Q J τ (Function.update z i x) w} ⊆ Set.Icc L H := by
    intro x hx
    let Z := Function.update z i x
    let A := winnerSet ord Q J τ Z v
    let B := winnerSet ord Q J τ Z w
    have hA := winner_spec ord Q J τ Z v
    have hB := winner_spec ord Q J τ Z w
    have hstrict : weightedValue τ Z w A - weightedValue τ Z v A <
        weightedValue τ Z w B - weightedValue τ Z v B :=
      unique_max_change ord D ⟨∅,empty_mem_feasibleFamily Q J⟩ (weightedValue τ Z v) (weightedValue τ Z w) hx
    have hf : ∀ (u : Fin n → ℝ), (∀ j, j ≠ i → v j = u j) → ∀ I,
        weightedValue τ Z u I = f I + if i ∈ I then Real.exp (τ*x) * u i else 0 := by
      intro u hu I
      have h' : weightedValue τ Z u (I.erase i) = f I := by
        apply Finset.sum_congr rfl
        intro j hj
        have hn := (Finset.mem_erase.mp hj).1
        rw [← hu j hn]
        simp [Z,hn]
      rw [← h']
      by_cases h : i ∈ I
      · rw [if_pos h]
        have hsum := Finset.sum_erase_add I (fun j => Real.exp (τ * Z j) * u j) h
        simpa [Z,weightedValue] using hsum.symm
      · simp [h]
    have hv' := hf v (fun _ _ => rfl)
    have hw' := hf w he
    rw [hv',hv',hw',hw'] at hstrict
    have h1 : weightedValue τ Z v R ≤ weightedValue τ Z v A := hA.2 R (Finset.mem_filter.mp hR).1
    have h2 : weightedValue τ Z v P ≤ weightedValue τ Z v A := hA.2 P (Finset.mem_filter.mp hP).1
    have h3 : weightedValue τ Z w R ≤ weightedValue τ Z w B := hB.2 R (Finset.mem_filter.mp hR).1
    have h4 : weightedValue τ Z w P ≤ weightedValue τ Z w B := hB.2 P (Finset.mem_filter.mp hP).1
    simp only [hv',hw',if_pos (Finset.mem_filter.mp hP).2,if_neg (Finset.mem_filter.mp hR).2,add_zero] at h1 h2 h3 h4
    apply noise_window ht hm hM
    all_goals
      unfold d
      have hm1 := mul_le_mul_of_nonneg_left (min_le_left (v i) (w i)) (Real.exp_pos (τ*x)).le
      have hm2 := mul_le_mul_of_nonneg_left (min_le_right (v i) (w i)) (Real.exp_pos (τ*x)).le
      have hM1 := mul_le_mul_of_nonneg_left (le_max_left (v i) (w i)) (Real.exp_pos (τ*x)).le
      have hM2 := mul_le_mul_of_nonneg_left (le_max_right (v i) (w i)) (Real.exp_pos (τ*x)).le
      by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp only [ha,hb,if_true,if_false] at hstrict h1 h2 h3 h4
      · linarith
      · have hpa := hp A (Finset.mem_filter.mpr ⟨hA.1,ha⟩)
        have hrb := hr B (Finset.mem_filter.mpr ⟨hB.1,hb⟩)
        linarith
      · have hra := hr A (Finset.mem_filter.mpr ⟨hA.1,ha⟩)
        have hpb := hp B (Finset.mem_filter.mpr ⟨hB.1,hb⟩)
        linarith
      · linarith
  apply (measureReal_mono hsub).trans
  apply (weight_interval hLH).trans
  simp only [ld,hv.ne',false_and,if_false,hv,hw,and_self,if_true,ENNReal.toReal_ofReal (abs_nonneg _),
    Real.log_div hv.ne' hw.ne']
  unfold H L
  rcases le_total (v i) (w i) with h|h
  · rw [min_eq_left h,max_eq_right h,abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hv h))]
    exact le_of_eq (by field_simp;ring)
  · rw [min_eq_right h,max_eq_left h,abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hw h))]
    exact le_of_eq (by field_simp;ring)

private theorem changes_one {n m : ℕ} (ord : LinearOrder (Finset (Fin n))) (Q : Fin n → Finset (Fin m))
    (J : Finset (Fin n)) {τ : ℝ} (ht : 0 < τ) (v w : Fin n → ℝ) (i : Fin n) (hi : i ∈ J)
    (he : ∀ j, j ≠ i → v j = w j) (hf : ld (v i) (w i) ≠ ⊤) :
    (weightMeasure n).real {z | winnerSet ord Q J τ z v ≠ winnerSet ord Q J τ z w} ≤
      15/(16*τ) * (ld (v i) (w i)).toReal := by
  by_cases h : v i = 0 ∧ w i = 0
  · have hh : v = w := by
      funext j
      by_cases hj : j = i
      · rw [hj,h.1,h.2]
      · exact he _ hj
    rw [hh]
    simp only [ne_eq,not_true_eq_false,Set.setOf_false,measureReal_empty]
    positivity
  have hpos : 0 < v i ∧ 0 < w i := by
    by_contra hn
    simp [ld,h,hn] at hf
  have hm := (measurableSet_eq_fun (measurable_winner ord Q J τ v) (measurable_winner ord Q J τ w)).compl
  obtain ⟨hint,hval⟩ := cond_mass (resample weightLaw i) hm
  apply le_trans (le_of_eq hval)
  apply le_trans (integral_mono hint (integrable_const _) (fun z => weight_switch ord Q J ht v w i hi he hpos.1 hpos.2 z))
  simp

private theorem changes_all {n m : ℕ} (ord : LinearOrder (Finset (Fin n))) (Q : Fin n → Finset (Fin m))
    (J : Finset (Fin n)) {τ : ℝ} (ht : 0 < τ) (v w : Fin n → ℝ) (hf : scalarDist J v w ≠ ⊤) :
    (weightMeasure n).real {z | winnerSet ord Q J τ z v ≠ winnerSet ord Q J τ z w} ≤
      15/(16*τ) * (scalarDist J v w).toReal := by
  let u := fun (A : Finset (Fin n)) (j : Fin n) => if j ∈ A then w j else v j
  let W := fun t z => winnerSet ord Q J τ z t
  let μ := weightMeasure n
  have hfin : ∀ i ∈ J, ld (v i) (w i) ≠ ⊤ := fun i hi => ne_top_of_le_ne_top hf
    (Finset.single_le_sum (f := fun j => ld (v j) (w j)) (fun _ _ => bot_le) hi)
  have ha : ∀ A ⊆ J, μ.real {z | W v z ≠ W (u A) z} ≤ 15/(16*τ) * ∑ i ∈ A, (ld (v i) (w i)).toReal := by
    intro A
    induction A using Finset.induction_on with
    | empty => intro _; simp [u]
    | @insert i A hi ih =>
      intro hA
      have hiJ := hA (Finset.mem_insert_self _ _)
      have hd : ld (u A i) (u (insert i A) i) = ld (v i) (w i) := by simp [u,hi]
      have hs := changes_one ord Q J ht (u A) (u (insert i A)) i hiJ (by intro j hj; simp [u,hj])
        (by rw [hd]; exact hfin _ hiJ)
      rw [hd] at hs
      have hsub : {z | W v z ≠ W (u (insert i A)) z} ⊆
          {z | W v z ≠ W (u A) z} ∪ {z | W (u A) z ≠ W (u (insert i A)) z} := by
        intro z hz
        by_cases he : W v z = W (u A) z
        · exact Or.inr fun h => hz (he.trans h)
        · exact Or.inl he
      rw [Finset.sum_insert hi,add_comm,mul_add]
      exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
        (add_le_add (ih ((Finset.subset_insert _ _).trans hA)) hs))
  have eq : W (u J) = W w := by
    funext z
    by_contra hne
    have h := unique_max_change ord (feasibleFamily Q J) ⟨∅,empty_mem_feasibleFamily Q J⟩
      (weightedValue τ z (u J)) (weightedValue τ z w) hne
    have hc : ∀ I ∈ feasibleFamily Q J, weightedValue τ z (u J) I = weightedValue τ z w I := by
      intro I hI
      apply Finset.sum_congr rfl; intro j hj
      simp [u, Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1 hj]
    have h₁ := hc _ (winner_spec ord Q J τ z (u J)).1
    have h₂ := hc _ (winner_spec ord Q J τ z w).1
    change weightedValue τ z w (W (u J) z) - weightedValue τ z (u J) (W (u J) z) <
      weightedValue τ z w (W w z) - weightedValue τ z (u J) (W w z) at h
    unfold W at h
    linarith
  have hall := ha J (Finset.Subset.refl J)
  rw [eq] at hall
  rw [scalarDist, ENNReal.toReal_sum hfin]
  exact hall

private theorem scalar_cap {n m : ℕ} (ord : LinearOrder (Finset (Fin n))) (Q : Fin n → Finset (Fin m))
    (J : Finset (Fin n)) (τ : ℝ) (z v : Fin n → ℝ) :
    ∑ i, ((scalarAlloc ord Q J τ z v).1 i).card ≤ (J.biUnion Q).card := by
  classical
  let W := winnerSet ord Q J τ z v
  let A := fun i => if i ∈ W then Q i else ∅
  have hw := Finset.mem_filter.mp (winner_spec ord Q J τ z v).1
  have ha : IsAllocation A := by
    intro i j h
    by_cases hi : i ∈ W <;> by_cases hj : j ∈ W
    · simp only [A,if_pos hi,if_pos hj]
      exact hw.2 _ hi _ hj h
    all_goals simp [A,hi,hj]
  have he : toAlloc A = ⟨A,ha⟩ := by
    change (if h : IsAllocation A then (⟨A,h⟩ : Alloc n m) else Alloc.empty n m) = _
    exact dif_pos ha
  change (∑ i, ((toAlloc A).1 i).card) ≤ _
  rw [he]
  change ∑ i, (A i).card ≤ _
  rw [← Finset.card_biUnion (show Set.PairwiseDisjoint (Finset.univ : Finset (Fin n)) A from fun i _ j _ => ha i j)]
  apply Finset.card_le_card
  intro j hj
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hj
  by_cases h : i ∈ W
  · exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_powerset.mp hw.1 h,by simpa [A,h] using hi⟩
  · simp [A,h] at hi

private theorem costs_nonneg {n m : ℕ} (p q : Alloc n m → ℝ) :
    BddBelow {c | ∃ γ, IsCoupling p q γ ∧ c = couplingCost γ} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨γ,hγ,rfl⟩
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hγ.1 x) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _)

private theorem pushed_integral {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype A] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (g : Ω → A) (hg : Measurable g) (f : A → ℝ) :
    (∫ ω, f (g ω) ∂μ) = ∑ a, μ.real {ω | g ω = a} * f a := by
  rw [← integral_map hg.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro a _
  rw [smul_eq_mul,measureReal_def,Measure.map_apply hg (measurableSet_singleton _)]
  rfl

private theorem joint_cost {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m : ℕ} (A B : Ω → Alloc n m) (ha : Measurable A) (hb : Measurable B) :
    emd (fun S => μ.real {ω | A ω = S}) (fun T => μ.real {ω | B ω = T}) ≤
      ∫ ω, l1Dist (A ω) (B ω) ∂μ := by
  let g := fun ω => (A ω,B ω)
  have hg : Measurable g := ha.prodMk hb
  let γ := fun x => μ.real {ω | g ω = x}
  have hc : IsCoupling (fun S => μ.real {ω | A ω = S}) (fun T => μ.real {ω | B ω = T}) γ := by
    refine ⟨fun _ => measureReal_nonneg,?_,?_⟩
    · intro S
      have h := pushed_integral (μ := μ) g hg (fun x => if x.1 = S then 1 else 0)
      rw [Fintype.sum_prod_type] at h
      have h' := integral_indicator_one (μ := μ) (ha (measurableSet_singleton S))
      simp only [← Finset.sum_mul] at h
      simp [mul_ite] at h
      exact (h'.symm.trans h).symm
    · intro T
      have h := pushed_integral (μ := μ) g hg (fun x => if x.2 = T then 1 else 0)
      rw [Fintype.sum_prod_type,Finset.sum_comm] at h
      have h' := integral_indicator_one (μ := μ) (hb (measurableSet_singleton T))
      simp only [← Finset.sum_mul] at h
      simp [mul_ite] at h
      exact (h'.symm.trans h).symm
  apply csInf_le (costs_nonneg _ _)
  exact ⟨γ,hc,pushed_integral g hg (fun x => l1Dist x.1 x.2)⟩

private theorem cost_cap {n m : ℕ} (S T : Alloc n m) {r : ℕ}
    (hs : (∑ i, (S.1 i).card) ≤ r) (ht : (∑ i, (T.1 i).card) ≤ r) : l1Dist S T ≤ 2 * r := by
  have h : ∀ A : Alloc n m, (∑ i, ∑ j, incidence A i j) = ((∑ i, (A.1 i).card : ℕ) : ℝ) := by
    intro A
    simp [incidence]
  have hle : l1Dist S T ≤ ∑ i, ∑ j, (incidence S i j + incidence T i j) := by
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    unfold incidence; split_ifs <;> norm_num
  simp only [Finset.sum_add_distrib,h] at hle
  linarith [Nat.cast_le (α := ℝ) |>.mpr hs, Nat.cast_le (α := ℝ) |>.mpr ht]

private theorem lemma_3_3 {n m : ℕ} (ord : LinearOrder (Finset (Fin n))) (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n))
    {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ < 1) :
    (∀ v : Fin n → ℝ, Measurable fun z : Fin n → ℝ => scalarAlloc ord Q J (tauOf ϵ) z v) ∧
    (∀ v w : Fin n → ℝ, (∀ h, 0 ≤ v h) → (∀ h, 0 ≤ w h) → scalarDist J v w ≠ ⊤ →
      emd (scalarLaw ord Q J ϵ v) (scalarLaw ord Q J ϵ w) ≤
        15 * ((J.biUnion Q).card : ℝ) / (8 * tauOf ϵ) * (scalarDist J v w).toReal) ∧
    15 * ((J.biUnion Q).card : ℝ) / (8 * tauOf ϵ) ≤ 15 * (m : ℝ) / (8 * tauOf ϵ) ∧
    15 * (m : ℝ) / (8 * tauOf ϵ) ≤ 15 / (4 * ϵ) * (m : ℝ) := by
  let τ := tauOf ϵ
  have ht : 0 < τ := tau_pos h0 h1
  have hm : ∀ v, Measurable (fun z => scalarAlloc ord Q J τ z v) := by
    intro v
    let f := fun I : Finset (Fin n) => toAlloc (fun i => if i ∈ I then Q i else ∅)
    exact (measurable_of_finite f).comp (measurable_winner ord Q J τ v)
  refine ⟨hm, ?_, ?_, ?_⟩
  · intro v w _ _ hf
    let A := fun z => scalarAlloc ord Q J τ z v
    let B := fun z => scalarAlloc ord Q J τ z w
    let μ := weightMeasure n
    let r := (J.biUnion Q).card
    let E := {z | winnerSet ord Q J τ z v ≠ winnerSet ord Q J τ z w}
    have he : MeasurableSet E := (measurableSet_eq_fun (measurable_winner ord Q J τ v)
      (measurable_winner ord Q J τ w)).compl
    have hi : Integrable (fun z => l1Dist (A z) (B z)) μ :=
      (integrable_map_measure (measurable_of_finite (fun p : Alloc n m × Alloc n m => l1Dist p.1 p.2)).aestronglyMeasurable
        ((hm v).prodMk (hm w)).aemeasurable).mp Integrable.of_finite
    apply le_trans (joint_cost (μ := μ) A B (hm v) (hm w))
    calc
      _ ≤ ∫ z, E.indicator (fun _ => (2:ℝ)*r) z ∂μ := by
        apply integral_mono hi ((integrable_const _).indicator he)
        intro z
        by_cases h : z ∈ E
        · rw [Set.indicator_of_mem h]
          exact cost_cap _ _ (scalar_cap ord Q J τ z v) (scalar_cap ord Q J τ z w)
        · have heq : winnerSet ord Q J τ z v = winnerSet ord Q J τ z w := not_ne_iff.mp h
          have hab : A z = B z := by simp only [A,B,scalarAlloc,heq]
          simp [Set.indicator_of_notMem h,hab,l1Dist]
      _ ≤ _ := by
        rw [integral_indicator_const _ he,smul_eq_mul]
        apply le_trans (mul_le_mul_of_nonneg_right (changes_all ord Q J ht v w hf) (by positivity : 0 ≤ (2:ℝ)*r))
        unfold τ r
        exact le_of_eq (by ring)
  · have hcap := (Finset.card_le_univ (J.biUnion Q)).trans_eq (Fintype.card_fin m)
    apply div_le_div_of_nonneg_right _ (mul_nonneg (by norm_num) ht.le)
    gcongr
  · have hl := Real.log_le_sub_one_of_pos (sub_pos.mpr h1)
    have hh : ϵ / 2 ≤ τ := by unfold τ tauOf; linarith
    change 15 * (m : ℝ) / (8 * τ) ≤ _
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) m)]

private theorem feasible_erase {n m : ℕ} {Q : Fin n → Finset (Fin m)} {J I : Finset (Fin n)}
    (hI : I ∈ feasibleFamily Q J) (i : Fin n) : I.erase i ∈ feasibleFamily Q J := by
  classical
  obtain ⟨hsub,hd⟩ := Finset.mem_filter.mp hI
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans
    (Finset.mem_powerset.mp hsub)), fun a ha b hb => hd a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)⟩

private noncomputable def noBid {n m : ℕ} (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n))
    (τ : ℝ) (z v : Fin n → ℝ) (i : Fin n) :=
  ((feasibleFamily Q J).filter fun I => i ∉ I).sup'
    ⟨∅, Finset.mem_filter.mpr ⟨empty_mem_feasibleFamily Q J, by simp⟩⟩ (weightedValue τ z v)

private theorem scal_identity {n m : ℕ} (ord : LinearOrder (Finset (Fin n)))
    (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n)) (τ : ℝ) (z v w : Fin n → ℝ) (i : Fin n)
    (he : ∀ j, j ≠ i → w j = v j) :
    Real.exp (τ*z i) * ((if i ∈ winnerSet ord Q J τ z w then v i else 0) - scalarPay ord Q J τ z w i) =
      weightedValue τ z v (winnerSet ord Q J τ z w) - noBid Q J τ z v i := by
  have hx : ∀ I : Finset (Fin n), i ∉ I → weightedValue τ z w I = weightedValue τ z v I := by
    intro I hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [he j (by rintro rfl; contradiction)]
  have hnb : noBid Q J τ z w i = noBid Q J τ z v i := by
    unfold noBid
    apply Finset.sup'_congr _ rfl
    exact fun I hI => hx _ (Finset.mem_filter.mp hI).2
  let I := winnerSet ord Q J τ z w
  have hw := winner_spec ord Q J τ z w
  by_cases hi : i ∈ I
  · have hu : weightedValue τ z v I = Real.exp (τ*z i)*v i + weightedValue τ z v (I.erase i) :=
      (Finset.add_sum_erase I (fun j => Real.exp (τ*z j) * v j) hi).symm
    change Real.exp (τ*z i) * ((if i ∈ I then v i else 0) - _) = weightedValue τ z v I - _
    rw [if_pos hi, scalarPay, if_pos hi]
    change _ * (v i - _ * (noBid Q J τ z w i - weightedValue τ z w (I.erase i))) = _
    rw [hnb,hx _ (Finset.notMem_erase _ _),hu,mul_sub,← mul_assoc,mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
    ring
  · have ho : noBid Q J τ z w i = weightedValue τ z w I := by
      apply le_antisymm
      · apply Finset.sup'_le
        exact fun J hJ => hw.2 J (Finset.mem_filter.mp hJ).1
      · exact Finset.le_sup' (f := weightedValue τ z w) (Finset.mem_filter.mpr ⟨hw.1,hi⟩)
    rw [scalarPay,if_neg hi,if_neg hi,← hnb,ho,hx I hi]
    simp [I]

private theorem lemma_3_2 {n m : ℕ} (ord : LinearOrder (Finset (Fin n))) (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n))
    {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ < 1) (z : Fin n → ℝ) :
    ScalarTruthful (fun v => winnerSet ord Q J (tauOf ϵ) z v) (fun v => scalarPay ord Q J (tauOf ϵ) z v) ∧
    ∀ v : Fin n → ℝ, (∀ h, 0 ≤ v h) → ∀ i,
      0 ≤ (if i ∈ winnerSet ord Q J (tauOf ϵ) z v then v i else 0) - scalarPay ord Q J (tauOf ϵ) z v i ∧
        0 ≤ scalarPay ord Q J (tauOf ϵ) z v i := by
  let τ := tauOf ϵ
  constructor
  · intro i v x _ _
    apply le_of_mul_le_mul_left _ (Real.exp_pos (τ*z i))
    rw [scal_identity ord Q J τ z v (Function.update v i x) i (by intro j hj; simp [hj]),
      scal_identity ord Q J τ z v v i (fun _ _ => rfl)]
    apply sub_le_sub
    · exact (winner_spec ord Q J τ z v).2 _ (winner_spec ord Q J τ z (Function.update v i x)).1
    · exact le_rfl
  · intro v _ i
    have hw := winner_spec ord Q J τ z v
    constructor
    · apply nonneg_of_mul_nonneg_right _ (Real.exp_pos (τ*z i))
      rw [scal_identity ord Q J τ z v v i (fun _ _ => rfl)]
      apply sub_nonneg.mpr
      apply Finset.sup'_le
      exact fun I hI => hw.2 _ (Finset.mem_filter.mp hI).1
    · unfold scalarPay
      split
      · apply mul_nonneg (by positivity)
        apply sub_nonneg.mpr
        exact Finset.le_sup' (f := weightedValue τ z v) (Finset.mem_filter.mpr
          ⟨feasible_erase hw.1 i, Finset.notMem_erase _ _⟩)
      · exact le_rfl

theorem solution {n m : ℕ} (ord : LinearOrder (Finset (Fin n))) (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n))
    {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ < 1) :
    (∀ z : Fin n → ℝ, ScalarTruthful (fun v => winnerSet ord Q J (tauOf ϵ) z v)
        (fun v => scalarPay ord Q J (tauOf ϵ) z v)) ∧
    (∀ (z v : Fin n → ℝ), (∀ h, 0 ≤ v h) → ∀ i,
      0 ≤ (if i ∈ winnerSet ord Q J (tauOf ϵ) z v then v i else 0) - scalarPay ord Q J (tauOf ϵ) z v i) ∧
    (∀ z : Fin n → ℝ, (∀ i, z i ∈ Set.Icc (-1 : ℝ) 1) → ∀ v : Fin n → ℝ, (∀ h, 0 ≤ v h) →
      ∀ I ∈ feasibleFamily Q J, (1 - ϵ) * ∑ i ∈ I, v i ≤ ∑ i ∈ winnerSet ord Q J (tauOf ϵ) z v, v i) ∧
    (∀ v w : Fin n → ℝ, (∀ h, 0 ≤ v h) → (∀ h, 0 ≤ w h) → scalarDist J v w ≠ ⊤ →
      emd (scalarLaw ord Q J ϵ v) (scalarLaw ord Q J ϵ w) ≤
        15 / 4 * ((m : ℝ) / ϵ) * (scalarDist J v w).toReal) := by
  refine ⟨fun z => (lemma_3_2 ord Q J h0 h1 z).1,
    fun z v hv i => ((lemma_3_2 ord Q J h0 h1 z).2 v hv i).1,
    weighted_guarantee ord Q J h0 h1,?_⟩
  intro v w hv hw hf
  obtain ⟨_,hl,hc,hd⟩ := lemma_3_3 ord Q J h0 h1
  apply (hl _ _ hv hw hf).trans
  apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
  apply (hc.trans hd).trans
  exact le_of_eq (by ring)
