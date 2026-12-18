-- Prove2me | solution 1 for SFTvsICL.theorem_d_4
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:46:13.716179+00:00
-- url     : https://prove2.me/submissions/322467ee-3660-4cd4-929f-e519adbc318e

import Mathlib
import Theorems.hex_df.hex_fe.Thm_SFTvsICL_proposition_d_3

open SFTvsICL Set MeasureTheory ProbabilityTheory
open scoped NNReal

open scoped ENNReal
noncomputable section

private def sd (t : UserType) (j H : ℝ) := Real.sqrt (2 * t.sigt ^ 2 * t.d * j / H)
private def idm (t : UserType) (i H : ℝ) :=
  max 0 (Real.sqrt (2 * t.sigt ^ 2 * t.r * i / H) - 2 * t.sigt ^ 2 * i / t.zeta)
private def demand (i j : ℝ) (x : Action) := rates i j x.1 * (x.2 : ℝ)
private def opt (t : UserType) (i j H : ℝ) (x : Action) :=
  ∀ y : Action, cost42 t i j x.1 H x.2 ≤ cost42 t i j y.1 H y.2

private lemma zpos {t : UserType} (ht : IsFeasibleType t) : 0 < t.zeta := by
  obtain ⟨_, _, _, _, _, _, hp, htau⟩ := ht
  unfold UserType.zeta
  positivity

private lemma dorder {t : UserType} {i j H : ℝ} (ht : IsFeasibleType t) (hi : 0 < i)
    (hj : i < j) (hH : 0 < H) : idm t i H < sd t j H := by
  have hz := zpos ht
  obtain ⟨hd, hr, hrd, _, hs, _⟩ := ht
  have hj' := hi.trans hj
  unfold idm sd
  refine max_lt (by positivity) (lt_of_le_of_lt (sub_le_self _ (by positivity)) ?_)
  exact Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right
    (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (mul_le_mul_of_nonneg_left hrd (by positivity)) hj hi.le (by positivity)) hH)

private lemma scaled (a R H : ℝ) (hR : 0 < R) (hH : 0 < H) :
    R * Real.sqrt (a / (R * H)) = Real.sqrt (a * R / H) := by
  rw [← Real.sqrt_sq hR.le, ← Real.sqrt_mul (sq_nonneg R)]
  congr 1
  rw [Real.sqrt_sq hR.le]
  field_simp

private lemma optimalDemand {t : UserType} {i j H : ℝ} (ht : IsFeasibleType t) (hi : 0 < i)
    (hj : i < j) (hH : 0 < H) {x : Action} (hx : opt t i j H x) :
    (demand i j x = sd t j H ∧ Phi t i j .SFT H ≤ Phi t i j .ICL H) ∨
    (demand i j x = idm t i H ∧ Phi t i j .ICL H ≤ Phi t i j .SFT H) := by
  have hj' := hi.trans hj
  obtain ⟨hs, hi', _⟩ := proposition_d_3 t ht i j hi hj' H hH
  have ho : IsOptN t i j x.1 H x.2 := fun n => hx (x.1, n)
  have he (a : Alg) : Phi t i j x.1 H ≤ Phi t i j a H :=
    le_iInf fun n => (iInf_le _ x.2).trans (hx (a,n))
  rcases x with ⟨a,n⟩
  cases a
  · refine Or.inr ⟨?_, he _⟩
    change i * (n : ℝ) = _
    rw [(hi' n).mp ho, mul_max_of_nonneg _ _ hi.le, mul_zero, mul_sub, scaled _ _ _ hi hH,
      mul_div_assoc', mul_comm i]
    rfl
  · refine Or.inl ⟨?_, he _⟩
    change j * (n : ℝ) = _
    rw [(hs n).mp ho, scaled _ _ _ hj' hH]
    rfl


private def ds (t : UserType) := 2*Real.sqrt (2*t.sigt^2*t.d)
private def di (t : UserType) := 2*Real.sqrt (2*t.sigt^2*t.r)
private def kk (t : UserType) := Real.sqrt (t.r*t.zeta^2/(2*t.sigt^2))
private def cc (t : UserType) := 2*t.sigt^2/t.zeta
private def penalty (t : UserType) (x : ℝ) := cc t * (max 0 (kk t - x))^2
private def ci (t : UserType) (x : ℝ) := (t.d-t.r)*t.tau + t.r*t.zeta - penalty t x
private def gap (t : UserType) (i j H : ℝ) := ds t * Real.sqrt j * Real.sqrt H - ci t (Real.sqrt i * Real.sqrt H)

private lemma constants {t : UserType} (ht : IsFeasibleType t) :
    0 < ds t ∧ 0 ≤ di t ∧ di t ≤ ds t ∧ 0 < cc t ∧ 0 ≤ kk t ∧
    cc t * kk t ^ 2 = t.r*t.zeta ∧ 2*cc t * kk t = di t := by
  have hz := zpos ht
  obtain ⟨hd,hr,hrd,_,hs,_⟩ := ht
  unfold ds di cc kk
  refine ⟨by positivity, by positivity, mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hrd (by positivity))) (by positivity),
    by positivity, by positivity, ?_, ?_⟩
  · rw [Real.sq_sqrt (by positivity)]
    field_simp
  · rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, mul_pow 2 (Real.sqrt _),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp

private lemma ci_bound {t : UserType} (ht : IsFeasibleType t) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    ci t y - ci t x ≤ di t * (y-x) := by
  obtain ⟨_,_,_,hc,hk,_,he⟩ := constants ht
  unfold ci penalty
  rw [← he]
  have hu : max 0 (kk t - x) ≤ kk t := max_le hk (by linarith)
  have hv : max 0 (kk t - y) ≤ kk t := max_le hk (by linarith)
  have hu' := le_max_left (0:ℝ) (kk t-x)
  have hv' := le_max_left (0:ℝ) (kk t-y)
  have hdiff : max 0 (kk t-x) - max 0 (kk t-y) ≤ y-x := by
    rw [sub_le_iff_le_add]
    exact max_le (by linarith) (by linarith [le_max_right (0:ℝ) (kk t-y)])
  have hprod := mul_le_mul hdiff (add_le_add hu hv) (add_nonneg hu' hv') (sub_nonneg.mpr h)
  linear_combination cc t * hprod

private lemma gap_strict {t : UserType} (ht : IsFeasibleType t) {i j : ℝ}
    (hi : 0 < i) (hj : i < j) : StrictMonoOn (gap t i j) (Ici 0) := by
  obtain ⟨hd,_,hr,_⟩ := constants ht
  intro x hx y _ hxy
  have hxy' := Real.sqrt_lt_sqrt (show 0 ≤ x from hx) hxy
  have h := ci_bound ht (by positivity : 0 ≤ Real.sqrt i * Real.sqrt x)
    (mul_le_mul_of_nonneg_left hxy'.le (Real.sqrt_nonneg i))
  have h' := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hr (Real.sqrt_lt_sqrt hi.le hj) (Real.sqrt_nonneg i) hd
  unfold gap
  linear_combination h + mul_lt_mul_of_pos_right h' (sub_pos.mpr hxy')

private lemma gap_phi {t : UserType} (ht : IsFeasibleType t) {i j H : ℝ}
    (hi : 0 < i) (hj : 0 < j) (hH : 0 < H) : psi t i j H = (gap t i j H : EReal) := by
  obtain ⟨_,_,hS,hI⟩ := proposition_d_3 t ht i j hi hj H hH
  obtain ⟨_,_,_,hc,hk,hk2,he⟩ := constants ht
  have hd := ht.1
  have hr := ht.2.1
  have hs := ht.2.2.2.2.1
  rw [psi,hS,hI,← EReal.coe_sub,EReal.coe_eq_coe_iff]
  unfold gap
  have hs' : 2*Real.sqrt (2*t.sigt^2*t.d*j*H) = ds t * Real.sqrt j * Real.sqrt H := by
    unfold ds
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    ring
  have hi' : 2*Real.sqrt (2*t.r*t.sigt^2*i*H) = di t * (Real.sqrt i * Real.sqrt H) := by
    unfold di
    rw [mul_right_comm 2 t.r (t.sigt^2), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    ring
  rw [hs', hi']
  have hcut : t.r*t.zeta^2/(2*t.sigt^2) ≤ i*H ↔ kk t ≤ Real.sqrt i * Real.sqrt H := by
    unfold kk
    rw [← Real.sqrt_mul hi.le, Real.sqrt_le_sqrt_iff (by positivity)]
  unfold ci penalty
  split_ifs with h
  · rw [max_eq_left (sub_nonpos.mpr (hcut.mp h))]
    ring
  · rw [max_eq_right (sub_nonneg.mpr (lt_of_not_ge (mt hcut.mpr h)).le), ← he]
    have he' : (Real.sqrt i * Real.sqrt H)^2 = i*H := by rw [mul_pow, Real.sq_sqrt hi.le,Real.sq_sqrt hH.le]
    change _ - (_ + (_ - i * cc t * H)) = _
    linear_combination -hk2 - cc t * he'

private lemma costSigns {t : UserType} (ht : IsFeasibleType t) {i j H : ℝ}
    (hi : 0 < i) (hj : 0 < j) (hH : 0 < H) :
    (Phi t i j .SFT H ≤ Phi t i j .ICL H ↔ gap t i j H ≤ 0) ∧
    (Phi t i j .ICL H ≤ Phi t i j .SFT H ↔ 0 ≤ gap t i j H) := by
  have h := gap_phi ht hi hj hH
  obtain ⟨_,_,hS,hI⟩ := proposition_d_3 t ht i j hi hj H hH
  rw [psi,hS,hI,← EReal.coe_sub,EReal.coe_eq_coe_iff] at h
  rw [hS,hI,EReal.coe_le_coe_iff,EReal.coe_le_coe_iff,← h]
  exact ⟨sub_nonpos.symm, sub_nonneg.symm⟩

private lemma sd_anti {t : UserType} (ht : IsFeasibleType t) {j : ℝ} (hj : 0 < j) :
    AntitoneOn (sd t j) (Ioi 0) := by
  have hd := ht.1
  intro x hx y _ hxy
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) hx hxy)

private lemma idm_anti {t : UserType} (ht : IsFeasibleType t) {i : ℝ} (hi : 0 < i) :
    AntitoneOn (idm t i) (Ioi 0) := by
  have hr := ht.2.1
  intro x hx y _ hxy
  exact max_le_max le_rfl (sub_le_sub (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_left (by positivity) hx hxy)) le_rfl)

private lemma actionExists {t : UserType} (ht : IsFeasibleType t) {i j H : ℝ}
    (hi : 0 < i) (hj : 0 < j) (hH : 0 < H) (a : Alg)
    (ha : ∀ b, Phi t i j a H ≤ Phi t i j b H) :
    ∃ x, opt t i j H x ∧ demand i j x = (match a with | .SFT => sd t j H | .ICL => idm t i H) := by
  obtain ⟨hS,hI,_⟩ := proposition_d_3 t ht i j hi hj H hH
  have make (n : ℝ≥0) (hn : IsOptN t i j a H n) : opt t i j H (a,n) :=
    fun y => (le_iInf hn).trans ((ha y.1).trans (iInf_le _ y.2))
  cases a
  · refine ⟨(.ICL,⟨_,le_max_left _ _⟩), make _ ((hI _).mpr rfl), ?_⟩
    change i * max 0 (Real.sqrt (2*t.sigt^2*t.r/(i*H)) - 2*t.sigt^2/t.zeta) = idm t i H
    rw [mul_max_of_nonneg _ _ hi.le, mul_zero, mul_sub, scaled _ _ _ hi hH, mul_div_assoc', mul_comm i]
    rfl
  · refine ⟨(.SFT,⟨_,Real.sqrt_nonneg _⟩), make _ ((hS _).mpr rfl), ?_⟩
    exact scaled _ _ _ hj hH

private def avg (q a b : ℝ) := q*a+(1-q)*b
private def lottery {α : Type} [MeasurableSpace α] (q : ℝ) (a b : α) :=
  ENNReal.ofReal q • Measure.dirac a + ENNReal.ofReal (1-q) • Measure.dirac b

private lemma avg_nn {q a b : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ avg q a b :=
  add_nonneg (mul_nonneg hq.1 ha) (mul_nonneg (sub_nonneg.mpr hq.2) hb)

private lemma lottery_mass {α : Type} [MeasurableSpace α] (a b : α) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    IsProbabilityMeasure (lottery q a b) := by
  constructor
  simp only [lottery,Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_add hq.1 (sub_nonneg.mpr hq.2),add_sub_cancel,ENNReal.ofReal_one]

private lemma lottery_ae {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    {q : ℝ} {a b : α} {P : α → Prop} (ha : P a) (hb : P b) : ∀ᵐ x ∂lottery q a b, P x := by
  rw [lottery,ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure (by rw [ae_dirac_eq, Filter.eventually_pure]; exact ha) _,
    Measure.ae_smul_measure (by rw [ae_dirac_eq, Filter.eventually_pure]; exact hb) _⟩

private lemma lottery_int {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) {a b : α} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (f : α → ℝ≥0∞) (ha : f a = ENNReal.ofReal u) (hb : f b = ENNReal.ofReal v) :
    (∫⁻ x, f x ∂lottery q a b) = ENNReal.ofReal (avg q u v) := by
  have hq' := sub_nonneg.mpr hq.2
  simp only [lottery,lintegral_add_measure,lintegral_smul_measure,lintegral_dirac,smul_eq_mul,ha,hb,
    avg,ENNReal.ofReal_add (mul_nonneg hq.1 hu) (mul_nonneg hq' hv), ENNReal.ofReal_mul hq.1,
    ENNReal.ofReal_mul hq']

private lemma dnn {i j : ℝ} (hi : 0 < i) (hj : i < j) (x : Action) : 0 ≤ demand i j x := by
  have hr : 0 < rates i j x.1 := by cases x.1; exact hi; exact hi.trans hj
  exact mul_nonneg hr.le x.2.2

private lemma opt_anti {t : UserType} (ht : IsFeasibleType t) {i j A B : ℝ}
    (hi : 0 < i) (hj : i < j) (hA : 0 < A) (hab : A < B)
    {x y : Action} (hx : opt t i j A x) (hy : opt t i j B y) : demand i j y ≤ demand i j x := by
  have hB := hA.trans hab
  have hs := sd_anti ht (hi.trans hj) hA hB hab.le
  have hI := idm_anti ht hi hA hB hab.le
  rcases optimalDemand ht hi hj hA hx with ⟨e,f⟩|⟨e,f⟩ <;>
    rcases optimalDemand ht hi hj hB hy with ⟨g,h⟩|⟨g,h⟩ <;> rw [e,g]
  · exact hs
  · exact hI.trans (dorder ht hi hj hA).le
  · exact False.elim ((gap_strict ht hi hj hA.le hB.le hab).not_ge
      (((costSigns ht hi (hi.trans hj) hB).1.mp h).trans ((costSigns ht hi (hi.trans hj) hA).2.mp f)))
  · exact hI

private def possible (t u : UserType) (q i j H v : ℝ) :=
  ∃ x y, opt t i j H x ∧ opt u i j H y ∧ avg q (demand i j x) (demand i j y) = v

private lemma realize {t u : UserType} {q i j H p a b : ℝ} (hq : q ∈ Icc (0:ℝ) 1)
    (hi : 0 < i) (hj : i < j) (ha : possible t u q i j H a) (hb : possible t u q i j H b)
    (hl : a^2+p ≤ H) (hr : H ≤ b^2+p) : ∃ π R, (twoGame t u q i j p).IsEquilibrium π R := by
  obtain ⟨x,y,hx,hy,rfl⟩ := ha
  obtain ⟨z,w,hz,hw,rfl⟩ := hb
  have hpH : 0 ≤ H-p := by linarith [sq_nonneg (avg q (demand i j x) (demand i j y))]
  let R : ℝ≥0 := ⟨Real.sqrt (H-p),Real.sqrt_nonneg _⟩
  have hh : p+(R:ℝ)^2 = H := by change p+Real.sqrt (H-p)^2 = H; rw [Real.sq_sqrt hpH]; ring
  let F := fun c => avg c (avg q (demand i j x) (demand i j y)) (avg q (demand i j z) (demand i j w))
  have hc : Continuous F := by unfold F avg; fun_prop
  have hv : (R:ℝ) ∈ Icc (F 1) (F 0) := by
    simp only [F,avg,one_mul,sub_self,zero_mul,add_zero,sub_zero,zero_add,mem_Icc]
    constructor
    · exact (sq_le_sq₀ (avg_nn hq (dnn hi hj x) (dnn hi hj y)) (show 0 ≤ (R:ℝ) from R.2)).mp (by linarith)
    · exact (sq_le_sq₀ (show 0 ≤ (R:ℝ) from R.2) (avg_nn hq (dnn hi hj z) (dnn hi hj w))).mp (by linarith)
  obtain ⟨c,hc',he⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn hv
  let μ : Fin 2 → Measure Action := ![lottery c x z, lottery c y w]
  let π : Kernel (Fin 2) Action := ⟨μ,measurable_of_countable _⟩
  refine ⟨π,R,⟨?_⟩,?_,?_⟩
  · intro k
    fin_cases k
    · exact lottery_mass x z hc'
    · exact lottery_mass y w hc'
  · have br (k : Fin 2) (a : Action) (h : opt (![t,u] k) i j H a) :
        a ∈ (twoGame t u q i j p).BR k R := by
      refine ⟨mem_univ _,fun b _ => ?_⟩
      change cost42 (![t,u] k) i j a.1 (p+(R:ℝ)^2) a.2 ≤ cost42 (![t,u] k) i j b.1 (p+(R:ℝ)^2) b.2
      rw [hh]
      exact h b
    change ∀ᵐ k ∂lottery q (0:Fin 2) 1, ∀ᵐ a ∂μ k, a ∈ (twoGame t u q i j p).BR k R
    apply lottery_ae
    · change ∀ᵐ a ∂lottery c x z, a ∈ (twoGame t u q i j p).BR 0 R
      exact lottery_ae (br 0 x hx) (br 0 z hz)
    · change ∀ᵐ a ∂lottery c y w, a ∈ (twoGame t u q i j p).BR 1 R
      exact lottery_ae (br 1 y hy) (br 1 w hw)
  · let f := fun a => ENNReal.ofReal (demand i j a)
    change (∫⁻ k, ∫⁻ a, f a ∂μ k ∂lottery q (0:Fin 2) 1) = (R:ℝ≥0∞)
    have h (a b : Action) := lottery_int (a:=a) (b:=b) hc' (dnn hi hj a) (dnn hi hj b) f rfl rfl
    have hm := lottery_int (a:=(0:Fin 2)) (b:=1) hq (avg_nn hc' (dnn hi hj x) (dnn hi hj z))
      (avg_nn hc' (dnn hi hj y) (dnn hi hj w)) (fun k => ∫⁻ a, f a ∂μ k) (h x z) (h y w)
    rw [hm,← ENNReal.ofReal_coe_nnreal (p:=R)]
    congr 1
    rw [← he]
    unfold F avg
    ring

private lemma equilibrium_bounds {t u : UserType} (ht : IsFeasibleType t) (hu : IsFeasibleType u)
    {q i j p H v : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (hi : 0 < i) (hj : i < j) (hp : 0 < p)
    (hH : 0 < H) (hv : possible t u q i j H v) {π : Kernel (Fin 2) Action} {R : ℝ≥0}
    (he : (twoGame t u q i j p).IsEquilibrium π R) :
    (p+(R:ℝ)^2 < H → v ≤ (R:ℝ)) ∧ (H < p+(R:ℝ)^2 → (R:ℝ) ≤ v) := by
  obtain ⟨x,y,hx,hy,rfl⟩ := hv
  obtain ⟨hπ,ho,hr⟩ := he
  let μ := lottery q (0:Fin 2) 1
  let X : Fin 2 → Action := ![x,y]
  let f := fun a => ENNReal.ofReal (demand i j a)
  have he' : (∫⁻ k, f (X k) ∂μ) = ENNReal.ofReal (avg q (demand i j x) (demand i j y)) :=
    lottery_int hq (dnn hi hj x) (dnn hi hj y) _ rfl rfl
  have hx' (k : Fin 2) : opt (![t,u] k) i j H (X k) := by fin_cases k; exact hx; exact hy
  have ht' (k : Fin 2) : IsFeasibleType (![t,u] k) := by fin_cases k; exact ht; exact hu
  have hc (k : Fin 2) : (∫⁻ _ : Action, f (X k) ∂π k) = f (X k) := by simp [lintegral_const]
  change (∫⁻ k, ∫⁻ a, f a ∂π k ∂μ) = (R:ℝ≥0∞) at hr
  change ∀ᵐ k ∂μ, ∀ᵐ a ∂π k, a ∈ (twoGame t u q i j p).BR k R at ho
  have hn : 0 < p+(R:ℝ)^2 := by positivity
  constructor
  · intro h
    rw [← ENNReal.ofReal_le_ofReal_iff (show 0 ≤ (R:ℝ) from R.2), ENNReal.ofReal_coe_nnreal, ← hr, ← he']
    refine lintegral_mono_ae (ho.mono fun k hk => ?_)
    rw [← hc k]
    exact lintegral_mono_ae (hk.mono fun a ha => ENNReal.ofReal_le_ofReal
      (opt_anti (ht' k) hi hj hn h (x:=a) (fun b => ha.2 b (mem_univ _)) (hx' k)))
  · intro h
    rw [← ENNReal.ofReal_le_ofReal_iff (avg_nn hq (dnn hi hj x) (dnn hi hj y)),
      ENNReal.ofReal_coe_nnreal, ← hr, ← he']
    refine lintegral_mono_ae (ho.mono fun k hk => ?_)
    rw [← hc k]
    exact lintegral_mono_ae (hk.mono fun a ha => ENNReal.ofReal_le_ofReal
      (opt_anti (ht' k) hi hj hH h (y:=a) (hx' k) (fun b => ha.2 b (mem_univ _))))

private lemma pinned {t u : UserType} (ht : IsFeasibleType t) (hu : IsFeasibleType u)
    {q i j p H a b : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (hi : 0 < i) (hj : i < j) (hp : 0 < p)
    (ha : possible t u q i j H a) (hb : possible t u q i j H b)
    (hl : a^2+p ≤ H) (hr : H ≤ b^2+p) : EqHIs (twoGame t u q i j p) p H := by
  have hH : 0 < H := by nlinarith [sq_nonneg a]
  refine ⟨realize hq hi hj ha hb hl hr, fun π R he => ?_⟩
  rcases lt_trichotomy (p+(R:ℝ)^2) H with h|h|h
  · have h' := (equilibrium_bounds ht hu hq hi hj hp hH hb he).1 h
    have hn : 0 ≤ b := by obtain ⟨x,y,_,_,rfl⟩ := hb; exact avg_nn hq (dnn hi hj x) (dnn hi hj y)
    linarith [(sq_le_sq₀ hn (show 0 ≤ (R:ℝ) from R.2)).mpr h']
  · exact h
  · have h' := (equilibrium_bounds ht hu hq hi hj hp hH ha he).2 h
    nlinarith [show 0 ≤ (R:ℝ) from R.2]

private def curve (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ioi 0) ∧ (∀ H, 0 ≤ f H) ∧ AntitoneOn f (Ioi 0)

private lemma avg_curve {f g : ℝ → ℝ} {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1)
    (hf : curve f) (hg : curve g) : curve (fun H => avg q (f H) (g H)) := by
  exact ⟨(continuousOn_const.mul hf.1).add (continuousOn_const.mul hg.1),
    fun H => avg_nn hq (hf.2.1 H) (hg.2.1 H), fun _ hx _ hy h => add_le_add
      (mul_le_mul_of_nonneg_left (hf.2.2 hx hy h) hq.1)
      (mul_le_mul_of_nonneg_left (hg.2.2 hx hy h) (sub_nonneg.mpr hq.2))⟩

private lemma root_sq {f : ℝ → ℝ} {p : ℝ} (hp : 0 < p) (hf : curve f) :
    ∃ H, IsUniqueRootSq f p H ∧ ∀ z, 0 < z →
      (f z ^ 2 + p < z → H < z) ∧ (z < f z ^ 2 + p → z < H) := by
  let U := f p ^ 2 + p
  have hu : p ≤ U := le_add_of_nonneg_left (sq_nonneg _)
  let F := fun x => x - (f x ^ 2 + p)
  have hmono : StrictMonoOn F (Ioi 0) := by
    intro x hx y hy hxy
    have h := (sq_le_sq₀ (hf.2.1 y) (hf.2.1 x)).mpr (hf.2.2 hx hy hxy.le)
    unfold F
    linarith
  have hc : ContinuousOn F (Icc p U) :=
    (continuousOn_id.sub ((hf.1.pow 2).add continuousOn_const)).mono (fun z hz => hp.trans_le hz.1)
  have h0 : F p ≤ 0 := sub_nonpos.mpr hu
  have h1 : 0 ≤ F U := sub_nonneg.mpr (add_le_add_left
    ((sq_le_sq₀ (hf.2.1 _) (hf.2.1 _)).mpr (hf.2.2 hp (hp.trans_le hu) hu)) _)
  obtain ⟨H,hH,he⟩ := intermediate_value_Icc hu hc (show (0:ℝ) ∈ Icc _ _ from ⟨h0,h1⟩)
  have hv := hp.trans_le hH.1
  refine ⟨H,⟨hv,sub_eq_zero.mp he,fun z hz hz' => hmono.injOn hz hv ((sub_eq_zero.mpr hz').trans he.symm)⟩,?_⟩
  intro z hz
  exact ⟨fun h => (hmono.lt_iff_lt hv hz).mp (he.trans_lt (sub_pos.mpr h)),
    fun h => (hmono.lt_iff_lt hz hv).mp ((sub_neg.mpr h).trans_eq he.symm)⟩

private lemma choices {t : UserType} (ht : IsFeasibleType t) {i j Hs : ℝ}
    (hi : 0 < i) (hj : i < j) (hs : IsSepRoot t i j Hs) :
    (∀ H, 0 < H → H ≤ Hs → ∃ x, opt t i j H x ∧ demand i j x = sd t j H) ∧
    (∀ H, 0 < H → Hs ≤ H → ∃ x, opt t i j H x ∧ demand i j x = idm t i H) := by
  have hj' := hi.trans hj
  obtain ⟨hhs,he⟩ := hs
  rw [gap_phi ht hi hj' hhs,EReal.coe_eq_zero] at he
  constructor
  · intro H hH hl
    apply actionExists ht hi hj' hH .SFT
    intro b
    cases b
    · exact (costSigns ht hi hj' hH).1.mpr (((gap_strict ht hi hj).monotoneOn hH.le hhs.le hl).trans_eq he)
    · exact le_rfl
  · intro H hH hl
    apply actionExists ht hi hj' hH .ICL
    intro b
    cases b
    · exact le_rfl
    · exact (costSigns ht hi hj' hH).2.mpr (he.ge.trans ((gap_strict ht hi hj).monotoneOn hhs.le hH.le hl))

private lemma pair {t u : UserType} {i j H a b : ℝ} (q : ℝ)
    (ha : ∃ x, opt t i j H x ∧ demand i j x = a) (hb : ∃ y, opt u i j H y ∧ demand i j y = b) :
    possible t u q i j H (avg q a b) := by
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨y,hy,rfl⟩ := hb
  exact ⟨x,y,hx,hy,rfl⟩

theorem solution (t1 t2 : UserType) (ht1 : IsFeasibleType t1) (ht2 : IsFeasibleType t2)
    (q RI RS p : ℝ) (hq : 0 < q) (hq1 : q < 1) (hRI : 0 < RI) (hRS : RI < RS) (hp : 0 < p)
    (Hs1 Hs2 : ℝ) (h1 : IsSepRoot t1 RI RS Hs1) (h2 : IsSepRoot t2 RI RS Hs2) :
    let G := twoGame t1 t2 q RI RS p
    let e := eFun t1 t2 q RS
    let f := fFun t1 t2 q RI RS
    let g := gFun t1 t2 q RI
    (Hs2 < Hs1 →
      (e Hs2 ^ 2 + p < Hs2 → ∃ H0, IsUniqueRootSq e p H0 ∧ EqHIs G p H0) ∧
      (f Hs2 ^ 2 + p ≤ Hs2 ∧ Hs2 ≤ e Hs2 ^ 2 + p → EqHIs G p Hs2) ∧
      (Hs2 < f Hs2 ^ 2 + p ∧ f Hs1 ^ 2 + p < Hs1 → ∃ H0, IsUniqueRootSq f p H0 ∧ EqHIs G p H0) ∧
      (g Hs1 ^ 2 + p ≤ Hs1 ∧ Hs1 ≤ f Hs1 ^ 2 + p → EqHIs G p Hs1) ∧
      (Hs1 < g Hs1 ^ 2 + p → ∃ H0, IsUniqueRootSq g p H0 ∧ EqHIs G p H0)) ∧
    (Hs2 = Hs1 →
      (e Hs2 ^ 2 + p < Hs2 → ∃ H0, IsUniqueRootSq e p H0 ∧ EqHIs G p H0) ∧
      (g Hs2 ^ 2 + p ≤ Hs2 ∧ Hs2 ≤ e Hs2 ^ 2 + p → EqHIs G p Hs2) ∧
      (Hs2 < g Hs2 ^ 2 + p → ∃ H0, IsUniqueRootSq g p H0 ∧ EqHIs G p H0)) := by
  let G := twoGame t1 t2 q RI RS p
  let e := eFun t1 t2 q RS
  let f := fFun t1 t2 q RI RS
  let g := gFun t1 t2 q RI
  have hq' : q ∈ Icc (0:ℝ) 1 := ⟨hq.le,hq1.le⟩
  have hRS' := hRI.trans hRS
  have hs (t : UserType) (ht : IsFeasibleType t) : curve (sd t RS) := by
    refine ⟨?_,fun _ => Real.sqrt_nonneg _,sd_anti ht hRS'⟩
    unfold sd
    fun_prop (disch := intro x hx; exact (show 0 < x from hx).ne')
  have hi (t : UserType) (ht : IsFeasibleType t) : curve (idm t RI) := by
    refine ⟨?_,fun _ => le_max_left _ _,idm_anti ht hRI⟩
    unfold idm
    fun_prop (disch := intro x hx; exact (show 0 < x from hx).ne')
  have he : curve e := avg_curve hq' (hs t1 ht1) (hs t2 ht2)
  have hf : curve f := avg_curve hq' (hs t1 ht1) (hi t2 ht2)
  have hg : curve g := avg_curve hq' (hi t1 ht1) (hi t2 ht2)
  obtain ⟨s1,i1⟩ := choices ht1 hRI hRS h1
  obtain ⟨s2,i2⟩ := choices ht2 hRI hRS h2
  have pe (H : ℝ) (hH : 0 < H) (h : H ≤ Hs2) (hl : Hs2 ≤ Hs1) :
      possible t1 t2 q RI RS H (e H) := pair q (s1 H hH (h.trans hl)) (s2 H hH h)
  have pf (H : ℝ) (hH : 0 < H) (hl : Hs2 ≤ H) (hr : H ≤ Hs1) :
      possible t1 t2 q RI RS H (f H) := pair q (s1 H hH hr) (i2 H hH hl)
  have pg (H : ℝ) (hH : 0 < H) (h : Hs1 ≤ H) (hl : Hs2 ≤ Hs1) :
      possible t1 t2 q RI RS H (g H) := pair q (i1 H hH h) (i2 H hH (hl.trans h))
  have first (hl : Hs2 ≤ Hs1) (h : e Hs2 ^ 2+p < Hs2) : ∃ H, IsUniqueRootSq e p H ∧ EqHIs G p H := by
    obtain ⟨H,hH,he'⟩ := root_sq hp he
    have hv := pe H hH.1 ((he' Hs2 h2.1).1 h).le hl
    exact ⟨H,hH,pinned ht1 ht2 hq' hRI hRS hp hv hv hH.2.1.ge hH.2.1.le⟩
  have last (hl : Hs2 ≤ Hs1) (h : Hs1 < g Hs1 ^ 2+p) : ∃ H, IsUniqueRootSq g p H ∧ EqHIs G p H := by
    obtain ⟨H,hH,hg'⟩ := root_sq hp hg
    have hv := pg H hH.1 ((hg' Hs1 h1.1).2 h).le hl
    exact ⟨H,hH,pinned ht1 ht2 hq' hRI hRS hp hv hv hH.2.1.ge hH.2.1.le⟩
  constructor
  · intro hl
    refine ⟨first hl.le,fun h => ?_,fun h => ?_,fun h => ?_,last hl.le⟩
    · exact pinned ht1 ht2 hq' hRI hRS hp (pf _ h2.1 le_rfl hl.le) (pe _ h2.1 le_rfl hl.le) h.1 h.2
    · obtain ⟨H,hH,hf'⟩ := root_sq hp hf
      have hv := pf H hH.1 ((hf' Hs2 h2.1).2 h.1).le ((hf' Hs1 h1.1).1 h.2).le
      exact ⟨H,hH,pinned ht1 ht2 hq' hRI hRS hp hv hv hH.2.1.ge hH.2.1.le⟩
    · exact pinned ht1 ht2 hq' hRI hRS hp (pg _ h1.1 le_rfl hl.le) (pf _ h1.1 hl.le le_rfl) h.1 h.2
  · intro hl
    refine ⟨first hl.le,fun h => ?_,fun h => last hl.le ?_⟩
    · exact pinned ht1 ht2 hq' hRI hRS hp (pg _ h2.1 hl.ge hl.le) (pe _ h2.1 le_rfl hl.le) h.1 h.2
    · rw [← hl]; exact h
