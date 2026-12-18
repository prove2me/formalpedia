-- Prove2me | solution 2 for ProphetLDP.theorem_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:28:57.82582+00:00
-- url     : https://prove2.me/submissions/dde1e871-220e-4d94-9ded-20db8628573d

import Theorems.hex_c9.hex_b9.Thm_ProphetLDP_firstTrue_reward
import Theorems.hex_bf.hex_23.Thm_ProphetLDP_firstTrue_isStoppingRule
open MeasureTheory ProbabilityTheory ProphetLDP
open scoped NNReal ENNReal
private def shift {n : ℕ} (t : WithTop (Fin (n+1))) : WithTop (Fin n) :=
  t.elim ⊤ (Fin.cases ⊤ (fun j => ↑j))

private lemma shift_hit {n : ℕ} (t : WithTop (Fin (n+1))) (i : Fin n) :
    shift t = ↑i ↔ t = ↑i.succ := by
  induction t with
  | top => change (⊤ : WithTop (Fin n)) = ↑i ↔ (⊤ : WithTop (Fin (n+1))) = ↑i.succ; simp
  | coe k =>
    cases k using Fin.cases with
    | zero => change (⊤ : WithTop (Fin n)) = ↑i ↔ ((0:Fin (n+1)) : WithTop (Fin (n+1))) = ↑i.succ; simp
    | succ j => change (↑j : WithTop (Fin n)) = ↑i ↔ (↑j.succ : WithTop (Fin (n+1))) = ↑i.succ; simp

private lemma head_event {n : ℕ} {S O : Type*} [MeasurableSpace O] (g : S → O)
    (τ : (Fin (n+1) → S) → WithTop (Fin (n+1)))
    (hτ : IsStoppingRule (fun i ω => g (ω i)) τ) :
    ∃ D : Set O, MeasurableSet D ∧ ∀ ω, τ ω = ↑(0 : Fin (n+1)) ↔ g (ω 0) ∈ D := by
  have he := hτ 0
  have hle : obsUpTo (fun i (ω : Fin (n+1) → S) => g (ω i)) 0 ≤
      MeasurableSpace.comap (fun ω : Fin (n+1) → S => g (ω 0)) inferInstance := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    obtain rfl := nonpos_iff_eq_zero.mp hj
    exact le_rfl
  obtain ⟨D, hD, hd⟩ := hle _ he
  exact ⟨D,hD, fun ω => (Set.ext_iff.mp hd ω).symm⟩

private lemma tail_rule {n : ℕ} {S O : Type*} [MeasurableSpace O] (g : S → O)
    (τ : (Fin (n+1) → S) → WithTop (Fin (n+1)))
    (hτ : IsStoppingRule (fun i ω => g (ω i)) τ) (a : S) :
    IsStoppingRule (fun i ω => g (ω i)) (fun ω : Fin n → S => shift (τ (Fin.cons a ω))) := by
  intro i
  simp only [shift_hit]
  have he := hτ i.succ
  have hm : MeasurableSpace.comap (Fin.cons a) (obsUpTo (fun j (ω : Fin (n+1) → S) => g (ω j)) i.succ)
      ≤ obsUpTo (fun j (ω : Fin n → S) => g (ω j)) i := by
    unfold obsUpTo
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    refine iSup_le fun j => iSup_le fun hj => ?_
    cases j using Fin.cases with
    | zero =>
      apply Measurable.comap_le
      exact measurable_const (a := g a)
    | succ j => exact le_iSup_of_le j (le_iSup_of_le (Fin.succ_le_succ_iff.mp hj) le_rfl)
  exact hm _ ⟨_,he,rfl⟩

private lemma stop_meas {n : ℕ} {S O : Type*} [MeasurableSpace S] [MeasurableSpace O]
    {g : S → O} (hg : Measurable g) {X : S → ℝ≥0} (hX : Measurable X)
    {τ : (Fin n → S) → WithTop (Fin n)} (hτ : IsStoppingRule (fun i ω => g (ω i)) τ) :
    Measurable (stopped (fun i ω => X (ω i)) τ) := by
  unfold stopped
  apply Finset.measurable_fun_sum
  intro i _
  apply Measurable.ite _ (measurable_coe_nnreal_ennreal.comp (hX.comp (measurable_pi_apply i))) measurable_const
  apply (show obsUpTo (fun j (ω : Fin n → S) => g (ω j)) i ≤ (inferInstance : MeasurableSpace (Fin n → S)) from ?_) _ (hτ i)
  exact iSup_le fun j => iSup_le fun _ => (hg.comp (measurable_pi_apply j)).comap_le

private lemma uncons_pay {n : ℕ} {S : Type*} (X : S → ℝ≥0)
    (τ : (Fin (n+1) → S) → WithTop (Fin (n+1))) (a : S) (u : Fin n → S) :
    stopped (fun j ω => X (ω j)) τ (Fin.cons a u) =
      if τ (Fin.cons a u) = ↑(0 : Fin (n+1)) then (X a : ℝ≥0∞) else
        stopped (fun j ω => X (ω j)) (fun ω => shift (τ (Fin.cons a ω))) u := by
  simp only [stopped,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,shift_hit]
  split <;> simp_all

open Classical in
private theorem bound {n : ℕ} {S O : Type*} [MeasurableSpace S] [MeasurableSpace O]
    {g : S → O} (hg : Measurable g) {X : S → ℝ≥0} (hX : Measurable X)
    (μ : Fin n → Measure S) [∀ i, IsProbabilityMeasure (μ i)]
    (v : ℕ → ℝ≥0∞) (step : ∀ (i : Fin n) (D : Set O), MeasurableSet D →
      (∫⁻ x, if g x ∈ D then (X x : ℝ≥0∞) else v (i.val+1) ∂μ i) ≤ v i.val)
    (τ : (Fin n → S) → WithTop (Fin n)) (hτ : IsStoppingRule (fun j ω => g (ω j)) τ) :
    (∫⁻ ω, stopped (fun j ω => X (ω j)) τ ω ∂Measure.pi μ) ≤ v 0 := by
  induction n generalizing v with
  | zero => simp [stopped]
  | succ n ih =>
    let ν : Fin n → Measure S := fun i => μ i.succ
    haveI (i : Fin n) : IsProbabilityMeasure (ν i) := inferInstanceAs (IsProbabilityMeasure (μ i.succ))
    obtain ⟨D,hD,hstop⟩ := head_event g τ hτ
    let f (p : S × (Fin n → S)) := stopped (fun j ω => X (ω j)) τ (Fin.cons p.1 p.2)
    have hm : Measurable f := by
      apply (stop_meas hg hX hτ).comp
      apply measurable_pi_lambda
      intro i
      cases i using Fin.cases with
      | zero => exact measurable_fst
      | succ j => exact (measurable_pi_apply j).comp measurable_snd
    apply le_trans _ (step 0 D hD)
    calc
      _ = ∫⁻ p, f p ∂(μ 0).prod (Measure.pi ν) := by
        have he := (measurePreserving_piFinSuccAbove μ 0).lintegral_map_equiv f
        simp [f,ν,MeasurableEquiv.piFinSuccAbove,Fin.zero_succAbove] at he ⊢
        convert! he.symm using 1
      _ ≤ _ := by
        rw [lintegral_prod f hm.aemeasurable]
        apply lintegral_mono
        intro a
        simp only [f, uncons_pay, hstop, Fin.cons_zero]
        by_cases ha : g a ∈ D
        · simp [ha]
        · simp only [ha, if_false]
          exact ih ν (fun j => v (j+1)) (fun i => step i.succ) _ (tail_rule g τ hτ a)

private lemma mixture {t : ℝ≥0 → ℝ} {E : ℝ} (he : 1 ≤ E)
    (ht : ∀ x, t x ∈ Set.Icc (0:ℝ) 1)
    (hu : ∀ x y, t x ≤ E*t y) (hv : ∀ x y, 1-t x ≤ E*(1-t y)) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ A+B+C = 1 ∧
      ∀ x, A+C*(1/(1+E)) ≤ t x ∧ t x ≤ A+C*(E/(1+E)) := by
  let a := ⨅ x, t x
  let b := ⨆ x, t x
  have hbnd : BddAbove (Set.range t) := ⟨1, by rintro _ ⟨x,rfl⟩; exact (ht x).2⟩
  have habnd : BddBelow (Set.range t) := ⟨0, by rintro _ ⟨x,rfl⟩; exact (ht x).1⟩
  have ha x : a ≤ t x := ciInf_le habnd x
  have hb x : t x ≤ b := le_ciSup hbnd x
  have hab : a ≤ b := (ha 0).trans (hb 0)
  have h0 : 0 ≤ a := le_ciInf fun x => (ht x).1
  have h1 : b ≤ 1 := ciSup_le fun x => (ht x).2
  have hE : 0 < E := by linarith
  have hba : b ≤ E*a := by
    apply ciSup_le
    intro x
    rw [mul_comm,← div_le_iff₀ hE]
    exact le_ciInf fun y => (div_le_iff₀ hE).mpr (by simpa [mul_comm] using hu x y)
  have hba' : 1-a ≤ E*(1-b) := by
    have hxy (x : ℝ≥0) : b ≤ 1-(1-t x)/E := by
      apply ciSup_le
      intro y
      have hd := (div_le_iff₀ hE).mpr (by simpa [mul_comm] using hv x y : 1-t x ≤ (1-t y)*E)
      linarith
    have ha' : 1-E*(1-b) ≤ a := by
      apply le_ciInf
      intro x
      have hd : (1-t x)/E ≤ 1-b := by linarith [hxy x]
      have := (div_le_iff₀ hE).mp hd
      linarith
    linarith
  rcases eq_or_lt_of_le he with e|e
  · subst E
    refine ⟨a,1-a,0,h0,by linarith,le_rfl,by ring,?_⟩
    intro x
    simp only [zero_mul,add_zero]
    exact ⟨ha x,(hb x).trans (by linarith)⟩
  · let d := (b-a)/(E-1)
    have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hab) (by linarith)
    have hde : d*(E-1) = b-a := div_mul_cancel₀ _ (by linarith)
    refine ⟨a-d,1-b-d,d*(1+E),by nlinarith,by nlinarith,
      mul_nonneg hd (by linarith),by nlinarith,?_⟩
    intro x
    have hq : d*(1+E)*(1/(1+E)) = d := by field_simp
    have hp : d*(1+E)*(E/(1+E)) = d*E := by field_simp
    rw [hq,hp]
    constructor <;> nlinarith [ha x,hb x]

open Classical in
private lemma scalar_bound {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (he : 0 ≤ ε) (F : Measure ℝ≥0)
    (hF : IsValueLaw F) (Q : Kernel ℝ≥0 Ω) (hQ : IsLDP ε Q) (D : Set Ω) (hD : MeasurableSet D)
    (w : ℝ≥0) :
    (∫⁻ p : ℝ≥0 × Ω, if p.2 ∈ D then (p.1 : ℝ≥0∞) else w ∂(F ⊗ₘ Q)) ≤
      max (max (mean F) (w : ℝ≥0∞)) (∫⁻ x, phi ε x w ∂F) := by
  haveI : IsProbabilityMeasure F := hF.1
  haveI : IsMarkovKernel Q := hQ.1
  let t := fun x => (Q x).real D
  let E := Real.exp ε
  have hE : 1 ≤ E := Real.one_le_exp_iff.mpr he
  have ht x : t x ∈ Set.Icc (0:ℝ) 1 := ⟨measureReal_nonneg,by simpa [t] using (measureReal_mono (μ := Q x) (Set.subset_univ D))⟩
  have hp (s : Set Ω) (hs : MeasurableSet s) (x y : ℝ≥0) :
      (Q x).real s ≤ E*(Q y).real s := by
    have h := ENNReal.toReal_mono (by finiteness) (hQ.2 x y s hs)
    simpa [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le,E] using h
  obtain ⟨A,B,C,hA,hB,hC,hsum,hbounds⟩ := mixture hE ht (hp D hD) (fun x y => by
    simpa [t,measureReal_compl hD] using hp Dᶜ hD.compl x y)
  let p := E/(1+E)
  let q := 1/(1+E)
  have hE0 : 0 < E := Real.exp_pos _
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hp' : 0 ≤ p := by dsimp [p]; positivity
  have hpq : p+q=1 := by dsimp [p,q]; field_simp; ring
  have aux (x : ℝ≥0) :
      t x*x + (1-t x)*w ≤ A*x + B*w + C*(p*max (x:ℝ) w + q*min (x:ℝ) w) := by
    obtain ⟨hlo,hhi⟩ := hbounds x
    change A+C*q ≤ t x at hlo
    change t x ≤ A+C*p at hhi
    have hBw : B = 1-A-C := by linarith
    have hq' : q=1-p := by linarith
    rw [hBw,hq']
    rcases le_total (x:ℝ) w with h|h
    · rw [max_eq_right h,min_eq_left h]
      rw [hq'] at hlo
      nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr h)]
    · rw [max_eq_left h,min_eq_right h]
      nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr h)]
  let A' := ENNReal.ofReal A
  let B' := ENNReal.ofReal B
  let C' := ENNReal.ofReal C
  have hsum' : A'+B'+C'=1 := by
    dsimp [A',B',C']; rw [← ENNReal.ofReal_add hA hB, ← ENNReal.ofReal_add (add_nonneg hA hB) hC,hsum,ENNReal.ofReal_one]
  have hf (x : ℝ≥0) : (∫⁻ z, if z ∈ D then (x : ℝ≥0∞) else w ∂Q x) ≤
      A'*x+B'*w+C'*phi ε x w := by
    change (∫⁻ z, D.piecewise (fun _ => (x : ℝ≥0∞)) (fun _ => (w : ℝ≥0∞)) z ∂Q x) ≤ _
    rw [lintegral_piecewise hD]
    simp only [setLIntegral_const]
    have hr := ENNReal.ofReal_le_ofReal (aux x)
    have h0 := (ht x).1
    have h1 := sub_nonneg.mpr (ht x).2
    have hφ : 0 ≤ p * max (x:ℝ) w + q * min (x:ℝ) w :=
      add_nonneg (mul_nonneg hp' (le_max_of_le_left x.2)) (mul_nonneg hq (le_min x.2 w.2))
    erw [ENNReal.ofReal_add (mul_nonneg h0 x.2) (mul_nonneg h1 w.2),
      ENNReal.ofReal_add (add_nonneg (mul_nonneg hA x.2) (mul_nonneg hB w.2)) (mul_nonneg hC hφ),
      ENNReal.ofReal_add (mul_nonneg hA x.2) (mul_nonneg hB w.2),
      ENNReal.ofReal_mul h0,ENNReal.ofReal_mul h1,ENNReal.ofReal_mul hA,ENNReal.ofReal_mul hB,
      ENNReal.ofReal_mul hC, ENNReal.ofReal_add (mul_nonneg hp' (le_max_of_le_left x.2)) (mul_nonneg hq (le_min x.2 w.2)),
      ENNReal.ofReal_mul hp',ENNReal.ofReal_mul hq] at hr
    have hc : 1-t x = (Q x).real Dᶜ := by simp [t,measureReal_compl hD]
    rw [hc,ofReal_measureReal,ofReal_measureReal] at hr
    simpa [A',B',C',phi,E,p,q,mul_comm] using hr
  let M := max (max (mean F) (w : ℝ≥0∞)) (∫⁻ x, phi ε x w ∂F)
  rw [Measure.lintegral_compProd (f := fun p : ℝ≥0 × Ω => if p.2 ∈ D then (p.1 : ℝ≥0∞) else w)
    (Measurable.ite (measurable_snd hD) (measurable_coe_nnreal_ennreal.comp measurable_fst) measurable_const)]
  calc
    _ ≤ _ := lintegral_mono hf
    _ = A'*mean F + B'*w + C'*(∫⁻ x, phi ε x w ∂F) := by
      rw [lintegral_add_left (by fun_prop),lintegral_add_right _ measurable_const,
        lintegral_const_mul _ measurable_coe_nnreal_ennreal,lintegral_const_mul' C' _ ENNReal.ofReal_ne_top]
      simp [mean]
    _ ≤ A'*M+B'*M+C'*M := by
      have h1 : mean F ≤ M := (le_max_left _ _).trans (le_max_left _ _)
      have h2 : (w : ℝ≥0∞) ≤ M := (le_max_right _ _).trans (le_max_left _ _)
      have h3 : (∫⁻ x, phi ε x w ∂F) ≤ M := le_max_right _ _
      gcongr
    _ = _ := by rw [← add_mul,← add_mul,hsum',one_mul]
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

theorem solution (ε : ℝ) (hε : 0 ≤ ε) {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : InClass F) :
    let Qs : Fin n → Kernel ℝ≥0 Bool := fun i => R ε (F i) (Wseq ε F (i.val + 1))
    let τs : (Fin n → ℝ≥0 × Bool) → WithTop (Fin n) := firstTrue (fun i ω => (ω i).2)
    (∀ i, IsLDP ε (Qs i)) ∧
      IsStoppingRule (fun i (ω : Fin n → ℝ≥0 × Bool) => (ω i).2) τs ∧
      stopValue F Qs τs = W ε F ∧ W ε F = Wseq ε F 0 := by
  classical
  dsimp only
  let Q := fun i : Fin n => R ε (F i) (Wseq ε F (i.val+1))
  let τ := firstTrue (fun i (ω : Fin n → ℝ≥0 × Bool) => (ω i).2)
  have hQ : ∀ i, IsLDP ε (Q i) := fun i => privacy ε hε _ _
  have hτ : IsStoppingRule (fun i (ω : Fin n → ℝ≥0 × Bool) => (ω i).2) τ := firstTrue_isStoppingRule _
  have hpay : stopValue F Q τ = Wseq ε F 0 := firstTrue_reward ε hε F hF
  have hw : W ε F = Wseq ε F 0 := by
    unfold W Wvec
    apply le_antisymm
    · refine iSup_le fun Ω => iSup_le fun m => iSup_le fun K => iSup_le fun hK => iSup_le fun T => iSup_le fun hT => ?_
      haveI (i : Fin n) : IsMarkovKernel (K i) := (hK i).1
      haveI (i : Fin n) : IsProbabilityMeasure (F i) := (hF i).1
      apply bound (g := Prod.snd) measurable_snd (X := Prod.fst) measurable_fst
        (fun i => F i ⊗ₘ K i) (Wseq ε F) _ T hT
      intro i D hD
      have hw := finite_seq ε F hF (i.val+1)
      have hs := scalar_bound ε hε (F i) (hF i) (K i) (hK i) D hD (Wseq ε F (i.val+1)).toNNReal
      rw [ENNReal.coe_toNNReal hw] at hs
      apply hs.trans_eq
      conv_rhs => rw [Wseq,dif_pos i.isLt]
    · exact le_iSup_of_le Bool (le_iSup_of_le _ (le_iSup_of_le Q (le_iSup_of_le hQ
        (le_iSup_of_le τ (le_iSup_of_le hτ hpay.ge)))))
  exact ⟨hQ,hτ,hpay.trans hw.symm,hw⟩
