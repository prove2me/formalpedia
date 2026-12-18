-- Prove2me | solution 1 for SimpleDynMech.remove_isolated_lottery
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:53:09.500388+00:00
-- url     : https://prove2.me/submissions/a0498be5-8394-4b7e-9b92-4787089b79cd

import Definitions.hex_f3.hex_e1.Def_SimpleDynMech_LotteryTies
import Theorems.hex_82.hex_94.Thm_SimpleDynMech_objective_limit
import Theorems.hex_a0.hex_a9.Thm_SimpleDynMech_objective_affine

open SimpleDynMech MeasureTheory Set Filter
open scoped Topology
private abbrev D := Icc (0:ℝ) 1
private abbrev Arr := ℕ → ℝ → ℝ
private noncomputable abbrev Q (m : Market) (r : Arr) := serviceWeight m m.δ r
private noncomputable abbrev S (m : Market) (r : Arr) := serviceWeight m (fun _ => 1) r
private abbrev valid (f : ℝ → ℝ) := MonotoneOn f D ∧ MapsTo f D D
private abbrev good (m : Market) (r : Arr) := ∀ t < m.T, valid (r t)
private abbrev two (m : Market) (r : Arr) := ∀ t < m.T, CutMixture 2 (r t)
private abbrev isolated (f : ℝ → ℝ) (q : ℝ) := ∀ v ∈ D, (v < q → f v = 0) ∧ (q < v → f v = 1)

private theorem smono (a : ℝ) (b : Bool) : Monotone (singleStep a b) := by
  intro x y h
  cases b <;> simp only [singleStep,Bool.false_eq_true,if_false,if_true] <;> split_ifs <;> linarith

private theorem srange (a : ℝ) (b : Bool) (x : ℝ) :
    singleStep a b x ∈ ({0,1} : Set ℝ) := by
  cases b <;> simp [singleStep] <;> grind

private theorem validS (a : ℝ) (b : Bool) : MapsTo (singleStep a b) D D := by
  intro x _
  rcases srange a b x with h|h <;> simp_all [D]

private theorem mixValid {s : ℕ} {f : ℝ → ℝ} (hm : CutMixture s f) : valid f := by
  obtain ⟨a,b,w,ha,hw,hs,he⟩ := hm
  constructor
  · intro x hx y hy hxy
    rw [he x hx,he y hy]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (smono _ _ hxy) (hw i))
  · intro x hx
    rw [he x hx]
    exact ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) ((validS _ _ hx).1)),
      (Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (hw i) ((validS _ _ hx).2))).trans hs.le⟩


private theorem isolate {f : ℝ → ℝ} (hf : valid f) (hbad : ¬ HasLotteryInterval f) :
    ∃ q ∈ D, q < 1 ∧ f q ∈ Ioo (0:ℝ) 1 ∧ isolated f q := by
  unfold HasLotteryInterval at hbad
  push_neg at hbad
  obtain ⟨⟨q,hq,hp⟩,⟨b,hb,he⟩,hn⟩ := hbad
  have hqb : q < b := by
    by_contra! h
    have H := hf.1 hb hq h
    linarith [hp.2]
  refine ⟨q,hq,hqb.trans_le hb.2,hp,?_⟩
  intro x hx
  have h := hf.2 hx
  constructor
  · intro hxq
    by_contra! e
    have hp' : f x ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne h.1 (Ne.symm e),(hf.1 hx hq hxq.le).trans_lt hp.2⟩
    exact hn x hx q hq hxq hp' hp
  · intro hqx
    by_contra! e
    have hp' : f x ∈ Ioo (0:ℝ) 1 := ⟨hp.1.trans_le (hf.1 hq hx hqx.le),lt_of_le_of_ne h.2 e⟩
    exact hn q hq x hx hqx hp hp'

private noncomputable def changeR (r : Arr) (s : ℕ) (q l θ : ℝ) (j : ℕ) (v : ℝ) : ℝ :=
  if j < s then r j v else if j = s then
    (if v = q ∨ v ∈ Ioo q l then θ else r j v)
  else if v ∈ Ioo q l then r j q else r j v

private theorem cut_right (a q l : ℝ) (b : Bool) (ha : a ≤ q ∨ l ≤ a) :
    ∀ x ∈ Ioo q l, singleStep a b x = if a ≤ q then 1 else 0 := by
  intro x hx
  rcases ha with h|h
  · cases b <;> simp [singleStep,h,h.trans_lt hx.1,(h.trans_lt hx.1).le]
  · cases b <;> simp [singleStep,(hx.2.trans_le h).not_ge,(hx.2.trans_le h).not_gt,
      (hx.1.trans (hx.2.trans_le h)).not_ge]

private theorem foldCut (a q l : ℝ) (b : Bool) (ha : a ≤ q ∨ l ≤ a) (hl : q < l) (x : ℝ) :
    (if x ∈ Ioo q l then singleStep a b q else singleStep a b x) =
      singleStep (if a=q ∧ b=true then l else a) (if a=q ∧ b=true then false else b) x := by
  cases b <;> simp only [singleStep,Bool.false_eq_true,and_false,if_false,and_true,if_true,mem_Ioo]
  all_goals split_ifs <;> grind

private theorem prepare {m : Market} {r : Arr} (hr : two m r) {q : ℝ} (hq : q ∈ D) (hq1 : q < 1) :
    ∃ l ∈ Ioc q 1, (∀ j < m.T, ∀ x ∈ Ioo q l, ∀ y ∈ Ioo q l, r j x = r j y) ∧
      ∀ h ∈ Ioc q l, ∀ j < m.T, CutMixture 2 (fun x => if x ∈ Ioo q h then r j q else r j x) := by
  classical
  choose a b w ha hw hs he using fun t : Fin m.T => hr t t.2
  let A : Finset ℝ := insert 1 (Finset.univ.image (fun p : Fin m.T × Fin 2 => a p.1 p.2))
  let B := A.filter (q < ·)
  have h1 : (1:ℝ) ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_insert_self ..,hq1⟩
  let l := B.min' ⟨1,h1⟩
  have hl := Finset.mem_filter.mp (B.min'_mem ⟨1,h1⟩)
  have hl1 : l ≤ 1 := B.min'_le 1 h1
  have no (t : Fin m.T) (i : Fin 2) : a t i ≤ q ∨ l ≤ a t i := by
    by_cases h : a t i ≤ q
    · exact Or.inl h
    · exact Or.inr (B.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨(t,i),Finset.mem_univ _,rfl⟩),lt_of_not_ge h⟩))
  have sub : Ioo q l ⊆ D := fun _ hu => ⟨hq.1.trans hu.1.le,hu.2.le.trans hl1⟩
  refine ⟨l,⟨hl.2,hl1⟩,?_,?_⟩
  · intro j hj x hx y hy
    let t : Fin m.T := ⟨j,hj⟩
    rw [he t x (sub hx),he t y (sub hy)]
    simp only [fun i => cut_right _ _ _ (b t i) (no t i) x hx,fun i => cut_right _ _ _ (b t i) (no t i) y hy]
  · intro h hh j hj
    let t : Fin m.T := ⟨j,hj⟩
    refine ⟨fun i => if a t i=q ∧ b t i=true then h else a t i,
      fun i => if a t i=q ∧ b t i=true then false else b t i,w t,?_,hw t,hs t,?_⟩
    · intro i; dsimp only; split
      · exact ⟨hq.1.trans hh.1.le,hh.2.trans hl1⟩
      · exact ha t i
    · intro x hx
      simp only [← fun i => foldCut (a t i) q h (b t i) ((no t i).imp_right (hh.2.trans ·)) hh.1 x]
      split_ifs with hm
      · exact he t q hq
      · exact he t x hx

private theorem changedShape {m : Market} {r : Arr} (hr : two m r) {s : ℕ} (hs : s < m.T)
    {q l θ : ℝ} (hq : q ∈ D) (hl : l ∈ Ioc q 1) (hθ : θ ∈ D) (hiso : isolated (r s) q)
    (hfold : ∀ j < m.T, CutMixture 2 (fun x => if x ∈ Ioo q l then r j q else r j x)) :
    two m (changeR r s q l θ) ∧ HasLotteryInterval (changeR r s q l θ s) := by
  let g := changeR r s q l θ
  have eq (x : ℝ) (hx : x ∈ D) : g s x =
      θ * singleStep q false x + (1-θ) * singleStep l false x := by
    simp only [g,changeR,lt_irrefl,if_false,if_true,singleStep,Bool.false_eq_true,mem_Ioo]
    obtain ⟨hh,hj⟩ := hiso x hx
    split_ifs <;> grind [hl.1]
  constructor
  · intro j hj
    rcases lt_trichotomy j s with h|rfl|h
    · rw [show changeR r s q l θ j = r j by ext x; simp [changeR,h]]; exact hr j hj
    · refine ⟨![q,l],![false,false],![θ,1-θ],?_,?_,by simp [Fin.sum_univ_two],?_⟩
      · intro i; fin_cases i <;> simp [hq,show l ∈ D from ⟨hq.1.trans hl.1.le,hl.2⟩]
      · intro i; fin_cases i <;> simp [hθ.1,hθ.2]
      · intro x hx; simpa [Fin.sum_univ_two] using eq x hx
    · rw [show changeR r s q l θ j = fun x => if x ∈ Ioo q l then r j q else r j x by ext x; simp [changeR,h.not_gt,h.ne']]
      exact hfold j hj
  · rintro ⟨v,hv,hv'⟩ _
    have hh : θ ∈ Ioo (0:ℝ) 1 := by
      change g s v ∈ Ioo (0:ℝ) 1 at hv'
      rw [eq v hv] at hv'
      simp only [singleStep,Bool.false_eq_true,if_false] at hv'
      split_ifs at hv' <;> grind [hl.1,hv'.1,hv'.2]
    let y := (q+l)/2
    have hqy : q < y := by dsimp [y]; linarith [hl.1]
    have hyl : y < l := by dsimp [y]; linarith [hl.1]
    refine ⟨q,hq,y,⟨hq.1.trans hqy.le,hyl.le.trans hl.2⟩,hqy,?_,?_⟩ <;>
      simpa [changeR,hqy,hyl] using hh

private theorem w_eq {m : Market} {r R : Arr} {u v : ℝ} (d : ℕ → ℝ) (t : ℕ)
    (h : ∀ j, t ≤ j → j < m.T → r j u = R j v) :
    serviceWeight m d r t u = serviceWeight m d R t v := by
  rw [serviceWeight.eq_def m d r t u, serviceWeight.eq_def m d R t v]
  split
  next ht => rw [h t le_rfl ht, w_eq d (t+1) (fun j hj h' => h j (by omega) h')]
  next => rfl
termination_by m.T-t

private theorem wbound {m : Market} {r : Arr} (hr : good m r) {d : ℕ → ℝ}
    (hd : ∀ t < m.T, 0 ≤ d t) (t : ℕ) {v : ℝ} (hv : v ∈ D) :
    0 ≤ serviceWeight m d r t v ∧ ∀ δ, 0 ≤ δ → (∀ j, t ≤ j → j < m.T → d j ≤ δ) →
      serviceWeight m d r t v ≤ δ := by
  rw [serviceWeight]
  split
  next ht =>
    obtain ⟨hlo,hhi⟩ := wbound hr hd (t+1) hv
    have hb := (hr t ht).2 hv
    have h := sub_nonneg.mpr hb.2
    refine ⟨add_nonneg (mul_nonneg (hd t ht) hb.1) (mul_nonneg h hlo),?_⟩
    intro δ hδ H
    nlinarith only [mul_le_mul_of_nonneg_right (H t le_rfl ht) hb.1,
      mul_le_mul_of_nonneg_left (hhi δ hδ (fun j hj h => H j (by omega) h)) h]
  next => exact ⟨le_rfl,fun _ h _ => h⟩
termination_by m.T-t

private theorem word {m : Market} {r R : Arr} (hr : good m r) (hR : good m R) {v : ℝ} (hv : v ∈ D)
    (d : ℕ → ℝ) (hd : ∀ t < m.T, 0 ≤ d t) (ha : ∀ j t, j ≤ t → t < m.T → d t ≤ d j)
    (hor : ∀ j < m.T, r j v ≤ R j v) (t : ℕ) :
    serviceWeight m d r t v ≤ serviceWeight m d R t v := by
  by_cases ht : t < m.T
  · simp only [serviceWeight.eq_def m d _ t v,dif_pos ht]
    have ih := word hr hR hv d hd ha hor (t+1)
    have hb := (wbound hr hd (t+1) hv).2 (d t) (hd t ht) (fun j hj hh => ha t j (by omega) hh)
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hor t ht)) (sub_nonneg.mpr hb),
      mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr ((hR t ht).2 hv).2)]
  · simp [serviceWeight.eq_def m d _ t v,ht]
termination_by m.T-t

private noncomputable def salv (m : Market) (r : Arr) (lam : ℝ) (t : ℕ) (v : ℝ) :=
  Q m r t v + lam*(1-S m r t v)

private theorem salv_rec {m : Market} (r : Arr) (lam : ℝ) {t : ℕ} (ht : t < m.T) (v : ℝ) :
    salv m r lam t v = m.δ t * r t v + (1-r t v) * salv m r lam (t+1) v := by
  simp only [salv,Q,S,serviceWeight.eq_def m _ r t v,dif_pos ht]
  ring

private theorem salv_tail {m : Market} {r : Arr} (hr : good m r) {q : ℝ} (hq : q ∈ D)
    {s : ℕ} (hs : s < m.T) {lam : ℝ}
    (hS : S m r (s+1) q < 1) (hprice : salv m r lam (s+1) q = m.δ s) :
    ∀ j, s < j → j ≤ m.T → S m r j q < 1 ∧ m.δ (j-1) ≤ salv m r lam j q := by
  intro j hj
  induction j,hj using Nat.le_induction with
  | base => exact fun _ => ⟨hS,by simpa using hprice.ge⟩
  | succ j hj ih =>
    intro hjT
    obtain ⟨h1,h2⟩ := ih (by omega)
    have hj' : j < m.T := by omega
    have h := (hr j hj').2 hq
    have hb := wbound hr (d := fun _ => 1) (by simp) (j+1) hq
    have hb' := hb.2 1 zero_le_one (by simp)
    change S m r (j+1) q ≤ 1 at hb'
    have hrec : S m r j q = r j q + (1-r j q)*S m r (j+1) q := by rw [S,serviceWeight.eq_def,dif_pos hj',one_mul]
    rw [hrec] at h1
    have hrlt : r j q < 1 := lt_of_le_of_ne h.2 (by intro he; simp [he] at h1)
    refine ⟨lt_of_le_of_ne hb' (by intro he; linarith [show S m r (j+1) q = 1 from he,show r j q + (1-r j q)*S m r (j+1) q = 1 by rw [he]; ring]),?_⟩
    rw [salv_rec _ _ hj'] at h2
    simp only [Nat.add_sub_cancel]
    by_contra! hn
    nlinarith only [h2,m.δ_antitone (j-1) j (by omega) hj',mul_pos (sub_pos.mpr hrlt) (sub_pos.mpr hn)]

private theorem shadowBand {m : Market} {r : Arr} (hr : good m r) {s : ℕ} (hs : s < m.T)
    {q l θ x lam : ℝ} (hq : q ∈ D) (hx : x ∈ Ioo q l) (hxD : x ∈ D)
    (hiso : isolated (r s) q) (hS : S m r (s+1) q < 1) (hprice : salv m r lam (s+1) q = m.δ s)
    (t : ℕ) : salv m r lam t x ≤ salv m (changeR r s q l θ) lam t x := by
  let R := changeR r s q l θ
  have future j (hj : s < j) : salv m R lam j x = salv m r lam j q := by
    unfold salv Q S
    have he i (hi : j ≤ i) (_ : i < m.T) : R i x = r i q := by simp [R,changeR,show ¬i<s by omega,show i≠s by omega,hx]
    rw [w_eq m.δ j he,w_eq (fun _ => 1) j he]
  by_cases ht : t < m.T
  · have ih := shadowBand (θ := θ) hr hs hq hx hxD hiso hS hprice (t+1)
    change salv m r lam (t+1) x ≤ salv m R lam (t+1) x at ih
    change _ ≤ salv m R lam t x
    rw [salv_rec _ _ ht,salv_rec _ _ ht]
    rcases lt_trichotomy t s with h|rfl|h
    · rw [show R t x = r t x by simp [R,changeR,h]]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr ((hr t ht).2 hxD).2))
    · rw [future _ (by omega),hprice] at ih ⊢
      rw [(hiso x hxD).2 hx.1]
      nlinarith only []
    · have hnext := (salv_tail hr hq hs hS hprice (t+1) (by omega) (by omega)).2
      simp only [Nat.add_sub_cancel] at hnext
      rw [future _ (by omega)] at ih ⊢
      have hcur : R t x = r t q := by simp [R,changeR,h.not_gt,h.ne',hx]
      rw [hcur]
      nlinarith only [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr ((hr t ht).2 hxD).2),
        mul_nonneg (sub_nonneg.mpr ((hr t ht).1 hq hxD hx.1.le)) (sub_nonneg.mpr hnext)]
  · simp [salv,Q,S,serviceWeight.eq_def m _ _ t x,ht]
termination_by m.T-t

private theorem shadowAtom {m : Market} (r : Arr) {s : ℕ} (hs : s < m.T)
    (q l θ lam : ℝ) (hprice : salv m r lam (s+1) q = m.δ s) (t : ℕ) :
    salv m (changeR r s q l θ) lam t q = salv m r lam t q := by
  let R := changeR r s q l θ
  by_cases ht : t < m.T
  · rcases lt_trichotomy t s with h|rfl|h
    · rw [salv_rec _ _ ht,salv_rec _ _ ht,shadowAtom r hs q l θ lam hprice (t+1)]
      simp [changeR,h]
    · have e i (hi : t+1 ≤ i) (_ : i < m.T) : R i q = r i q := by simp [R,changeR,show ¬i<t by omega,show i≠t by omega]
      have hh : salv m R lam (t+1) q = m.δ t := by
        rw [← hprice]; unfold salv Q S; rw [w_eq _ _ e,w_eq _ _ e]
      change salv m R lam t q = _
      rw [salv_rec _ _ ht,salv_rec _ _ ht,hh,hprice]; ring
    · have e i (hi : t ≤ i) (_ : i < m.T) : R i q = r i q := by simp [R,changeR,show ¬i<s by omega,show i≠s by omega]
      change salv m R lam t q = _
      unfold salv Q S; rw [w_eq _ _ e,w_eq _ _ e]
  · simp [salv,Q,S,serviceWeight.eq_def m _ _ t q,ht]
termination_by m.T-t

private theorem wval {m : Market} {r : Arr} (hr : good m r) {d : ℕ → ℝ} (hd : ∀ t < m.T, d t ∈ D)
    (t : ℕ) {v : ℝ} (hv : v ∈ D) : serviceWeight m d r t v ∈ D := by
  rw [serviceWeight]
  split
  next ht =>
    have h := wval hr hd (t+1) hv
    have hb := (hr t ht).2 hv
    have hh := sub_nonneg.mpr hb.2
    exact ⟨add_nonneg (mul_nonneg (hd _ ht).1 hb.1) (mul_nonneg hh h.1),
      by nlinarith only [mul_le_mul_of_nonneg_right (hd _ ht).2 hb.1,mul_le_mul_of_nonneg_left h.2 hh]⟩
  next => simp [D]
termination_by m.T-t

private theorem wmeas {m : Market} {r : Arr} (hr : good m r) (d : ℕ → ℝ) (t : ℕ) (μ : Measure ℝ) :
    AEMeasurable (serviceWeight m d r t) (μ.restrict D) := by
  by_cases ht : t < m.T
  · have h := aemeasurable_restrict_of_monotoneOn (μ := μ) measurableSet_Icc (hr t ht).1
    have e : serviceWeight m d r t = fun v => d t * r t v + (1-r t v) * serviceWeight m d r (t+1) v :=
      funext fun v => by rw [serviceWeight,dif_pos ht]
    rw [e]
    exact (aemeasurable_const.mul h).add ((aemeasurable_const.sub h).mul (wmeas hr d (t+1) μ))
  · have e : serviceWeight m d r t = fun _ => 0 := funext fun v => by rw [serviceWeight,dif_neg ht]
    rw [e]; exact aemeasurable_const
termination_by m.T-t

private theorem δbound (m : Market) : ∀ t < m.T, m.δ t ∈ D := fun t ht => ⟨(m.δ_pos t ht).le,m.δ_le_one t ht⟩

private theorem uint {m : Market} {r : Arr} (hr : good m r) (t : ℕ) :
    IntervalIntegrable (serviceWeight m m.δ r t) volume 0 1 := by
  apply IntegrableOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  apply (integrable_const (μ := volume.restrict D) (1:ℝ)).mono' (wmeas hr _ t volume).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with v hv
  have h := wval hr (δbound m) t hv
  simpa [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2

private theorem umeas {m : Market} {r : Arr} (hr : good m r) (t : ℕ) :
    AEMeasurable (allocationUtility m r t) (m.μ.restrict D) := by
  apply ContinuousOn.aemeasurable _ measurableSet_Icc
  change ContinuousOn (fun v => ∫ u in (0:ℝ)..v, serviceWeight m m.δ r t u) D
  simpa [uIcc_of_le zero_le_one,D] using intervalIntegral.continuousOn_primitive_interval' (uint hr t) left_mem_uIcc

private theorem uval {m : Market} {r : Arr} (hr : good m r) (t : ℕ) {v : ℝ} (hv : v ∈ D) :
    allocationUtility m r t v ∈ D := by
  have hsub : Icc 0 v ⊆ D := Icc_subset_Icc_right hv.2
  have hint := (uint hr t).mono_set (show uIcc 0 v ⊆ uIcc (0:ℝ) 1 by simpa [uIcc_of_le hv.1,uIcc_of_le zero_le_one] using hsub)
  refine ⟨intervalIntegral.integral_nonneg hv.1 (fun u hu => (wval hr (δbound m) t (hsub hu)).1),?_⟩
  have h := intervalIntegral.integral_mono_on hv.1 hint (intervalIntegrable_const (c := (1:ℝ))) (fun u hu => (wval hr (δbound m) t (hsub hu)).2)
  exact (by simpa [allocationUtility] using h : allocationUtility m r t v ≤ v).trans hv.2

private theorem termBound {m : Market} {r : Arr} (hr : good m r) (t : ℕ) {v : ℝ} (hv : v ∈ D) :
    ‖v * serviceWeight m m.δ r t v - allocationUtility m r t v‖ ≤ 1 := by
  have h := wval hr (δbound m) t hv
  have hu := uval hr t hv
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith only [mul_nonneg hv.1 h.1,mul_le_mul_of_nonneg_left h.2 hv.1,hv.2,hu.1,hu.2]


private theorem penForm {m : Market} {r : Arr} (hr : good m r) (c : ℝ) :
    allocationRevenue m r - c * allocationSold m r =
    ∑ t ∈ Finset.range m.T, ∫ v in D, ((v*Q m r t v-allocationUtility m r t v) - c*S m r t v)*m.f t v ∂m.μ := by
  unfold allocationRevenue allocationSold
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' := Finset.mem_range.mp ht
  have hS : Integrable (fun v => S m r t v * m.f t v) (m.μ.restrict D) := by
    apply (m.f_integrable t ht').bdd_mul (wmeas hr _ t m.μ).aestronglyMeasurable (c := 1)
    filter_upwards [ae_restrict_mem (μ := m.μ) measurableSet_Icc] with v hv
    have h := wval hr (d := fun _ => 1) (by simp [D]) t hv
    simpa [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
  have hQ : Integrable (fun v => (v*Q m r t v-allocationUtility m r t v)*m.f t v) (m.μ.restrict D) := by
    apply (m.f_integrable t ht').bdd_mul ((aemeasurable_id.mul (wmeas hr _ t m.μ)).sub (umeas hr t)).aestronglyMeasurable (c := 1)
    filter_upwards [ae_restrict_mem (μ := m.μ) measurableSet_Icc] with v hv using termBound hr t hv
  rw [← integral_const_mul,← integral_sub hQ (hS.const_mul c)]
  apply integral_congr_ae
  filter_upwards with v
  simp [sub_mul,mul_assoc,S]

private theorem penMono {m : Market} {r R : Arr} (hr : good m r) (hR : good m R) (c : ℝ)
    (h : ∀ t < m.T, ∀ v ∈ D,
      v*Q m r t v-allocationUtility m r t v - c*S m r t v ≤
      v*Q m R t v-allocationUtility m R t v - c*S m R t v) :
    allocationRevenue m r - c*allocationSold m r ≤ allocationRevenue m R - c*allocationSold m R := by
  rw [penForm hr,penForm hR]
  apply Finset.sum_le_sum
  intro t ht
  have ht' := Finset.mem_range.mp ht
  have hint {b : Arr} (hh : good m b) : Integrable (fun v =>
      (v*Q m b t v-allocationUtility m b t v - c*S m b t v)*m.f t v) (m.μ.restrict D) := by
    apply (m.f_integrable t ht').bdd_mul (((aemeasurable_id.mul (wmeas hh _ t m.μ)).sub (umeas hh t)).sub (aemeasurable_const.mul (wmeas hh _ t m.μ))).aestronglyMeasurable (c := 1+‖c‖)
    filter_upwards [ae_restrict_mem (μ := m.μ) measurableSet_Icc] with v hv
    have hs := wval hh (d := fun _ => 1) (by simp [D]) t hv
    have hb := norm_sub_le (v*Q m b t v-allocationUtility m b t v) (c*S m b t v)
    rw [norm_mul,Real.norm_eq_abs (S m b t v),abs_of_nonneg hs.1] at hb
    exact hb.trans (add_le_add (termBound hh t hv) (mul_le_of_le_one_right (norm_nonneg _) hs.2))
  apply integral_mono_ae (hint hr) (hint hR)
  filter_upwards [ae_restrict_mem (μ := m.μ) measurableSet_Icc] with v hv using mul_le_mul_of_nonneg_right (h t ht' v hv) (m.f_nonneg t ht' v hv)

private theorem genericBand {m : Market} {r R : Arr} (hr : good m r) (hR : good m R)
    {q l lam : ℝ} (hq : q ∈ D) (hl : l ∈ Ioc q 1)
    (hout : ∀ t v, v ∈ D → v ≠ q → v ∉ Ioo q l → Q m r t v = Q m R t v ∧ S m r t v = S m R t v)
    (hsh : ∀ t v, v ∈ D → salv m r lam t v ≤ salv m R lam t v)
    (hband : ∀ t, ∃ d, 0 ≤ d ∧ ∀ v ∈ Ioo q l, Q m r t v-Q m R t v = d) :
    allocationRevenue m r - (q*lam)*allocationSold m r ≤ allocationRevenue m R - (q*lam)*allocationSold m R := by
  apply penMono hr hR
  intro t ht v hv
  obtain ⟨d,hd,he⟩ := hband t
  let f u := Q m r t u-Q m R t u
  have fi {a b : ℝ} (ha : a ∈ D) (hb : b ∈ D) : IntervalIntegrable f volume a b := by
    have hs : uIcc a b ⊆ uIcc (0:ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ha hb
    exact ((uint hr t).mono_set hs).sub ((uint hR t).mono_set hs)
  have H {v : ℝ} (hv : v ∈ D) :
      allocationUtility m r t v-allocationUtility m R t v = ∫ u in (0:ℝ)..v, f u := by
    have hs : uIcc 0 v ⊆ uIcc (0:ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc (by simp) hv
    exact (intervalIntegral.integral_sub ((uint hr t).mono_set hs) ((uint hR t).mono_set hs)).symm
  have h0 : (0:ℝ) ∈ D := by simp [D]
  have pre : ∫ u in (0:ℝ)..q, f u = 0 := by
    calc
      _ = ∫ _u in (0:ℝ)..q, (0:ℝ) := intervalIntegral.integral_congr_Ioo_of_le hq.1 (fun u hu => sub_eq_zero.mpr (hout t u ⟨hu.1.le,hu.2.le.trans hq.2⟩ hu.2.ne (fun h => hu.2.not_gt h.1)).1)
      _ = _ := by simp
  have shadow := hsh t v hv
  unfold salv at shadow
  have hs' : q*(Q m r t v-Q m R t v) ≤ q*lam*(S m r t v-S m R t v) := by
    nlinarith only [mul_le_mul_of_nonneg_left shadow hq.1]
  by_cases eq : v=q
  · subst v
    linarith only [H hq,pre,hs']
  by_cases hb : v ∈ Ioo q l
  · have mid : ∫ u in q..v, f u = (v-q)*d := by
      calc
        _ = ∫ _u in q..v, d := intervalIntegral.integral_congr_Ioo_of_le hb.1.le (fun u hu => he u ⟨hu.1,hu.2.trans hb.2⟩)
        _ = _ := by simp
    have hh := intervalIntegral.integral_add_adjacent_intervals (fi h0 hq) (fi hq hv)
    nlinarith only [H hv,pre,mid,hh,hs',congrArg (fun z => (v-q)*z) (he v hb)]
  · obtain ⟨hqeq,hseq⟩ := hout t v hv eq hb
    have hu : 0 ≤ ∫ u in (0:ℝ)..v, f u := by
      apply intervalIntegral.integral_nonneg_of_ae_restrict hv.1
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc,ae_restrict_of_ae (volume.ae_ne q)] with u hu hne
      by_cases h : u ∈ Ioo q l
      · change 0 ≤ Q m r t u-Q m R t u; rw [he u h]; exact hd
      · exact sub_nonneg.mpr (hout t u ⟨hu.1,hu.2.trans hv.2⟩ hne h).1.ge
    rw [hqeq,hseq]
    linarith only [hu,H hv]

private theorem soldMono {m : Market} {r R : Arr} (hr : good m r) (hR : good m R)
    (h : ∀ t < m.T, ∀ v ∈ D, S m r t v ≤ S m R t v) : allocationSold m r ≤ allocationSold m R := by
  unfold allocationSold
  apply Finset.sum_le_sum
  intro t ht
  have ht' := Finset.mem_range.mp ht
  have hint {b : Arr} (hh : good m b) : Integrable (fun v => S m b t v * m.f t v) (m.μ.restrict D) := by
    apply (m.f_integrable t ht').bdd_mul (wmeas hh _ t m.μ).aestronglyMeasurable (c := 1)
    filter_upwards [ae_restrict_mem (μ := m.μ) measurableSet_Icc] with v hv
    have h := wval hh (d := fun _ => 1) (by simp [D]) t hv
    simpa [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
  apply integral_mono_ae (hint hr) (hint hR)
  filter_upwards [ae_restrict_mem (μ := m.μ) measurableSet_Icc] with v hv using mul_le_mul_of_nonneg_right (h t ht' v hv) (m.f_nonneg t ht' v hv)

private theorem closedShape {m : Market} {r : Arr} (hr : two m r) {s : ℕ} {q : ℝ} (hq : q ∈ D)
    (hi : isolated (r s) q) : two m (changeR r s q q 1) ∧ HasLotteryInterval (changeR r s q q 1 s) := by
  have he x (hx : x ∈ D) : changeR r s q q 1 s x = singleStep q false x := by
    rcases lt_trichotomy x q with h|eq|h
    · simp [changeR,h.ne,singleStep,h.not_ge,(hi x hx).1 h]
    · simp [eq,changeR,singleStep]
    · simp [changeR,h.ne',singleStep,h.le,(hi x hx).2 h]
  refine ⟨?_,?_⟩
  · intro j hj
    by_cases h : j=s
    · subst j
      exact ⟨fun _ => q,fun _ => false,![1,0],fun _ => hq,by intro i;fin_cases i <;> simp,by simp [Fin.sum_univ_two],fun x hx => by simpa [Fin.sum_univ_two] using he x hx⟩
    · rw [show changeR r s q q 1 j = r j by ext v; simp [changeR,h]]
      exact hr j hj
  · rintro ⟨v,hv,h⟩
    rw [he v hv] at h
    rcases srange q false v with hh|hh <;> simp_all

private theorem closedRevenue {m : Market} {r : Arr} (hr : good m r) {s : ℕ} (q : ℝ)
    (hR : good m (changeR r s q q 1)) :
    allocationRevenue m r ≤ allocationRevenue m (changeR r s q q 1) := by
  let R := changeR r s q q 1
  have hU t v : allocationUtility m r t v = allocationUtility m R t v := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne q] with u hu _
    exact w_eq _ _ (fun j _ _ => by simp [R,changeR,hu])
  have h := penMono hr hR 0 (by
    intro t ht v hv
    have H := word hr hR hv m.δ (fun j hj => (m.δ_pos j hj).le) m.δ_antitone (by
      intro j hj; simp only [changeR,Ioo_self,mem_empty_iff_false,or_false,if_false]
      have HH := ((hr j hj).2 hv).2
      split_ifs <;> simp_all) t
    change _ ≤ Q m R t v at H
    change _ ≤ v*Q m R t v-allocationUtility m R t v-0*S m R t v
    rw [hU]
    simpa using mul_le_mul_of_nonneg_left H hv.1)
  simpa using h

private theorem closeNoSale {m : Market} {r : Arr} (hr : good m r) {s : ℕ} (hs : s < m.T) (q : ℝ)
    (hR : good m (changeR r s q q 1)) (hS : S m r (s+1) q = 1) :
    allocationSold m (changeR r s q q 1) ≤ allocationSold m r := by
  let R := changeR r s q q 1
  have H t v : S m R t v = S m r t v := by
    induction ht : m.T-t using Nat.strong_induction_on generalizing t with
    | h n ih =>
      by_cases hj : t < m.T
      · simp only [S,serviceWeight.eq_def m _ _ t v,dif_pos hj,one_mul]
        have e := ih (m.T-(t+1)) (by omega) (t+1) rfl
        change _ + _*S m R (t+1) v = _ + _*S m r (t+1) v
        rw [e]
        by_cases h : t=s ∧ v=q
        · obtain ⟨rfl,rfl⟩ := h; rw [hS];ring
        · have hh : R t v = r t v := by simp [R,changeR]; grind
          rw [hh]
      · simp [S,serviceWeight.eq_def m _ _ t v,hj]
  exact soldMono hR hr (fun t _ v _ => (H t v).le)

private theorem bandPay {m : Market} {r : Arr} (hr : good m r) {s : ℕ} (hs : s < m.T)
    {q l θ lam : ℝ} (hq : q ∈ D) (hl : l ∈ Ioc q 1) (hθ : θ ∈ D) (hi : isolated (r s) q)
    (hR : good m (changeR r s q l θ)) (hS : S m r (s+1) q < 1) (hprice : salv m r lam (s+1) q = m.δ s)
    (hconst : ∀ t < m.T, ∀ x ∈ Ioo q l, ∀ y ∈ Ioo q l, r t x = r t y) :
    allocationRevenue m r-(q*lam)*allocationSold m r ≤
      allocationRevenue m (changeR r s q l θ)-(q*lam)*allocationSold m (changeR r s q l θ) := by
  let R := changeR r s q l θ
  have out t v (hv : v ≠ q) (hb : v ∉ Ioo q l) : R t v = r t v := by simp [R,changeR,hv,hb]
  have Hout t v (hv : v ≠ q) (hb : v ∉ Ioo q l) (d : ℕ → ℝ) :
      serviceWeight m d R t v = serviceWeight m d r t v := w_eq _ _ (fun j _ _ => out j v hv hb)
  apply genericBand hr hR hq hl
  · exact fun t v _ h hb => ⟨(Hout t v h hb _).symm,(Hout t v h hb _).symm⟩
  · intro t v hv
    rcases eq_or_ne v q with heq|h
    · subst v; exact (shadowAtom r hs q l θ lam hprice t).symm.le
    · by_cases hb : v ∈ Ioo q l
      · exact shadowBand hr hs hq hb hv hi hS hprice t
      · change salv m r lam t v ≤ salv m R lam t v
        simp [salv,Q,S,Hout t v h hb]
  · intro t
    let u := (q+l)/2
    have hu : u ∈ Ioo q l := by dsimp [u];constructor <;> linarith [hl.1]
    have hud : u ∈ D := ⟨hq.1.trans hu.1.le,hu.2.le.trans hl.2⟩
    refine ⟨Q m r t u-Q m R t u,sub_nonneg.mpr ?_,?_⟩
    · apply word hR hr hud m.δ (fun _ h => (m.δ_pos _ h).le) m.δ_antitone _ t
      intro j hj
      dsimp only [changeR]
      by_cases hjs : j < s
      · simp [hjs]
      by_cases he : j = s
      · subst j
        simpa [hu,(hi u hud).2 hu.1] using hθ.2
      · simpa [hjs,he,hu] using (hr j hj).1 hq hud hu.1.le
    · intro v hv
      congr 1
      · apply w_eq
        intro j _ hj
        exact hconst j hj v hv u hu
      · apply w_eq
        intro j _ hj
        simp [R,changeR,hv,hu,hconst j hj v hv u hu]

theorem solution (m : Market) (r : ℕ → ℝ → ℝ) (hr : ∀ t < m.T, CutMixture 2 (r t))
    (s : ℕ) (hs : s < m.T) :
    ∃ R : ℕ → ℝ → ℝ, (∀ t < s, R t = r t) ∧ (∀ t < m.T, CutMixture 2 (R t)) ∧
      HasLotteryInterval (R s) ∧ allocationSold m R ≤ allocationSold m r ∧
      allocationRevenue m r ≤ allocationRevenue m R := by
  classical
  by_cases h : HasLotteryInterval (r s)
  · exact ⟨r,fun _ _ => rfl,hr,h,le_rfl,le_rfl⟩
  have hg : good m r := fun t ht => mixValid (hr t ht)
  obtain ⟨q,hq,hq1,hρ,hi⟩ := isolate (hg s hs) h
  let P := changeR r s q q 1
  have hP := closedShape hr hq hi
  have hPg : good m P := fun t ht => mixValid (hP.1 t ht)
  by_cases hcap : allocationSold m P ≤ allocationSold m r
  · exact ⟨P,fun t ht => funext (fun v => by simp [P,changeR,ht]),hP.1,hP.2,hcap,closedRevenue hg q hPg⟩
  have hS : S m r (s+1) q < 1 := by
    have hw := wval hg (d := fun _ => 1) (by simp [D]) (s+1) hq
    exact lt_of_le_of_ne hw.2 (fun he => hcap (closeNoSale hg hs q hPg he))
  let lam := (m.δ s-Q m r (s+1) q)/(1-S m r (s+1) q)
  have hprice : salv m r lam (s+1) q = m.δ s := by
    unfold salv lam
    rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hS))]
    ring
  obtain ⟨l,hl,hconst,hfold⟩ := prepare hr hq hq1
  let L (n : ℕ) := q+(l-q)*((n:ℝ)+1)⁻¹
  have hL n : L n ∈ Ioc q l := by
    have hden : (0:ℝ) < n+1 := by positivity
    have hfrac : ((n:ℝ)+1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by dsimp [L]; exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hl.1) (inv_pos.mpr hden)),
      by dsimp [L]; nlinarith only [mul_le_mul_of_nonneg_left hfrac (sub_nonneg.mpr hl.1.le)]⟩
  have hLq : Tendsto L atTop (𝓝 q) := by
    have H : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop
    simpa [L] using (tendsto_const_nhds (x := q)).add (H.const_mul (l-q))
  have shape n θ (hθ : θ ∈ D) := changedShape hr hs hq (show L n ∈ Ioc q 1 from ⟨(hL n).1,(hL n).2.trans hl.2⟩) hθ hi (hfold _ (hL n))
  have hlim := (objective_limit m (fun n => changeR r s q (L n) 1) P
    (fun n t ht => mixValid ((shape n 1 (by simp [D])).1 t ht)) (by
      intro t ht v hv
      apply tendsto_const_nhds.congr'
      rcases lt_trichotomy v q with h|he|h
      · exact Eventually.of_forall (fun n => by simp [P,changeR,h.not_gt])
      · subst v; exact Eventually.of_forall (fun n => by simp [P,changeR])
      · filter_upwards [hLq.eventually (gt_mem_nhds h)] with n hn
        simp [P,changeR,hn.not_gt])).1
  obtain ⟨n,hn⟩ := ((tendsto_order.mp hlim).1 _ (lt_of_not_ge hcap)).exists
  let u := L n
  let R := changeR r s q u
  let ρ := r s q
  have hρD : ρ ∈ D := ⟨hρ.1.le,hρ.2.le⟩
  have G (x : ℝ) (hx : x ∈ D) : good m (R x) := fun t ht => mixValid ((shape n x hx).1 t ht)
  have h1 : (1:ℝ) ∈ D := by simp [D]
  have hlower : allocationSold m (R ρ) ≤ allocationSold m r := by
    apply soldMono (G _ hρD) hg
    intro t ht v hv
    apply word (G _ hρD) hg hv (fun _ => 1) (by simp) (by simp)
    intro j hj
    change changeR r s q u ρ j v ≤ r j v
    dsimp only [changeR]
    by_cases hjs : j < s
    · simp [hjs]
    by_cases he : j = s
    · subst j
      simp only [lt_irrefl,if_false,if_true]
      split
      next h =>
        rcases h with h|h
        · rw [h]
        · exact (hg s hs).1 hq hv h.1.le
      next => exact le_rfl
    · simp only [hjs,he,if_false]
      split
      next h => exact (hg j hj).1 hq hv h.1.le
      next => exact le_rfl
  let lo := allocationSold m (R ρ)
  let start := allocationSold m r
  let top := allocationSold m (R 1)
  change start < top at hn
  change lo ≤ start at hlower
  let a := (top-start)/(top-lo)
  have hden : 0 < top-lo := by linarith
  have ha : a ∈ D := ⟨div_nonneg (sub_nonneg.mpr hn.le) hden.le, (div_le_one hden).mpr (by linarith)⟩
  let θ := a*ρ+(1-a)*1
  have hθ : θ ∈ D := by
    exact ⟨add_nonneg (mul_nonneg ha.1 hρD.1) (mul_nonneg (sub_nonneg.mpr ha.2) zero_le_one),
      by dsimp [θ]; nlinarith only [mul_le_mul_of_nonneg_left hρD.2 ha.1]⟩
  let A : Fin 2 → Arr := ![R ρ,R 1]
  let w : Fin 2 → ℝ := ![a,1-a]
  have hAff := (objective_affine m s 2 (R θ) A w (by simp [w,Fin.sum_univ_two])
    (by intro i;fin_cases i;exact G _ hρD;exact G _ h1)
    (by intro i j hj h v hv; fin_cases i <;> simp [A,R,changeR,h])
    (by intro v hv; simp [A,R,w,changeR,Fin.sum_univ_two,θ]; split_ifs <;> ring)).1
  have hstock : allocationSold m (R θ) = allocationSold m r := by
    simp only [A,w,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons] at hAff
    change allocationSold m (R θ) = a*lo+(1-a)*top at hAff
    rw [hAff]; change a*lo+(1-a)*top=start
    dsimp [a]; field_simp [ne_of_gt hden];ring
  refine ⟨R θ,fun t ht => funext (fun v => by simp [R,changeR,ht]),(shape n θ hθ).1,(shape n θ hθ).2,hstock.le,?_⟩
  have hpen := bandPay hg hs hq (show u ∈ Ioc q 1 from ⟨(hL n).1,(hL n).2.trans hl.2⟩) hθ hi (G _ hθ) hS hprice
    (fun t ht x hx y hy => hconst t ht x ⟨hx.1,hx.2.trans_le (hL n).2⟩ y ⟨hy.1,hy.2.trans_le (hL n).2⟩)
  change _ ≤ allocationRevenue m (R θ)-_*allocationSold m (R θ) at hpen
  rw [hstock] at hpen
  linarith
