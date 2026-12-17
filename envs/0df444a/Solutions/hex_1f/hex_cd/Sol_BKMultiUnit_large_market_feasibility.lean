-- Prove2me | solution 1 for BKMultiUnit.large_market_feasibility
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:24:48.946797+00:00
-- url     : https://prove2.me/submissions/e15b5466-ae09-4609-bcad-c10e62963d31

import Theorems.hex_08.hex_c5.Thm_BKMultiUnit_asymptotic_threshold_obstruction
import Theorems.hex_4c.hex_70.Thm_BKMultiUnit_asymptotic_threshold_suffices
import Theorems.hex_64.hex_9b.Thm_BKMultiUnit_truncExp_model
import Theorems.hex_c3.hex_01.Thm_BKMultiUnit_truncGP_model
import Mathlib

open BKMultiUnit MeasureTheory Set Filter
open scoped ENNReal Topology

private noncomputable def floorQ (l : ℝ) := if l=0 then 1/Real.exp 1 else (1-l)^(1/l)
private noncomputable def coeff (l a : ℝ) := if l=0 then Real.log a/a else (a^l-1)/a
private noncomputable def peak (l : ℝ) := if l=0 then 1/Real.exp 1 else l*(1-l)^((1-l)/l)
private noncomputable def factor (l b z : ℝ) := if l=0 then Real.exp (b*z) else (1+b*z)^(1/l)
private def adm (l a : ℝ) := 1 ≤ a ∧ (l=0 → a ≤ Real.exp 1) ∧ (0<l → l<1 → a ≤ (1-l)^(-1/l))
private noncomputable def model (l a : ℝ) := if l=0 then truncExp a else truncGP l a
private noncomputable def rate (l α σ Γ : ℝ) :=
  if floorQ l ≤ α then max (σ*factor l (peak l) (Γ/σ)-1) 0 else 0

private lemma floor_bounds {l : ℝ} (hl : l ∈ Icc (0:ℝ) 1) : floorQ l ∈ Icc (0:ℝ) 1 := by
  unfold floorQ
  split
  · exact ⟨by positivity,(div_le_one (Real.exp_pos 1)).mpr (Real.one_le_exp (by norm_num))⟩
  · exact ⟨Real.rpow_nonneg (sub_nonneg.mpr hl.2) _,Real.rpow_le_one (sub_nonneg.mpr hl.2) (by linarith [hl.1]) (by positivity [hl.1])⟩

private lemma peak_nn {l : ℝ} (hl : l ∈ Icc (0:ℝ) 1) : 0 ≤ peak l := by
  unfold peak; split
  · positivity
  · exact mul_nonneg hl.1 (Real.rpow_nonneg (sub_nonneg.mpr hl.2) _)

private lemma coeff_nn {l a : ℝ} (hl : 0 ≤ l) (ha : 1 ≤ a) : 0 ≤ coeff l a := by
  unfold coeff; split
  · exact div_nonneg (Real.log_nonneg ha) (by linarith)
  · exact div_nonneg (sub_nonneg.mpr (Real.one_le_rpow ha hl)) (by linarith)

private lemma factor_pos {l b z : ℝ} (hb : 0 ≤ b) (hz : 0 ≤ z) : 0 < factor l b z := by
  unfold factor; split
  · exact Real.exp_pos _
  · exact Real.rpow_pos_of_pos (by nlinarith only [mul_nonneg hb hz]) _

private lemma factor_mono {l b B z : ℝ} (hl : 0 ≤ l) (hb : 0 ≤ b) (h : b ≤ B) (hz : 0 ≤ z) :
    factor l b z ≤ factor l B z := by
  unfold factor; split
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hz)
  · exact Real.rpow_le_rpow (by nlinarith only [mul_nonneg hb hz]) (by linarith only [mul_le_mul_of_nonneg_right h hz]) (by positivity)

private lemma factor_cont (l b : ℝ) (hl : 0 ≤ l) : Continuous (factor l b) := by
  unfold factor; split <;> fun_prop (disch := positivity)

private lemma gp_end {l : ℝ} (hl : 0 < l) (h1 : l < 1) :
    let A := (1-l)^(-1/l)
    1 ≤ A ∧ A^l = 1/(1-l) ∧ 1/A = floorQ l ∧ coeff l A = peak l := by
  intro A
  have hh : 0 < 1-l := sub_pos.mpr h1
  have ha : 0 < A := Real.rpow_pos_of_pos hh _
  have hAp : A^l = 1/(1-l) := by
    rw [show A=(1-l)^(-1/l) from rfl,← Real.rpow_mul hh.le,show -1/l*l=-1 by field_simp [hl.ne'],Real.rpow_neg_one,one_div]
  have hi' : 1/A = (1-l)^(1/l) := by
    dsimp [A]; rw [show -1/l= -(1/l) by ring,Real.rpow_neg hh.le,one_div,inv_inv]
  have hpow : (1-l)^((1-l)/l) = (1-l)^(1/l)/(1-l) := by
    rw [show (1-l)/l=1/l-1 by field_simp [hl.ne'],Real.rpow_sub hh,Real.rpow_one]
  refine ⟨Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh (by linarith) (div_nonpos_of_nonpos_of_nonneg (by norm_num) hl.le),hAp,?_,?_⟩
  · simpa [floorQ,hl.ne'] using hi'
  · rw [coeff,if_neg hl.ne',peak,if_neg hl.ne',hAp,hpow,← hi']
    field_simp; ring

private lemma gp_increasing {l A : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (hA : 1 ≤ A) (hbound : (1-l)*A^l ≤ 1) :
    MonotoneOn (fun a : ℝ => (a^l-1)/a) (Icc 1 A) := by
  have der (a : ℝ) (ha : 0 < a) :
      HasDerivAt (fun u : ℝ => (u^l-1)/u) ((1-(1-l)*a^l)/a^2) a := by
    apply ((((hasDerivAt_id a).rpow_const (p := l) (Or.inl ha.ne')).sub_const 1).div (hasDerivAt_id a) ha.ne').congr_deriv
    dsimp; rw [Real.rpow_sub ha,Real.rpow_one]; field_simp; ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..) (fun a ha => (der a (by linarith [ha.1])).continuousAt.continuousWithinAt)
    (fun a ha => (der a (by have := interior_subset ha; linarith [this.1])).hasDerivWithinAt)
  intro a ha
  have h : a ∈ Icc 1 A := interior_subset ha
  exact div_nonneg (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [h.1]) h.2 hl.le) (sub_nonneg.mpr hl1)).trans hbound)) (sq_nonneg _)

private lemma bounds {l a : ℝ} (hl : l ∈ Icc (0:ℝ) 1) (ha : adm l a) :
    floorQ l ≤ 1/a ∧ coeff l a ≤ peak l := by
  have ha0 : 0 < a := by linarith [ha.1]
  by_cases h : l=0
  · subst l
    simp only [floorQ,coeff,peak,if_true]
    refine ⟨one_div_le_one_div_of_le ha0 (ha.2.1 rfl),?_⟩
    have H := Real.mul_exp_neg_le_exp_neg_one (Real.log a)
    simpa [Real.exp_neg,Real.exp_log ha0,div_eq_mul_inv] using H
  · have hlp := lt_of_le_of_ne hl.1 (Ne.symm h)
    rcases hl.2.lt_or_eq with hlt|rfl
    · let A := (1-l)^(-1/l)
      obtain ⟨hA,hpow,hi,hcoeff⟩ := gp_end hlp hlt
      have haA := ha.2.2 hlp hlt
      refine ⟨hi ▸ one_div_le_one_div_of_le ha0 haA,?_⟩
      rw [← hcoeff,coeff,coeff,if_neg h,if_neg h]
      apply gp_increasing hlp hl.2 hA _ ⟨ha.1,haA⟩ ⟨hA,le_rfl⟩ haA
      rw [hpow]; field_simp [sub_ne_zero.mpr hlt.ne']; exact le_rfl
    · norm_num [floorQ,coeff,peak]; constructor
      · positivity
      · exact (div_le_one ha0).mpr (by linarith)

private lemma model_tail {l a z : ℝ} (hl : l ∈ Icc (0:ℝ) 1) (ha : adm l a) (hz : 0 ≤ z) :
    (model l a).real (Ici z) = if z ≤ a then 1/factor l (coeff l a) z else 0 := by
  by_cases h : l=0
  · subst l
    rw [model,if_pos rfl,measureReal_def,(truncExp_model a ⟨ha.1,ha.2.1 rfl⟩).2.2 z hz]
    split_ifs with hza
    · simp [factor,coeff,neg_mul,Real.exp_neg,one_div,ENNReal.toReal_ofReal (Real.exp_pos _).le] <;> positivity
    · simp
  · have hlp := lt_of_le_of_ne hl.1 (Ne.symm h)
    rw [model,if_neg h,measureReal_def,(truncGP_model l a ⟨hlp,hl.2⟩ ha.1 (ha.2.2 hlp)).2.2 z hz]
    have hnn : 0 ≤ ((a^l-1)/a)*z+1 := by
      have hh := coeff_nn hl.1 ha.1
      simp only [coeff,if_neg h] at hh; nlinarith only [mul_nonneg hh hz]
    split_ifs with hza
    · rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _),show -1/l= -(1/l) by ring,Real.rpow_neg hnn]
      simp [factor,coeff,h,one_div,add_comm]
    · simp

private lemma rate_nn (l α σ Γ : ℝ) : 0 ≤ rate l α σ Γ := by
  unfold rate; split <;> simp

private lemma ceil_ratio (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ => (⌈c*n⌉₊:ℝ)/n) atTop (𝓝 c) :=
  (tendsto_nat_ceil_mul_div_atTop hc).comp tendsto_natCast_atTop_atTop

private lemma rounded_ratio {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    Tendsto (fun n : ℕ => (⌈β*(⌈α*n⌉₊:ℝ)⌉₊:ℝ)/n) atTop (𝓝 (β*α)) := by
  have hm := (ceil_ratio α hα).const_mul β
  have hm' : Tendsto (fun n : ℕ => β*(⌈α*n⌉₊:ℝ)/n) atTop (𝓝 (β*α)) := by simpa [mul_div_assoc] using hm
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hm' (by simpa using hm'.add (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)))
  · exact Eventually.of_forall fun n => div_le_div_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg n)
  · filter_upwards with n
    rw [← one_div,← add_div]
    exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (mul_nonneg hβ (Nat.cast_nonneg _))).le (Nat.cast_nonneg n)

private lemma upper {l α Γ β x : ℝ} (hl : l ∈ Icc (0:ℝ) 1) (hα : α ∈ Ioc (0:ℝ) 1)
    (hΓ : Γ ∈ Ioo (0:ℝ) 1) (hβ : β ∈ Icc Γ 1) (hx : rate l α (β*α) Γ < x) :
    ∀ᶠ n : ℕ in atTop, ∀ μ ∈ lambdaRegClass l, ENNReal.ofReal Γ * revOPT ⌈α*n⌉₊ n μ ≤
      revVCG ⌈β*(⌈α*n⌉₊:ℝ)⌉₊ (n+⌈x*n⌉₊) μ := by
  let σ := β*α
  let q := σ/(1+x)
  let B := peak l
  have hβ0 := hΓ.1.trans_le hβ.1
  have hσ := mul_pos hβ0 hα.1
  have hx0 := (rate_nn ..).trans_lt hx
  have hh : 0 < 1+x := by linarith
  have hσα : σ ≤ α := by dsimp [σ]; nlinarith only [mul_le_mul_of_nonneg_right hβ.2 hα.1.le]
  have hq : q < σ := (div_lt_iff₀ hh).mpr (by change σ < σ*(1+x); nlinarith only [mul_pos hσ hx0])
  have hq0 : 0 < q := div_pos hσ hh
  have hBn : 0 ≤ B := peak_nn hl
  have hroom (p₀ : ℝ) (hr : (if Γ < β then q else σ) < p₀) :
      Γ*α < σ ∨ σ < α ∧ σ < p₀ := by
    by_cases h : Γ < β
    · exact Or.inl (mul_lt_mul_of_pos_right h hα.1)
    · have hb : β=Γ := le_antisymm (le_of_not_gt h) hβ.1
      right; refine ⟨?_,by simpa [h] using hr⟩
      dsimp [σ]; rw [hb]; nlinarith only [mul_lt_mul_of_pos_right hΓ.2 hα.1]
  have hrs : q ≤ (if Γ < β then q else σ) := by split <;> first | exact le_rfl | exact hq.le
  have hnat : ∀ᶠ n : ℕ in atTop, ⌈β*(⌈α*n⌉₊:ℝ)⌉₊ ≤ ⌈α*n⌉₊ ∧ ⌈α*n⌉₊ ≤ n ∧ Γ*(⌈α*n⌉₊:ℝ) ≤ ⌈β*(⌈α*n⌉₊:ℝ)⌉₊ :=
    Eventually.of_forall fun n => ⟨Nat.ceil_le.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hβ.2 (Nat.cast_nonneg ⌈α*n⌉₊ : 0 ≤ (⌈α*n⌉₊:ℝ))]),
      Nat.ceil_le.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hα.2 (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]),
      (mul_le_mul_of_nonneg_right hβ.1 (Nat.cast_nonneg _)).trans (Nat.le_ceil _)⟩
  suffices H : ∃ p₀ b z : ℝ, p₀ ≤ 1 ∧ (if Γ < β then q else σ) < p₀ ∧ q < b ∧
      0 < z ∧ Γ < σ*z ∧ ∀ a, adm l a → p₀ ≤ 1/a ∨ b ≤ (model l a).real (Ici z) by
    obtain ⟨p₀,b,z,hp1,hpc,hb,hz,hz',hF⟩ := H
    exact asymptotic_threshold_suffices l hl ⟨hΓ.1,hΓ.2.le⟩ hσ hx0.le hp1 (hrs.trans_lt hpc)
      (hroom p₀ hpc) hb hz hz' _ _ _ (ceil_ratio α hα.1.le) (rounded_ratio hα.1.le hβ0.le) (ceil_ratio x hx0.le)
      hnat (fun a ha he hg => hF a ⟨ha,he,hg⟩)
  by_cases hcut : floorQ l ≤ α
  · have hcost : σ*factor l B (Γ/σ) < 1+x := by
      have H : max (σ*factor l B (Γ/σ)-1) 0 < x := by simpa [rate,hcut,B,σ] using hx
      linarith [le_max_left (σ*factor l B (Γ/σ)-1) 0]
    have hFpos := factor_pos (l := l) hBn (div_nonneg hΓ.1.le hσ.le)
    have hsurv : q < 1/factor l B (Γ/σ) := by
      apply (div_lt_div_iff₀ hh hFpos).mpr; simpa using hcost
    have hclip : (if Γ < β then q else σ) < min 1 (σ/Γ) := by
      by_cases h : Γ < β
      · rw [if_pos h]; apply lt_min (hq.trans_le (hσα.trans hα.2))
        apply (lt_div_iff₀ hΓ.1).mpr
        exact (by nlinarith only [hq,mul_lt_mul_of_pos_left hΓ.2 hq0])
      · rw [if_neg h]; have hslt := ((hroom (σ+1) (by simp [h])).resolve_left (by dsimp [σ]; have := le_of_not_gt h; nlinarith only [mul_le_mul_of_nonneg_right this hα.1.le])).1
        exact lt_min (hslt.trans_le hα.2) ((lt_div_iff₀ hΓ.1).mpr (by nlinarith only [mul_lt_mul_of_pos_left hΓ.2 hσ]))
    obtain ⟨p₀,hp₀,hpmin⟩ := exists_between hclip
    have hp0 := hq0.trans_le (hrs.trans hp₀.le)
    have hzc : Γ/σ < 1/p₀ := (div_lt_div_iff₀ hσ hp0).mpr (by
      have := (lt_div_iff₀ hΓ.1).mp (hpmin.trans_le (min_le_right ..)); linarith only [this,le_of_eq (mul_comm Γ p₀)])
    have hcont : ContinuousAt (fun z => 1/factor l B z) (Γ/σ) := continuousAt_const.div (factor_cont l B hl.1).continuousAt hFpos.ne'
    have hnear : ∀ᶠ z in 𝓝[>] (Γ/σ), q < 1/factor l B z :=
      mem_nhdsWithin_of_mem_nhds (hcont.tendsto.eventually_const_lt hsurv)
    have hcNear : ∀ᶠ z in 𝓝[>] (Γ/σ), z < 1/p₀ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hzc)
    have hgtNear : ∀ᶠ z in 𝓝[>] (Γ/σ), Γ/σ < z := self_mem_nhdsWithin
    obtain ⟨z,hzSur,hzCap,hzgt⟩ := (hnear.and (hcNear.and hgtNear)).exists
    have hz0 : 0 < z := (div_pos hΓ.1 hσ).trans hzgt
    refine ⟨p₀,_,z,hpmin.le.trans (min_le_left ..),hp₀,hzSur,hz0,by rw [mul_comm σ]; exact (div_lt_iff₀ hσ).mp hzgt,?_⟩
    intro a ha
    by_cases hp : p₀ ≤ 1/a
    · exact Or.inl hp
    · right
      have ha0 : 0 < a := by linarith [ha.1]
      have haz : z ≤ a := by
        have h : 1/a < p₀ := lt_of_not_ge hp
        have h' : 1/p₀ < a := (div_lt_iff₀ hp0).mpr (by simpa [mul_comm] using (div_lt_iff₀ ha0).mp h)
        exact (show z < 1/p₀ from hzCap).le.trans h'.le
      rw [model_tail hl ha hz0.le,if_pos haz]
      exact one_div_le_one_div_of_le (factor_pos (coeff_nn hl.1 ha.1) hz0.le) (factor_mono hl.1 (coeff_nn hl.1 ha.1) (bounds hl ha).2 hz0.le)
  · have H : (if Γ < β then q else σ) < floorQ l := by split <;> linarith [lt_of_not_ge hcut]
    refine ⟨floorQ l,q+1,Γ/σ+1,(floor_bounds hl).2,H,by linarith,by linarith [div_pos hΓ.1 hσ],?_,fun a ha => Or.inl (bounds hl ha).1⟩
    rw [mul_add,mul_div_cancel₀ _ hσ.ne',mul_one]; linarith

private lemma cost_monotone {l b y σ : ℝ} (hl : 0 ≤ l) (hb : 0 ≤ b) (hy : 0 ≤ y) (hσ : 0 < σ)
    (hpeak : (if l=0 then b else b*(1/l-1))*y ≤ σ) :
    MonotoneOn (fun u : ℝ => u*factor l b (y/u)) (Ici σ) := by
  let c := b*y
  have hc : 0 ≤ c := mul_nonneg hb hy
  by_cases hz : l=0
  · simp only [factor,if_pos hz] at *
    have der (u : ℝ) (hu : 0 < u) : HasDerivAt (fun v : ℝ => v*Real.exp (b*(y/v)))
        (Real.exp (c/u)*(1-c/u)) u := by
      have H := (hasDerivAt_id u).mul ((((hasDerivAt_const u y).div (hasDerivAt_id u) hu.ne').const_mul b).exp)
      apply H.congr_deriv; dsimp [c]; rw [mul_div_assoc]; field_simp; ring
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) (fun u hu => (der u (hσ.trans_le hu)).continuousAt.continuousWithinAt)
      (fun u hu => (der u (hσ.trans_le (interior_subset hu))).hasDerivWithinAt)
    intro u hu
    have hus : σ ≤ u := interior_subset hu
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr ((div_le_one (hσ.trans_le hus)).mpr (hpeak.trans hus)))
  · simp only [factor,if_neg hz] at *
    have der (u : ℝ) (hu : 0 < u) : HasDerivAt (fun v : ℝ => v*(1+b*(y/v))^(1/l))
        ((1+c/u)^(1/l-1)*(1-(c/u)*(1/l-1))) u := by
      have hv : 0 < 1+b*(y/u) := by nlinarith only [mul_nonneg hb (div_nonneg hy hu.le)]
      have H := (hasDerivAt_id u).mul (((((hasDerivAt_const u y).div (hasDerivAt_id u) hu.ne').const_mul b).const_add 1).rpow_const (p := 1/l) (Or.inl (by simpa [add_comm] using hv.ne')))
      apply H.congr_deriv
      dsimp [c]; rw [mul_div_assoc]
      rw [Real.rpow_sub_one hv.ne']
      field_simp [hz,hu.ne',hv.ne']; ring
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) (fun u hu => (der u (hσ.trans_le hu)).continuousAt.continuousWithinAt)
      (fun u hu => (der u (hσ.trans_le (interior_subset hu))).hasDerivWithinAt)
    intro u hu
    have hus : σ ≤ u := interior_subset hu
    have hu0 := hσ.trans_le hus
    refine mul_nonneg (Real.rpow_nonneg (by nlinarith only [div_nonneg hc hu0.le] : 0 ≤ 1+c/u) _) ?_
    apply sub_nonneg.mpr
    rw [div_mul_eq_mul_div,div_le_one hu0]
    dsimp [c]; nlinarith only [hpeak.trans hus]

private lemma peak_at_floor {l : ℝ} (hl : l ∈ Icc (0:ℝ) 1) :
    (if l=0 then peak l else peak l*(1/l-1)) = floorQ l := by
  by_cases hz : l=0
  · simp [hz,peak,floorQ]
  · simp only [if_neg hz,peak,floorQ]
    have hp := lt_of_le_of_ne hl.1 (Ne.symm hz)
    have he : (1-l)/l+1=1/l := by field_simp; ring
    have hr := Real.rpow_add_one' (sub_nonneg.mpr hl.2) (y := (1-l)/l) (by rw [he]; positivity)
    rw [he] at hr
    rw [hr]; field_simp <;> ring

private lemma witness {l α σ Γ x : ℝ} (hl : l ∈ Icc (0:ℝ) 1) (hα : α ∈ Ioc (0:ℝ) 1)
    (hΓ : 0 < Γ) (hσ : 0 < σ) (hbase : Γ*α ≤ σ) (hx : 0 ≤ x) (hxl : x < rate l α σ Γ) :
    ∃ a y η : ℝ, adm l a ∧ 1/a ≤ α ∧ 0 < y ∧ y < Γ ∧ 0 < η ∧
      ∀ u ∈ Icc σ 1, (model l a).real (Ici (y/u)) ≤ u/(1+x+η) := by
  have hcut : floorQ l ≤ α := by by_contra h; simpa [rate,h,hx.not_gt] using hxl
  have hcost : 1+x < σ*factor l (peak l) (Γ/σ) := by
    rw [rate,if_pos hcut,lt_max_iff] at hxl
    linarith [hxl.resolve_right hx.not_gt]
  have hcont : Continuous (fun t : ℝ => σ*factor l (peak l) (t/σ)) := continuous_const.mul ((factor_cont _ _ hl.1).comp (continuous_id.div_const σ))
  have hnear : ∀ᶠ y in 𝓝[<] Γ, 1+x < σ*factor l (peak l) (y/σ) := mem_nhdsWithin_of_mem_nhds (hcont.continuousAt.tendsto.eventually_const_lt hcost)
  have hy0 : ∀ᶠ y in 𝓝[<] Γ, 0 < y := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hΓ)
  have hyg : ∀ᶠ y in 𝓝[<] Γ, y < Γ := self_mem_nhdsWithin
  obtain ⟨y,hyc,hy,hyΓ⟩ := (hnear.and (hy0.and hyg)).exists
  have hneed : ∃ a, adm l a ∧ 1/a ≤ α ∧ 1+x < σ*factor l (coeff l a) (y/σ) ∧
        (if l=0 then coeff l a else coeff l a*(1/l-1))*y ≤ σ := by
    by_cases h1 : l=1
    · subst l
      have hlin (b : ℝ) : σ*factor 1 b (y/σ) = σ+b*y := by norm_num [factor]; field_simp <;> ring
      norm_num [peak,hlin] at hyc
      obtain ⟨a,ha⟩ := exists_gt (max (max (1:ℝ) (1/α)) (y/(σ+y-(1+x))))
      have ha1 := (le_max_left (1:ℝ) (1/α)).trans ((le_max_left ..).trans ha.le)
      have ha0 : 0 < a := by linarith
      have hal : 1/a ≤ α := (div_le_iff₀ ha0).mpr (by
        have hh : 1/α ≤ a := (le_max_right (1:ℝ) _).trans ((le_max_left ..).trans ha.le)
        nlinarith only [(div_le_iff₀ hα.1).mp hh])
      have hg : y/(σ+y-(1+x)) < a := (le_max_right ..).trans_lt ha
      have hh := (div_lt_iff₀ (by linarith : 0 < σ+y-(1+x))).mp hg
      refine ⟨a,⟨ha1,by norm_num,by norm_num⟩,hal,?_,by norm_num; exact hσ.le⟩
      rw [hlin,coeff]; norm_num
      rw [← sub_pos]; field_simp; nlinarith only [hh]
    · have H : ∃ a, adm l a ∧ 1/a = floorQ l ∧ coeff l a = peak l := by
        by_cases h0 : l=0
        · subst l
          exact ⟨Real.exp 1,⟨Real.one_le_exp (by norm_num),fun _ => le_rfl,by simp⟩,by simp [floorQ],by simp [coeff,peak]⟩
        · have hlp := lt_of_le_of_ne hl.1 (Ne.symm h0)
          have hlt := lt_of_le_of_ne hl.2 h1
          obtain ⟨ha,_,hi,hh⟩ := gp_end hlp hlt
          exact ⟨_,⟨ha,fun h => (h0 h).elim,fun _ _ => le_rfl⟩,hi,hh⟩
      obtain ⟨a,ha,hi,hc⟩ := H
      refine ⟨a,ha,hi ▸ hcut,hc ▸ hyc,?_⟩
      rw [hc,peak_at_floor hl]
      nlinarith only [mul_le_mul hcut hyΓ.le hy.le hα.1.le,hbase]
  obtain ⟨a,ha,hp,hc,hpeak⟩ := hneed
  let η := (σ*factor l (coeff l a) (y/σ)-(1+x))/2
  have hη : 0 < η := by dsimp [η]; linarith
  refine ⟨a,y,η,ha,hp,hy,hyΓ,hη,fun u hu => ?_⟩
  have hu0 := hσ.trans_le hu.1
  have hz := div_pos hy hu0
  have hf := factor_pos (l := l) (coeff_nn hl.1 ha.1) hz.le
  rw [model_tail hl ha hz.le]
  split_ifs
  · apply (div_le_div_iff₀ hf (by linarith : 0 < 1+x+η)).mpr
    have H := cost_monotone hl.1 (coeff_nn hl.1 ha.1) hy.le hσ hpeak (Set.self_mem_Ici (a := σ)) (show u ∈ Ici σ from hu.1) hu.1
    dsimp only at H; dsimp [η]; nlinarith only [hc,H]
  · exact div_nonneg hu0.le (by linarith)

private lemma extreme_data {l a : ℝ} (hl : l ∈ Icc (0:ℝ) 1) (ha : adm l a) :
    let T := model l a
    T ∈ lambdaRegClass l ∧ IsMonopolyReserve T a ∧ (∀ᵐ v ∂T, v ≤ a) ∧ T.real (Ici a)=1/a := by
  have h0 : 0 < a := by linarith [ha.1]
  have hprob : (model l a ∈ lambdaRegClass l ∧ IsMonopolyReserve (model l a) a) ∧
      (∀ v, a<v → model l a (Ici v)=0) ∧ (model l a).real (Ici a)=1/a := by
    by_cases h : l=0
    · subst l; simp only [model,if_true]
      obtain ⟨hv,hr,ht⟩ := truncExp_model _ ⟨ha.1,ha.2.1 rfl⟩
      refine ⟨⟨hv,hr⟩,fun v hh => by rw [ht _ (h0.trans hh).le,if_neg hh.not_ge],?_⟩
      rw [measureReal_def,ht a h0.le,if_pos le_rfl,neg_mul,div_mul_cancel₀ _ h0.ne',Real.exp_neg,Real.exp_log h0,ENNReal.toReal_ofReal (inv_nonneg.mpr h0.le),one_div]
    · simp only [model,if_neg h]
      have hp := lt_of_le_of_ne hl.1 (Ne.symm h)
      obtain ⟨hv,hr,ht⟩ := truncGP_model l a ⟨hp,hl.2⟩ ha.1 (ha.2.2 hp)
      refine ⟨⟨hv,hr⟩,fun v hh => by rw [ht _ (h0.trans hh).le,if_neg hh.not_ge],?_⟩
      rw [measureReal_def,ht a h0.le,if_pos le_rfl,div_mul_cancel₀ _ h0.ne',sub_add_cancel,← Real.rpow_mul h0.le,
        show l*(-1/l)=-1 by field_simp [hp.ne'],Real.rpow_neg_one,ENNReal.toReal_ofReal (inv_nonneg.mpr h0.le),one_div]
  exact ⟨hprob.1.1,hprob.1.2,(ae_le_const_iff_forall_gt_measure_zero id a).mpr hprob.2.1,hprob.2.2⟩

theorem solution (l α Γ β : ℝ) (hl : l ∈ Icc (0:ℝ) 1) (hα : α ∈ Ioc (0:ℝ) 1)
    (hΓ : Γ ∈ Ioo (0:ℝ) 1) (hβ : β ∈ Icc Γ 1) :
    let σ := β*α
    let p := if l=0 then 1/Real.exp 1 else (1-l)^(1/l)
    let B := if l=0 then 1/Real.exp 1 else l*(1-l)^((1-l)/l)
    let L := if p ≤ α then max (σ*(if l=0 then Real.exp (B*(Γ/σ)) else (1+B*(Γ/σ))^(1/l))-1) 0 else 0
    (∀ x : ℝ, L < x → ∀ᶠ n : ℕ in atTop, ∀ μ ∈ lambdaRegClass l,
      ENNReal.ofReal Γ * revOPT ⌈α*n⌉₊ n μ ≤ revVCG ⌈β*(⌈α*n⌉₊:ℝ)⌉₊ (n+⌈x*n⌉₊) μ) ∧
    (∀ x : ℝ, 0 ≤ x → x < L → ∃ μ ∈ lambdaRegClass l,
      ∀ᶠ n : ℕ in atTop, ∀ m s k : ℕ, α*n ≤ m → m ≤ n → σ*n ≤ s → s ≤ n → (k:ℝ) ≤ x*n →
        ¬ ENNReal.ofReal Γ * revOPT m n μ ≤ revVCG s (n+k) μ) := by
  intro σ p B L
  refine ⟨fun x hx => upper hl hα hΓ hβ hx,?_⟩
  intro x hx hxL
  have hσ := mul_pos (hΓ.1.trans_le hβ.1) hα.1
  obtain ⟨a,y,η,ha,hp,hy,hyΓ,hη,ht⟩ := witness hl hα hΓ.1 hσ (mul_le_mul_of_nonneg_right hβ.1 hα.1.le) hx hxL
  obtain ⟨hT,hr,hb,hat⟩ := extreme_data hl ha
  let _ := hT.1.1
  exact ⟨model l a,hT,asymptotic_threshold_obstruction _ (by linarith [ha.1] : 0 < a) hb hat hr hp hσ hx hη hy hyΓ ht⟩
