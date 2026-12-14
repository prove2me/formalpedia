-- Prove2me | solution 1 for BoundedPrimeGap.radial_trial_upper_50
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T17:46:37.78315+00:00
-- url     : https://prove2.me/submissions/9f8fa48e-6f29-4e6f-9a0d-3fc103e9ad4c

import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2

open MeasureTheory Set BoundedPrimeGap
open scoped Classical

namespace Trial

private def weight {n : ℕ} (t : Fin n → ℝ) := ∑ i, t i

private theorem weight_cont (n : ℕ) : Continuous (weight (n := n)) := by
  unfold weight
  fun_prop

private theorem closed_region (R : ℝ) (n : ℕ) : IsClosed (simplex R n) := by
  change IsClosed ({t : Fin n → ℝ | ∀ i, 0 ≤ t i} ∩ {t | weight t ≤ R})
  have he : {t : Fin n → ℝ | ∀ i, 0 ≤ t i} = ⋂ i : Fin n, {t : Fin n → ℝ | 0 ≤ t i} := by ext; simp
  rw [he]
  exact (isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).inter
    (isClosed_le (weight_cont n) continuous_const)

private theorem compact_region (R : ℝ) (n : ℕ) : IsCompact (simplex R n) := by
  apply (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := fun _ => R)).of_isClosed_subset (closed_region R n)
  intro t ht
  exact ⟨ht.1, fun i => le_trans (Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ i)) ht.2⟩

private noncomputable def radial (n : ℕ) (R : ℝ) (g : ℝ → ℝ) :=
  (simplex R n).indicator (fun t => g (R - weight t))

private theorem radial_int (n : ℕ) (R : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (radial n R g) := by
  apply IntegrableOn.integrable_indicator _ (closed_region R n).measurableSet
  exact (hg.comp (continuous_const.sub (weight_cont n))).continuousOn.integrableOn_compact (compact_region R n)

private theorem weight_insert {n : ℕ} (i : Fin (n+1)) (s : ℝ) (y : Fin n → ℝ) :
    weight (i.insertNth (α := fun _ => ℝ) s y) = s + weight y := by
  simp [weight, Fin.sum_univ_succAbove _ i]

private theorem insert_region {n : ℕ} (i : Fin (n+1)) (s : ℝ) (y : Fin n → ℝ) (R : ℝ) :
    i.insertNth (α := fun _ => ℝ) s y ∈ simplex R (n+1) ↔
      y ∈ simplex R n ∧ s ∈ Icc 0 (R - weight y) := by
  change 0 ≤ i.insertNth (α := fun _ => ℝ) s y ∧ weight _ ≤ R ↔
    (0 ≤ y ∧ weight y ≤ R) ∧ 0 ≤ s ∧ s ≤ R - weight y
  rw [Fin.le_insertNth_iff, weight_insert]
  change (0 ≤ s ∧ 0 ≤ y) ∧ s + weight y ≤ R ↔ _
  constructor
  · rintro ⟨⟨hs,hy⟩,hw⟩
    exact ⟨⟨hy,by linarith⟩,hs,by linarith⟩
  · rintro ⟨⟨hy,_⟩,hs,hw⟩
    exact ⟨⟨hs,hy⟩,by linarith⟩

private theorem slice {n : ℕ} (i : Fin (n+1)) (R : ℝ) (g : ℝ → ℝ) (y : Fin n → ℝ) :
    (fun s => radial (n+1) R g (i.insertNth (α := fun _ => ℝ) s y)) =
      if y ∈ simplex R n then
        (Icc 0 (R - weight y)).indicator (fun s => g ((R - weight y) - s))
      else 0 := by
  classical
  funext s
  by_cases h : y ∈ simplex R n <;>
    simp [radial, indicator_apply, insert_region, weight_insert, h, sub_add_eq_sub_sub, sub_right_comm]

private noncomputable def prim (g : ℝ → ℝ) (z : ℝ) := ∫ s in (0:ℝ)..z, g s

private theorem slice_integral {n : ℕ} (i : Fin (n+1)) (R : ℝ) (g : ℝ → ℝ) (y : Fin n → ℝ) :
    (∫ s, radial (n+1) R g (i.insertNth (α := fun _ => ℝ) s y)) = radial n R (prim g) y := by
  classical
  rw [slice]
  by_cases h : y ∈ simplex R n
  · rw [if_pos h, radial, indicator_of_mem h, integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (show 0 ≤ R - weight y from sub_nonneg.mpr h.2),
      intervalIntegral.integral_comp_sub_left g]
    simp [prim]
  · simp [h, radial]

/-- Split off one Lebesgue coordinate. On each section the remaining slack runs
from zero to the slack of the projected point. -/
private theorem descend (n : ℕ) (R : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ t, radial (n+1) R g t) = ∫ y, radial n R (prim g) y := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  let f := radial (n+1) R g
  have hf : Integrable (f ∘ e.symm) := (he.integrable_comp_emb e.symm.measurableEmbedding).2 (radial_int _ _ hg)
  rw [← he.integral_comp' f, Measure.volume_eq_prod, integral_prod_symm]
  · exact integral_congr_ae (Filter.Eventually.of_forall fun y => slice_integral 0 R g y)
  · rwa [← Measure.volume_eq_prod]

private theorem prim_deriv {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    HasDerivAt (prim g) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable ..)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

private theorem prim_cont {g : ℝ → ℝ} (hg : Continuous g) : Continuous (prim g) :=
  continuous_iff_continuousAt.mpr fun x => (prim_deriv hg x).continuousAt

/-- Integrate the derivative of x^(n+1) H(x). Each endpoint contributes zero. -/
private theorem parts (n : ℕ) (R : ℝ) {H f : ℝ → ℝ}
    (hc : Continuous H) (hf : Continuous f) (hd : ∀ x, HasDerivAt H (-f x) x)
    (hz : H R = 0) :
    ((n:ℝ)+1) * (∫ x in (0:ℝ)..R, x^n * H x) = ∫ x in (0:ℝ)..R, x^(n+1) * f x := by
  let A (x : ℝ) := ((n:ℝ)+1) * (x^n * H x)
  let B (x : ℝ) := x^(n+1) * f x
  have ha : Continuous A := by dsimp [A]; fun_prop
  have hb : Continuous B := by dsimp [B]; fun_prop
  have hd' (x : ℝ) : HasDerivAt (fun t => t^(n+1)*H t) (A x-B x) x := by
    convert! ((hasDerivAt_pow (n+1) x).mul (hd x)) using 1
    simp [A,B]
    ring
  have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := R)
    (fun x _ => hd' x) ((ha.sub hb).intervalIntegrable ..)
  rw [intervalIntegral.integral_sub (ha.intervalIntegrable ..) (hb.intervalIntegrable ..)] at eqn
  simp only [hz, mul_zero, zero_pow (Nat.succ_ne_zero n), zero_mul, sub_zero] at eqn
  unfold A B at eqn
  rw [intervalIntegral.integral_const_mul] at eqn
  linarith

/-- The pushforward of simplex volume by the sum of the coordinates has
density x^n/n! in dimension n+1. The profile here is expressed in slack. -/
private theorem density (n : ℕ) (R : ℝ) (hR : 0 ≤ R) {g : ℝ → ℝ} (hg : Continuous g) :
    (n.factorial : ℝ) * (∫ t, radial (n+1) R g t) =
      ∫ x in (0:ℝ)..R, x^n * g (R-x) := by
  induction n generalizing g with
  | zero =>
    rw [descend 0 R hg]
    have hu : simplex R 0 = univ := by ext t; simp [simplex, hR]
    simp [radial, hu, weight, measureReal_def, volume_pi, intervalIntegral.integral_comp_sub_left, prim]
  | succ n ih =>
    rw [descend _ R hg, Nat.factorial_succ, Nat.cast_mul, mul_assoc, ih (prim_cont hg)]
    push_cast
    apply parts n R
    · exact (prim_cont hg).comp (continuous_const.sub continuous_id)
    · exact hg.comp (continuous_const.sub continuous_id)
    · intro x
      convert! (prim_deriv hg (R-x)).comp x ((hasDerivAt_id x).const_sub R) using 1
      simp
    · simp [prim]

private noncomputable abbrev outerR : ℝ := 26/25
private noncomputable abbrev innerR : ℝ := 24/25
private noncomputable abbrev c : ℝ := 49/(2*innerR)
private noncomputable abbrev L : ℝ := 49^2/(4*innerR)

/-- The weight 49*c-c^2*x controls the inner interval and remains nonnegative
out to the larger radius. The energy estimate comes from (f-c*H)^2. -/
private theorem hardy {H f : ℝ → ℝ} (hc : Continuous H) (hf : Continuous f)
    (hd : ∀ x, HasDerivAt H (-f x) x) (hz : H outerR = 0) :
    L * (∫ x in (0:ℝ)..innerR, x^48 * (H x)^2) ≤
      ∫ x in (0:ℝ)..outerR, x^49 * (f x)^2 := by
  let W (x : ℝ) := x^48 * (H x)^2
  let E (x : ℝ) := x^49 * (f x)^2
  let D (x : ℝ) := x^49 * (2*H x*f x)
  let K (x : ℝ) := (49*c-c^2*x)*W x
  have hw : Continuous W := by dsimp [W]; fun_prop
  have he : Continuous E := by dsimp [E]; fun_prop
  have hD : Continuous D := by dsimp [D]; fun_prop
  have hk : Continuous K := by dsimp [K]; fun_prop
  have hzero : (49:ℝ) * (∫ x in (0:ℝ)..outerR, W x) = ∫ x in (0:ℝ)..outerR, D x := by
    have e := parts 48 outerR (H := fun x => (H x)^2) (hc.pow 2) (show Continuous (fun x => 2*H x*f x) by fun_prop)
    apply (by norm_num [W,D] at e; exact e)
    · intro x
      convert! (hd x).pow 2 using 1
      ring
    · simp [hz]
  have hinner : (∫ x in (0:ℝ)..innerR, L*W x) ≤ ∫ x in (0:ℝ)..innerR, K x := by
    apply intervalIntegral.integral_mono_on (by norm_num [innerR])
      ((continuous_const.mul hw).intervalIntegrable ..) (hk.intervalIntegrable ..)
    intro x hx
    apply mul_le_mul_of_nonneg_right _ (by dsimp [W]; positivity)
    have h := hx.2
    norm_num [L,c,innerR] at h ⊢
    linarith
  have htail : 0 ≤ ∫ x in innerR..outerR, K x := by
    apply intervalIntegral.integral_nonneg (by norm_num [innerR,outerR])
    intro x hx
    have h := hx.2
    have hx0 : 0 ≤ x := le_trans (by norm_num [innerR] : (0:ℝ) ≤ innerR) hx.1
    apply mul_nonneg _ (by dsimp [W]; positivity)
    norm_num [c,innerR,outerR] at h ⊢
    linarith
  -- The correction integrates to zero by the integration-by-parts identity.
  have hwhole : (∫ x in (0:ℝ)..outerR, K x) ≤
      ∫ x in (0:ℝ)..outerR, E x + c*(49*W x-D x) := by
    apply intervalIntegral.integral_mono_on (by norm_num [outerR]) (hk.intervalIntegrable ..)
      ((show Continuous (fun x => E x + c*(49*W x-D x)) by fun_prop).intervalIntegrable ..)
    intro x hx
    have hsq := mul_nonneg (pow_nonneg hx.1 49) (sq_nonneg (f x-c*H x))
    dsimp [K,W,E,D]
    linarith only [hsq]
  rw [intervalIntegral.integral_add (he.intervalIntegrable ..)
    ((show Continuous (fun x => c*(49*W x-D x)) by fun_prop).intervalIntegrable ..),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((show Continuous (fun x => 49*W x) by fun_prop).intervalIntegrable ..) (hD.intervalIntegrable ..),
    intervalIntegral.integral_const_mul, hzero, sub_self, mul_zero, add_zero] at hwhole
  rw [intervalIntegral.integral_const_mul] at hinner
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := 0) (b := innerR) (c := outerR)
    (hk.intervalIntegrable ..) (hk.intervalIntegrable ..)
  change L * (∫ x in (0:ℝ)..innerR, W x) ≤ ∫ x in (0:ℝ)..outerR, E x
  linarith

private noncomputable def J (i : Fin 50) (F : (Fin 50 → ℝ) → ℝ) :=
  ∫ y in simplex innerR 49, (∫ s in Ici (0:ℝ), F (i.insertNth (α := fun _ => ℝ) s y))^2

private theorem denom {g : ℝ → ℝ} (hg : Continuous g) :
    ((49:ℕ).factorial:ℝ) * integralI (radial 50 outerR g) =
      ∫ x in (0:ℝ)..outerR, x^49 * (g (outerR-x))^2 := by
  have eqn : (fun t => (radial 50 outerR g t)^2) = radial 50 outerR (fun z => (g z)^2) := by
    funext t
    by_cases ht : t ∈ simplex outerR 50 <;> simp [radial,ht]
  rw [integralI, eqn]
  exact density 49 outerR (by norm_num [outerR]) (hg.pow 2)

private theorem numerator {g : ℝ → ℝ} (hg : Continuous g) (i : Fin 50) :
    ((48:ℕ).factorial:ℝ) * J i (radial 50 outerR g) =
      ∫ x in (0:ℝ)..innerR, x^48 * (prim g (outerR-x))^2 := by
  let p (z : ℝ) := (prim g ((outerR-innerR)+z))^2
  have hp : Continuous p := ((prim_cont hg).comp (continuous_const.add continuous_id)).pow 2
  have eqn : J i (radial 50 outerR g) = ∫ t, radial 49 innerR p t := by
    conv_rhs => unfold radial
    rw [integral_indicator (closed_region _ _).measurableSet]
    apply setIntegral_congr_fun (closed_region _ _).measurableSet
    intro y hy
    have hy' : y ∈ simplex outerR 49 := ⟨hy.1,le_trans hy.2 (by norm_num [innerR,outerR])⟩
    change (∫ s in Ici (0:ℝ), radial 50 outerR g (i.insertNth (α := fun _ => ℝ) s y))^2 = p (innerR - weight y)
    rw [slice (n := 49) i outerR g y, if_pos hy', setIntegral_indicator measurableSet_Icc,
      inter_eq_right.mpr Icc_subset_Ici_self, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (show 0 ≤ outerR-weight y from sub_nonneg.mpr hy'.2),
      intervalIntegral.integral_comp_sub_left g]
    simp [p,prim,sub_add_sub_cancel]
  rw [eqn,density 48 innerR (by norm_num [innerR]) hp]
  simp [p,sub_add_sub_cancel]

private theorem barrier {g : ℝ → ℝ} (hg : Continuous g) :
    (∑ i : Fin 50, J i (radial 50 outerR g)) ≤ (192/49 : ℝ) * integralI (radial 50 outerR g) := by
  let H (x : ℝ) := prim g (outerR-x)
  let f (x : ℝ) := g (outerR-x)
  have hd (x : ℝ) : HasDerivAt H (-f x) x := by
    convert! (prim_deriv hg (outerR-x)).comp x ((hasDerivAt_id x).const_sub outerR) using 1
    simp [f]
  have h := hardy ((prim_cont hg).comp (continuous_const.sub continuous_id))
    (hg.comp (continuous_const.sub continuous_id)) hd (by simp [prim])
  change L * (∫ x in (0:ℝ)..innerR, x^48 * (prim g (outerR-x))^2) ≤
    ∫ x in (0:ℝ)..outerR, x^49 * (g (outerR-x))^2 at h
  rw [← denom hg] at h
  have each (i : Fin 50) : J i (radial 50 outerR g) ≤ (192/49/50:ℝ) * integralI (radial 50 outerR g) := by
    rw [← numerator hg i] at h
    norm_num [L,innerR,Nat.factorial] at h
    linarith only [h]
  calc
    _ ≤ ∑ _i : Fin 50, (192/49/50:ℝ) * integralI (radial 50 outerR g) := Finset.sum_le_sum (fun i _ => each i)
    _ = _ := by simp; ring

end Trial

theorem solution :
    ∀ g : ℝ → ℝ, Continuous g →
      let F := (simplex (26/25) 50).indicator
        (fun t : Fin 50 → ℝ => g (26/25 - ∑ j, t j))
      (∑ i : Fin 50, ∫ y in simplex (24/25) 49,
        (∫ s in Ici (0:ℝ), F (i.insertNth (α := fun _ => ℝ) s y))^2)
        ≤ (192/49 : ℝ) * integralI F := by
  intro g hg
  exact Trial.barrier hg
