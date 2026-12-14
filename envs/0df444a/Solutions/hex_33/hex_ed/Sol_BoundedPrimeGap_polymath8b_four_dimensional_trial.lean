-- Prove2me | solution 1 for BoundedPrimeGap.polymath8b_four_dimensional_trial
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T17:37:02.983896+00:00
-- url     : https://prove2.me/submissions/dc9d083c-7bb7-4b70-a346-4041e7a2aa36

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

private abbrev Terms := List (ℝ × ℕ)

/-- A list of coefficient and exponent pairs represents a univariate polynomial. -/
private def polynomial : Terms → ℝ → ℝ
  | [], _ => 0
  | (c,m) :: ts, x => c*x^m + polynomial ts x

private noncomputable def primitiveTerms : Terms → Terms
  | [] => []
  | (c,m) :: ts => (c / (m+1), m+1) :: primitiveTerms ts

private theorem poly_cont (ts : Terms) : Continuous (polynomial ts) := by
  induction ts with
  | nil => exact continuous_const
  | cons h ts ih =>
    rcases h with ⟨c,m⟩
    exact (continuous_const.mul (continuous_id.pow m)).add ih

private theorem poly_prim (ts : Terms) : prim (polynomial ts) = polynomial (primitiveTerms ts) := by
  funext x
  induction ts with
  | nil => simp [prim, polynomial, primitiveTerms]
  | cons h ts ih =>
    rcases h with ⟨c,m⟩
    change (∫ s in (0:ℝ)..x, c*s^m + polynomial ts s) = _
    have hc : Continuous (fun s : ℝ => c*s^m) := by fun_prop
    rw [intervalIntegral.integral_add (hc.intervalIntegrable ..)
      ((poly_cont ts).intervalIntegrable ..), intervalIntegral.integral_const_mul, integral_pow]
    change _ + prim (polynomial ts) x = _
    rw [ih]
    simp [primitiveTerms, polynomial]
    ring

private noncomputable def massValue (ts : Terms) (R : ℝ) : ℕ → ℝ
  | 0 => polynomial ts R
  | n+1 => massValue (primitiveTerms ts) R n

/-- Integrating a polynomial in the slack over the simplex takes one primitive
per coordinate, evaluated at the radius. -/
private theorem poly_mass (n : ℕ) (R : ℝ) (hR : 0 ≤ R) (ts : Terms) :
    (∫ t, radial n R (polynomial ts) t) = massValue ts R n := by
  induction n generalizing ts with
  | zero =>
    have hu : simplex R 0 = univ := by ext t; simp [simplex, hR]
    simp [radial, hu, weight, massValue, MeasureTheory.measureReal_def, volume_pi]
  | succ n ih => rw [descend _ _ (poly_cont ts), poly_prim, ih]; rfl

private noncomputable abbrev R : ℝ := 146/125
private noncomputable abbrev r : ℝ := 104/125
/-- In the enlarged simplex this is exactly 1 minus a times the coordinate sum. -/
private noncomputable def trial (a : ℝ) := radial 4 R (fun x => (1-a*R) + a*x)

private noncomputable def normTerms (a : ℝ) : Terms :=
  let b := 1-a*R
  [(b^2,0),(2*b*a,1),(a^2,2)]

/-- On the smaller simplex write x = r - sum(y). The integrated affine trial
is u + v*x + w*x^2. These are the coefficients of its square. -/
private noncomputable def marginalTerms (a : ℝ) : Terms :=
  let d := R-r
  let b := 1-a*R
  let u := b*d+a*d^2/2
  let v := b+a*d
  let w := a/2
  [(u^2,0),(2*u*v,1),(v^2+2*u*w,2),(2*v*w,3),(w^2,4)]

private theorem norm_fun (a : ℝ) : (fun t => (trial a t)^2) = radial 4 R (polynomial (normTerms a)) := by
  funext t
  by_cases h : t ∈ simplex R 4 <;> simp [trial, radial, h, polynomial, normTerms]
  ring

private theorem norm_eval (a : ℝ) : integralI (trial a) = massValue (normTerms a) R 4 := by
  rw [integralI, norm_fun, poly_mass _ _ (by norm_num [R])]

private noncomputable def J (i : Fin 4) (F : (Fin 4 → ℝ) → ℝ) :=
  ∫ y in simplex r 3, (∫ s in Ici (0:ℝ), F (i.insertNth (α := fun _ => ℝ) s y)) ^ 2

private theorem marginal_eval (a : ℝ) (i : Fin 4) : J i (trial a) = massValue (marginalTerms a) r 3 := by
  classical
  rw [← poly_mass _ _ (by norm_num [r]), radial, integral_indicator (closed_region _ _).measurableSet]
  apply setIntegral_congr_fun (closed_region _ _).measurableSet
  intro y hy
  have hR : y ∈ simplex R 3 := ⟨hy.1, le_trans hy.2 (by norm_num [r,R])⟩
  change (∫ s in Ici (0:ℝ), radial 4 R _ (i.insertNth (α := fun _ => ℝ) s y))^2 = _
  rw [slice, if_pos hR, setIntegral_indicator measurableSet_Icc,
    inter_eq_right.mpr Icc_subset_Ici_self, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show 0 ≤ R-weight y from sub_nonneg.mpr hR.2),
    intervalIntegral.integral_comp_sub_left (fun z : ℝ => (1-a*R)+a*z)]
  simp only [sub_self, sub_zero]
  rw [intervalIntegral.integral_add (f := fun _ : ℝ => 1-a*R) (g := fun s : ℝ => a*s)
    (continuous_const.intervalIntegrable ..) ((by fun_prop : Continuous fun s : ℝ => a*s).intervalIntegrable ..),
    intervalIntegral.integral_const_mul, integral_id]
  simp [polynomial, marginalTerms, intervalIntegral.integral_const]
  ring

private theorem eligible (a : ℝ) : MemLp (trial a) 2 volume ∧
    ∀ t, t ∉ simplex R 4 → trial a t = 0 := by
  have hc : Continuous (fun x : ℝ => (1-a*R) + a*x) := by fun_prop
  refine ⟨(memLp_two_iff_integrable_sq (radial_int _ _ hc).aestronglyMeasurable).2 ?_, ?_⟩
  · change Integrable (fun t => (trial a t)^2)
    rw [norm_fun]; exact radial_int _ _ (poly_cont _)
  · intro t ht; simp [trial, radial, ht]

private theorem exact_ratio (a : ℝ) :
    (∑ i : Fin 4, J i (trial a)) / integralI (trial a) =
    4 * massValue (marginalTerms a) r 3 / massValue (normTerms a) R 4 := by
  simp [marginal_eval, norm_eval]

/-- The coefficient printed in §7.3 rounds up to the claimed decimal. -/
private theorem published_coefficient :
    (∑ i : Fin 4, J i (trial (98/125))) / integralI (trial (98/125)) =
      33529088520185856 / 16717909050156875 := by
  rw [exact_ratio]
  norm_num [massValue, normTerms, marginalTerms, polynomial, primitiveTerms, R, r]

private theorem repaired_coefficient :
    (∑ i : Fin 4, J i (trial (51/65))) / integralI (trial (51/65)) =
      1539813482429267968 / 767763892604314375 := by
  rw [exact_ratio]
  norm_num [massValue, normTerms, marginalTerms, polynomial, primitiveTerms, R, r]

end Trial

theorem solution :
    ∃ F : (Fin 4 → ℝ) → ℝ,
      MemLp F 2 volume ∧
      (∀ t, t ∉ simplex (1 + 0.168) 4 → F t = 0) ∧
      0 < integralI F ∧
      (2.00558 : ℝ) <
        (∑ i : Fin 4, ∫ y in simplex (1 - 0.168) 3,
          (∫ s in Ici (0 : ℝ), F (i.insertNth (α := fun _ => ℝ) s y)) ^ 2) / integralI F := by
  have hR : (1 + 0.168 : ℝ) = Trial.R := by norm_num [Trial.R]
  have hr : (1 - 0.168 : ℝ) = Trial.r := by norm_num [Trial.r]
  rw [hR, hr]
  refine ⟨Trial.trial (51/65), (Trial.eligible _).1, (Trial.eligible _).2, ?_, ?_⟩
  · rw [Trial.norm_eval]
    norm_num [Trial.normTerms, Trial.massValue, Trial.primitiveTerms, Trial.polynomial, Trial.R]
  · change _ < (∑ i : Fin 4, Trial.J i (Trial.trial (51/65))) / integralI _
    rw [Trial.repaired_coefficient]
    norm_num
