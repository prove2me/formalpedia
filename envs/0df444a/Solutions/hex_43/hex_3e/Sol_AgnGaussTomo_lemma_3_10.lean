-- Prove2me | solution 1 for AgnGaussTomo.lemma_3_10
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-08T20:46:47.937872+00:00
-- url     : https://prove2.me/submissions/8155824d-a859-444a-b60e-c85f09614f70

import Mathlib
import Definitions.hex_bb.hex_df.Def_AgnGaussTomo_Kop
import Definitions.hex_18.hex_62.Def_AgnGaussTomo_LowPhoton

namespace AgnGaussTomo
open scoped BigOperators

private lemma coord_sq (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [pow_two]

/-- The squared Euclidean norm in Bargmann coordinates includes the symmetric
quadratic parameter with weight one half. -/
theorem parameter_norm_sq {n : ℕ} (θ : Pspace n) :
    2 * (∑ i, ‖θ.b i‖ ^ 2) + (∑ i, ∑ j, ‖θ.A i j‖ ^ 2) = 2 * ‖θ‖ ^ 2 := by
  classical
  let w (i j : Fin n) : ℝ := if h : i ≤ j then
    ∑ c : Fin 2, θ (Sum.inr (⟨(i,j), h⟩, c)) ^ 2 else 0
  have hA (i j : Fin n) : ‖θ.A i j‖ ^ 2 = w i j + w j i := by
    have htwo := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    rcases lt_trichotomy i j with h | rfl | h
    · simp [Pspace.A, w, h.le, h.ne, not_le.mpr h,
        coord_sq, Fin.sum_univ_two]
    · simp [Pspace.A, w, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), htwo, coord_sq, Fin.sum_univ_two]
      ring
    · simp [Pspace.A, w, h.le, h.ne', not_le.mpr h,
        coord_sq, Fin.sum_univ_two]
  have hw : ∑ i, ∑ j, w i j =
      ∑ p : {p : Fin n × Fin n // p.1 ≤ p.2}, ∑ c : Fin 2, θ (Sum.inr (p,c)) ^ 2 := by
    rw [← Fintype.sum_prod_type (fun p : Fin n × Fin n => w p.1 p.2)]
    let t : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 ≤ p.2)
    have ht (p : Fin n × Fin n) : p ∈ t ↔ p.1 ≤ p.2 := by simp [t]
    calc
      _ = ∑ p ∈ t, w p.1 p.2 := (Finset.sum_subset (Finset.subset_univ _) (by
        intro x _ hx
        simp [w, (ht x).not.mp hx])).symm
      _ = ∑ p : {p : Fin n × Fin n // p.1 ≤ p.2}, w p.val.1 p.val.2 :=
        Finset.sum_subtype t ht _
      _ = _ := by apply Finset.sum_congr rfl; intro p _; simp [w, p.property]
  simp_rw [hA, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => w j i), hw, EuclideanSpace.real_norm_sq_eq,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Pspace.b, coord_sq, Fin.sum_univ_two]
  ring

open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

private abbrev Occ (n : ℕ) := Occupation (Fin n)

private def raise {n : ℕ} (i : Fin n) (u : Occ n) : Occ n :=
  Function.update u i (u i + 1)

private def lower {n : ℕ} (i : Fin n) (u : Occ n) : Occ n :=
  Function.update u i (u i - 1)

private lemma lower_raise {n : ℕ} (i : Fin n) (u : Occ n) : lower i (raise i u) = u := by
  simp [lower, raise, Function.update_idem]

private lemma raise_lower {n : ℕ} (i : Fin n) (u : Occ n) (h : 1 ≤ u i) :
    raise i (lower i u) = u := by
  simp [lower, raise, Function.update_idem, Nat.sub_add_cancel h]

private lemma raised_count {n : ℕ} (i : Fin n) (u : Occ n) :
    ∑ j, raise i u j = (∑ j, u j) + 1 := by
  rw [raise, Finset.sum_update_of_mem (Finset.mem_univ _)]
  rw [Finset.sdiff_singleton_eq_erase]
  have e := Finset.sum_erase_add Finset.univ u (Finset.mem_univ i)
  omega

private noncomputable def shift {n : ℕ} (i : Fin n) (f : Occ n → ℂ) (u : Occ n) : ℂ :=
  if 1 ≤ u i then f (lower i u) else 0

private lemma shift_low {n m : ℕ} {f : Occ n → ℂ} (hf : LowPhoton m f) (i : Fin n) :
    LowPhoton (m+1) (shift i f) := by
  intro u hu
  by_cases h : 1 ≤ u i
  · simp only [shift, if_pos h]
    have e := raised_count i (lower i u)
    rw [raise_lower i u h] at e
    exact hf _ (by omega)
  · simp [shift,h]

private lemma cutoff_summable {n m : ℕ} {f : Occ n → ℝ}
    (hf : ∀ u, m < ∑ i, u i → f u = 0) : Summable f := by
  apply summable_of_hasFiniteSupport
  apply (Set.finite_Iic (fun _ : Fin n => m)).subset
  intro u hu i
  change u i ≤ m
  by_contra! h
  exact hu (hf u <| lt_of_lt_of_le h <| Finset.single_le_sum
    (fun (j : Fin n) _ => Nat.zero_le (u j)) (Finset.mem_univ i))

private lemma sq_summable {n m : ℕ} {f : Occ n → ℂ} (hf : LowPhoton m f) :
    Summable (fun u => ‖f u‖ ^ 2) := by
  apply cutoff_summable (m := m)
  intro u hu
  simp [hf u hu]

private lemma shift_mass {n : ℕ} (i : Fin n) (f : Occ n → ℂ) :
    ∑' u, ‖shift i f u‖ ^ 2 = ∑' u, ‖f u‖ ^ 2 := by
  have hinj : Function.Injective (raise i) := Function.LeftInverse.injective (lower_raise i)
  have hs : Function.support (fun u => ‖shift i f u‖ ^ 2) ⊆ Set.range (raise i) := by
    intro u hu
    by_cases h : 1 ≤ u i
    · exact ⟨lower i u, raise_lower i u h⟩
    · exact (hu (by simp [shift,h])).elim
  rw [← hinj.tsum_eq hs]
  apply tsum_congr
  intro u
  have h : 1 ≤ raise i u i := by simp [raise]
  simp [shift, h, lower_raise]

private lemma create_as_shift {n : ℕ} (i : Fin n) (f : Occ n → ℂ) (u : Occ n) :
    create i f u = (Real.sqrt (u i : ℝ) : ℂ) * shift i f u := by
  by_cases h : 1 ≤ u i <;> simp [create,shift,lower,h]

private lemma row_low {n m : ℕ} {f : Fin n → Occ n → ℂ} (hf : ∀ i, LowPhoton m (f i)) :
    LowPhoton (m+1) (fun u => ∑ i, create i (f i) u) := by
  intro u hu
  apply Finset.sum_eq_zero
  intro i _
  rw [create_as_shift, shift_low (hf i) i u hu, mul_zero]

/-- The row of all creation operators from an orthogonal direct sum of
inputs has squared norm bounded by the maximum output photon number. -/
private lemma creation_row {n m : ℕ} (f : Fin n → Occ n → ℂ) (hf : ∀ i, LowPhoton m (f i)) :
    (∑' u, ‖∑ i, create i (f i) u‖ ^ 2) ≤ ((m : ℝ)+1) * ∑ i, ∑' u, ‖f i u‖ ^ 2 := by
  classical
  have hrow (u : Occ n) :
      ‖∑ i, create i (f i) u‖ ^ 2 ≤ ((m:ℝ)+1) * ∑ i, ‖shift i (f i) u‖ ^ 2 := by
    by_cases hu : (∑ i, u i) ≤ m + 1
    · calc
        _ ≤ (∑ i, ‖create i (f i) u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ = (∑ i, Real.sqrt (u i : ℝ) * ‖shift i (f i) u‖) ^ 2 := by
          simp [create_as_shift, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ (∑ i, Real.sqrt (u i : ℝ) ^ 2) * ∑ i, ‖shift i (f i) u‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ _ := by
          simp only [Real.sq_sqrt (Nat.cast_nonneg _)]
          gcongr
          exact_mod_cast hu
    · simp [(row_low hf) u (lt_of_not_ge hu)]
      positivity
  have hs (i : Fin n) := sq_summable (shift_low (hf i) i)
  calc
    _ ≤ ∑' u, ((m:ℝ)+1) * ∑ i, ‖shift i (f i) u‖ ^ 2 :=
      Summable.tsum_le_tsum hrow (sq_summable (row_low hf))
        ((summable_sum (fun i _ => hs i)).mul_left _)
    _ = _ := by
      rw [tsum_mul_left, Summable.tsum_finsetSum (fun i _ => hs i)]
      simp_rw [shift_mass]


private noncomputable def lin {n : ℕ} (c : Fin n → ℂ) (f : Occ n → ℂ) (u : Occ n) : ℂ :=
  ∑ i, c i * create i f u

private lemma create_mul {n : ℕ} (i : Fin n) (c : ℂ) (f : Occ n → ℂ) (u : Occ n) :
    create i (fun v => c * f v) u = c * create i f u := by
  by_cases h : 1 ≤ u i <;> simp [create,h]
  ring

private lemma create_lin {n : ℕ} (i : Fin n) (c : Fin n → ℂ) (f : Occ n → ℂ) (u : Occ n) :
    create i (lin c f) u = ∑ j, c j * create i (create j f) u := by
  by_cases h : 1 ≤ u i
  · simp only [create, if_pos h, lin, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp [create,h]

private lemma scaled_low {n m : ℕ} {f : Occ n → ℂ} (hf : LowPhoton m f) (c : ℂ) :
    LowPhoton m (fun u => c * f u) := fun u hu => by simp [hf u hu]

private lemma lin_low {n m : ℕ} {f : Occ n → ℂ} (hf : LowPhoton m f) (c : Fin n → ℂ) :
    LowPhoton (m+1) (lin c f) := by
  change LowPhoton (m+1) (fun u => ∑ i, c i * create i f u)
  simpa only [create_mul] using
    (row_low (fun i => scaled_low hf (c i)))

private noncomputable def mass {n : ℕ} (f : Occ n → ℂ) : ℝ := ∑' u, ‖f u‖ ^ 2

private lemma mass_nonneg {n : ℕ} (f : Occ n → ℂ) : 0 ≤ mass f :=
  tsum_nonneg fun _ => sq_nonneg _

private lemma lin_mass {n m : ℕ} (f : Occ n → ℂ) (hf : LowPhoton m f) (c : Fin n → ℂ) :
    mass (lin c f) ≤ ((m:ℝ)+1) * (∑ i, ‖c i‖ ^ 2) * mass f := by
  have h := creation_row (fun i u => c i * f u) (fun i => scaled_low hf (c i))
  simpa only [create_mul, norm_mul, mul_pow, tsum_mul_left, ← Finset.sum_mul,
    mul_assoc, lin, mass] using h

private lemma add_half_sq (x y : ℂ) :
    ‖x + (1/2 : ℂ) * y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + (1/2 : ℝ) * ‖y‖ ^ 2 := by
  have e := norm_add_le x ((1/2 : ℂ) * y)
  rw [norm_mul] at e
  norm_num at e
  nlinarith [sq_nonneg (‖x‖ - ‖y‖/2), norm_nonneg (x + (1/2 : ℂ)*y), norm_nonneg x,
    norm_nonneg y, mul_nonneg (sub_nonneg.mpr e)
      (by positivity : 0 ≤ ‖x‖ + 2⁻¹ * ‖y‖ + ‖x + (1/2 : ℂ)*y‖)]

private lemma mass_arithmetic (k b a t : ℝ) (hk : 0 ≤ k) (hb : 0 ≤ b)
    (ha : 0 ≤ a) (ht : 0 ≤ t) :
    2*((k+1)*b*t) + (1/2 : ℝ)*((k+2)*((k+1)*a*t)) ≤ 2*(k+2)^2*(2*b+a)*t := by
  apply sub_nonneg.mp
  ring_nf
  positivity

end AgnGaussTomo

open AgnGaussTomo
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

theorem solution (n : ℕ) (θ : Pspace n) (m : ℕ) (φ : Occupation (Fin n) → ℂ)
    (hφ : LowPhoton m φ) :
    Real.sqrt (∑' u, ‖Kop θ φ u‖ ^ 2) ≤
      2 * ((m : ℝ) + 2) * ‖θ‖ * Real.sqrt (∑' u, ‖φ u‖ ^ 2) := by
  classical
  let L := lin θ.b φ
  let q := fun i => lin (θ.A i) φ
  let Q := fun u => ∑ i, create i (q i) u
  have hL : LowPhoton (m+1) L := lin_low hφ _
  have hq (i : Fin n) : LowPhoton (m+1) (q i) := lin_low hφ _
  have hQ : LowPhoton (m+1+1) Q := row_low hq
  have hK (u) : Kop θ φ u = L u + (1/2 : ℂ) * Q u := by
    simp only [Kop,L,Q,q,lin,create_lin]
  have sK : Summable (fun u => ‖Kop θ φ u‖ ^ 2) := by
    apply sq_summable (m := m+1+1)
    intro u hu
    simp [hK, hL u (by omega), hQ u hu]
  have hMass : mass (Kop θ φ) ≤ 2 * mass L + (1/2 : ℝ) * mass Q := by
    have sL := (sq_summable hL).mul_left 2
    have sQ := (sq_summable hQ).mul_left (1/2 : ℝ)
    calc
      _ ≤ ∑' u, (2 * ‖L u‖ ^ 2 + (1/2 : ℝ) * ‖Q u‖ ^ 2) :=
        Summable.tsum_le_tsum (fun u => hK u ▸ add_half_sq _ _) sK (sL.add sQ)
      _ = _ := by rw [sL.tsum_add sQ, tsum_mul_left, tsum_mul_left]; rfl
  let b := ∑ i, ‖θ.b i‖ ^ 2
  let a := ∑ i, ∑ j, ‖θ.A i j‖ ^ 2
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm := mass_nonneg φ
  have hLM : mass L ≤ ((m:ℝ)+1)*b*mass φ := lin_mass _ hφ _
  have hQM : mass Q ≤ ((m:ℝ)+2)*(((m:ℝ)+1)*a*mass φ) := by
    calc
      _ ≤ (((m+1:ℕ):ℝ)+1) * ∑ i, mass (q i) := creation_row q hq
      _ ≤ (((m+1:ℕ):ℝ)+1) * ∑ i, (((m:ℝ)+1)*(∑ j, ‖θ.A i j‖^2)*mass φ) := by
        gcongr with i
        exact lin_mass _ hφ _
      _ = _ := by simp only [Nat.cast_add, Nat.cast_one, ← Finset.sum_mul, ← Finset.mul_sum, a]; ring
  have hpar : 2*b+a = 2*‖θ‖^2 := parameter_norm_sq θ
  have hfinal : mass (Kop θ φ) ≤ (2*((m:ℝ)+2)*‖θ‖)^2 * mass φ := by
    calc
      _ ≤ 2*(((m:ℝ)+1)*b*mass φ) + (1/2 : ℝ)*(((m:ℝ)+2)*(((m:ℝ)+1)*a*mass φ)) := by
        linarith
      _ ≤ 2*((m:ℝ)+2)^2*(2*b+a)*mass φ := by
        exact mass_arithmetic _ _ _ _ (Nat.cast_nonneg _) hb ha hm
      _ = _ := by rw [hpar]; ring
  change Real.sqrt (mass (Kop θ φ)) ≤ 2*((m:ℝ)+2)*‖θ‖*Real.sqrt (mass φ)
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 2*((m:ℝ)+2)*‖θ‖), ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt hfinal
