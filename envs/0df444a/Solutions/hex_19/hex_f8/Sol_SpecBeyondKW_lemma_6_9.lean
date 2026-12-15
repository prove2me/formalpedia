-- Prove2me | solution 1 for SpecBeyondKW.lemma_6_9
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T18:30:58.995419+00:00
-- url     : https://prove2.me/submissions/672f069c-e62f-4480-bea1-27f18bf7fbf9

import Mathlib
import Definitions.hex_78.hex_64.Def_SpecBeyondKW_RelErr

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder
open SpecBeyondKW MixedCloning.Optimal

/- Pelecanos, Spilecki, Tang and Wright, arXiv:2607.27117v1, Lemma 6.9,
p. 53. Corrected Prove2Me statement by Iris Ye, with the positive part of the
estimated eigenvalue. Reuses parts of our accepted proof of Lemma 5.4,
submission 9dfac720-ff76-4ee8-a0da-27925849a8a1.
Proof by Shannon (OpenAI Codex, GPT-6) and Codex subagents under
Alexander Richard Towell's direction. -/

namespace KWMeet

/-- Match the sorted Fin indexing of spec with Mathlib's eigenvector indices. -/
private noncomputable def orderIndex (d : ℕ) : Fin d ≃ Fin d :=
  (finCongr (Fintype.card_fin d).symm).trans (Fintype.equivOfCardEq (Fintype.card_fin _))

private theorem ordered {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (h : A.IsHermitian) (i : Fin d) :
    spec A i = h.eigenvalues (orderIndex d i) := by
  rw [spec, dif_pos h]
  simp [Matrix.IsHermitian.eigenvalues, orderIndex]

theorem basis {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (h : A.IsHermitian) :
    ∃ u : Fin d → Fin d → ℂ, IsOrderedEigenbasis A u := by
  let e := orderIndex d
  refine ⟨fun i => h.eigenvectorBasis (e i), ?_, ?_⟩
  · intro i j
    have hu := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M (e i) (e j))
      h.eigenvectorUnitary.property.1
    simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply,
      h.eigenvectorUnitary_apply, dotProduct] using hu
  · intro i
    rw [ordered h]
    exact h.mulVec_eigenvectorBasis (e i)

theorem antitone {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (h : A.IsHermitian) :
    Antitone (spec A) := by
  rw [spec, dif_pos h]
  exact fun _ _ hij => h.eigenvalues₀_antitone hij

end KWMeet

namespace KWFan

open SpecBeyondKW Matrix
open scoped Matrix ComplexConjugate

private lemma conj_pair {d : ℕ} (v w : Fin d → ℂ) :
    star (star v ⬝ᵥ w) = star w ⬝ᵥ v := by
  simp [dotProduct, star_sum, star_mul]

private lemma conj_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem self_re {d : ℕ} (w : Fin d → ℂ) :
    (star w ⬝ᵥ w).re = ∑ i, ‖w i‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, conj_sq, Complex.ofReal_re]

theorem reconstruct {d : ℕ} {u : Fin d → Fin d → ℂ}
    (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0)
    (w : Fin d → ℂ) (i : Fin d) :
    w i = ∑ j, u j i * (star (u j) ⬝ᵥ w) := by
  let U : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => u j i
  have hU : Uᴴ * U = 1 := by
    apply Matrix.ext
    intro a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hu a b
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hw : U *ᵥ (Uᴴ *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, hU', Matrix.one_mulVec]
  exact congrFun hw.symm i

private lemma vec_reconstruct {d : ℕ} {u : Fin d → Fin d → ℂ}
    (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0)
    (A : Matrix (Fin d) (Fin d) ℂ) (w : Fin d → ℂ) (i : Fin d) :
    (A *ᵥ w) i = ∑ j, (A *ᵥ u j) i * (star (u j) ⬝ᵥ w) := by
  calc
    _ = ∑ t, A i t * ∑ j, u j t * (star (u j) ⬝ᵥ w) :=
      Finset.sum_congr rfl fun t _ => congrArg (A i t * ·) (reconstruct hu w t)
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

private lemma diagonal_form {d : ℕ} {u : Fin d → Fin d → ℂ}
    (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0)
    (A : Matrix (Fin d) (Fin d) ℂ) (a : Fin d → ℝ)
    (ha : ∀ j, A *ᵥ u j = (a j : ℂ) • u j) (w : Fin d → ℂ) :
    expect A w = ∑ j, a j * ‖star (u j) ⬝ᵥ w‖ ^ 2 := by
  have h : star w ⬝ᵥ (A *ᵥ w) =
      ∑ j, (a j : ℂ) * (star w ⬝ᵥ u j) * (star (u j) ⬝ᵥ w) := by
    calc
      _ = ∑ i, star (w i) * ∑ j, (A *ᵥ u j) i * (star (u j) ⬝ᵥ w) :=
        Finset.sum_congr rfl fun i _ =>
          congrArg (star (w i) * ·) (vec_reconstruct hu A w i)
      _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ha]
        generalize (star (u j) ⬝ᵥ w) = c
        simp only [Pi.smul_apply, smul_eq_mul, dotProduct, Pi.star_apply, Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
  rw [expect, h, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← conj_pair, mul_assoc, conj_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem expansion {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {u : Fin d → Fin d → ℂ}
    (hu : IsOrderedEigenbasis A u) (w : Fin d → ℂ) :
    expect A w = ∑ j, spec A j * ‖star (u j) ⬝ᵥ w‖ ^ 2 :=
  diagonal_form hu.1 A (spec A) hu.2 w

theorem parseval {d : ℕ} {u : Fin d → Fin d → ℂ}
    (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0)
    (w : Fin d → ℂ) :
    (∑ j, ‖star (u j) ⬝ᵥ w‖ ^ 2) = ∑ j, ‖w j‖ ^ 2 := by
  have h := diagonal_form hu 1 (fun _ => 1) (by intro j; simp) w
  simpa only [expect, Matrix.one_mulVec, self_re, one_mul] using h.symm

end KWFan

namespace KWCompress

variable {d : ℕ} {v : Fin d → Fin d → ℂ} {k : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}

lemma projHerm (v : Fin d → Fin d → ℂ) (k : ℕ) : (topProj v k)ᴴ = topProj v k := by
  rw [topProj, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ext a b
  simp [Matrix.conjTranspose_apply, MixedCloning.Optimal.pure, mul_comm]

lemma projApply (v : Fin d → Fin d → ℂ) (k : ℕ) (x : Fin d → ℂ) :
    topProj v k *ᵥ x = ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val < k),
      (star (v j) ⬝ᵥ x) • v j := by
  rw [topProj, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun j _ => ?_
  funext i
  simp only [MixedCloning.Optimal.pure, Matrix.mulVec, dotProduct, Pi.smul_apply,
    smul_eq_mul, Pi.star_apply, Complex.star_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

lemma on_basis (hv : IsOrderedEigenbasis B v) (j : Fin d) (hj : j.val < k) :
    topProj v k *ᵥ v j = v j := by
  rw [projApply, Finset.sum_eq_single_of_mem j (by simp [hj]), hv.1, if_pos rfl, one_smul]
  intro a _ ha
  rw [hv.1, if_neg ha, zero_smul]

lemma twice (hv : IsOrderedEigenbasis B v) (x : Fin d → ℂ) :
    topProj v k *ᵥ (topProj v k *ᵥ x) = topProj v k *ᵥ x := by
  rw [projApply v k x, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Matrix.mulVec_smul, on_basis hv _ (Finset.mem_filter.mp hj).2]

end KWCompress

namespace KWCompress

variable {d n : ℕ} {k : ℕ} {v u : Fin d → Fin d → ℂ}
variable {A B : Matrix (Fin d) (Fin d) ℂ} {C : ℝ}


lemma low_ray (hA : A.IsHermitian) (hu : IsOrderedEigenbasis A u)
    (i : Fin d) (x : Fin d → ℂ) (hx : IsUnitVec x)
    (ho : ∀ j : Fin d, j < i → star (u j) ⬝ᵥ x = 0) :
    expect A x ≤ spec A i := by
  have h1 : (∑ j, ‖star (u j) ⬝ᵥ x‖ ^ 2) = 1 := (KWFan.parseval hu.1 x).trans hx
  rw [KWFan.expansion hu]
  calc
    _ ≤ ∑ j, spec A i * ‖star (u j) ⬝ᵥ x‖ ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rcases le_or_gt i j with h|h
      · exact mul_le_mul_of_nonneg_right (KWMeet.antitone hA h) (sq_nonneg _)
      · simp [ho j h]
    _ = _ := by rw [← Finset.mul_sum, h1, mul_one]


lemma subtract (A B : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℂ) :
    expect (B - A) x = expect B x - expect A x := by
  rw [expect, expect, expect, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]


lemma unit (hu : IsOrderedEigenbasis A u) (i : Fin d) : IsUnitVec (u i) := by
  rw [IsUnitVec, ← KWFan.self_re, hu.1, if_pos rfl, Complex.one_re]

lemma eigen_expect (hu : IsOrderedEigenbasis A u) (i : Fin d) :
    expect A (u i) = spec A i := by
  simp only [expect, hu.2, dotProduct_smul, hu.1, if_true, smul_eq_mul, mul_one, Complex.ofReal_re]


end KWCompress

namespace KWTail

/-- The complementary spectral projector, retaining the vector at m. -/
def P {d : ℕ} (v : Fin d → Fin d → ℂ) (m : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  1 - topProj v m.val

variable {d : ℕ} {B : Matrix (Fin d) (Fin d) ℂ} {v : Fin d → Fin d → ℂ}

lemma herm (v : Fin d → Fin d → ℂ) (m : Fin d) : (P v m)ᴴ = P v m := by
  rw [P, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, KWCompress.projHerm]

lemma twice (hv : IsOrderedEigenbasis B v) (m : Fin d) (x : Fin d → ℂ) :
    P v m *ᵥ (P v m *ᵥ x) = P v m *ᵥ x := by
  simp only [P, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
    KWCompress.twice hv, sub_self, sub_zero]

lemma on_basis (hv : IsOrderedEigenbasis B v) (m i : Fin d) :
    P v m *ᵥ v i = if m ≤ i then v i else 0 := by
  rw [P, Matrix.sub_mulVec, Matrix.one_mulVec]
  split
  next h =>
    have hz : topProj v m.val *ᵥ v i = 0 := by
      rw [KWCompress.projApply]
      apply Finset.sum_eq_zero
      intro a ha
      have hal : a < m := (Finset.mem_filter.mp ha).2
      rw [hv.1, if_neg (hal.trans_le h).ne, zero_smul]
    rw [hz, sub_zero]
  next h =>
    rw [KWCompress.on_basis hv i (Fin.lt_def.mp (lt_of_not_ge h)), sub_self]

lemma coeff (hv : IsOrderedEigenbasis B v) (m i : Fin d) (x : Fin d → ℂ) :
    star (v i) ⬝ᵥ (P v m *ᵥ x) = if m ≤ i then star (v i) ⬝ᵥ x else 0 := by
  have he := congrArg star (on_basis hv m i)
  rw [Matrix.star_mulVec, herm] at he
  rw [Matrix.dotProduct_mulVec, he]
  split <;> simp

end KWTail

namespace KWCol

open SpecBeyondKW Matrix
open scoped Matrix ComplexConjugate

private lemma move_left {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    (x y : Fin d → ℂ) :
    star x ⬝ᵥ (H *ᵥ y) = star (H *ᵥ x) ⬝ᵥ y := by
  simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : star (H i j) = H j i := congrFun (congrFun hH.eq j) i
  rw [he, mul_assoc]

theorem bound {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} {u : Fin d → Fin d → ℂ}
    (hH : H.IsHermitian) (hu : IsOrderedEigenbasis H u) (R : ℝ)
    (h : ∀ i, (spec H i)^2 ≤ R) (w : Fin d → ℂ) (hw : IsUnitVec w) :
    (∑ j, ‖(H *ᵥ w) j‖ ^ 2) ≤ R := by
  have hpair (i : Fin d) :
      star (u i) ⬝ᵥ (H *ᵥ w) = (spec H i : ℂ) * (star (u i) ⬝ᵥ w) := by
    rw [move_left hH, hu.2]
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul,
      Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [← KWFan.parseval hu.1]
  calc
    _ ≤ ∑ i, R * ‖star (u i) ⬝ᵥ w‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hpair i, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)
    _ = R := by
      rw [← Finset.mul_sum, KWFan.parseval hu.1, show (∑ j, ‖w j‖ ^ 2) = 1 from hw, mul_one]

theorem braket_sym {d : ℕ} {E : Matrix (Fin d) (Fin d) ℂ} (hE : E.IsHermitian)
    (x y : Fin d → ℂ) : ‖braket x E y‖ = ‖braket y E x‖ := by
  have h : star (braket x E y) = braket y E x := by
    unfold braket
    rw [move_left hE y x]
    simp [dotProduct, star_sum, star_mul]
  rw [← h, norm_star]

/-- The shell is a column tail and its reflected row. Counting the
    nonnegative diagonal entry twice gives the stated upper bound. -/
theorem shell {d : ℕ} {E : Matrix (Fin d) (Fin d) ℂ} (hE : E.IsHermitian)
    (v : Fin d → Fin d → ℂ) (m : Fin d) :
    (∑ i, ∑ j, (if min i j = m then ‖braket (v i) E (v j)‖ ^ 2 else 0)) ≤
    2 * ∑ i, (if m ≤ i then ‖braket (v i) E (v m)‖ ^ 2 else 0) := by
  let t (i : Fin d) : ℝ := if m ≤ i then ‖braket (v i) E (v m)‖ ^ 2 else 0
  let F (i j : Fin d) : ℝ := if j = m then t i else 0
  have hF (i j : Fin d) : 0 ≤ F i j := by
    simp only [F,t]
    split_ifs <;> first | exact sq_nonneg _ | exact le_rfl
  have hc (i j : Fin d) :
      (if min i j = m then ‖braket (v i) E (v j)‖ ^ 2 else 0) ≤ F i j + F j i := by
    by_cases hm : min i j = m
    · rw [if_pos hm]
      rcases le_total i j with hij | hji
      · rw [min_eq_left hij] at hm
        subst i
        rw [braket_sym hE (v m) (v j)]
        have hx : F j m = ‖braket (v j) E (v m)‖ ^ 2 := by simp [F,t,hij]
        exact hx.ge.trans (le_add_of_nonneg_left (hF m j))
      · rw [min_eq_right hji] at hm
        subst j
        have hx : F i m = ‖braket (v i) E (v m)‖ ^ 2 := by simp [F,t,hji]
        exact hx.ge.trans (le_add_of_nonneg_right (hF m i))
    · rw [if_neg hm]
      exact add_nonneg (hF i j) (hF j i)
  have hrow : (∑ i, ∑ j, F i j) = ∑ i, t i := by simp [F]
  have hcol : (∑ i, ∑ j, F j i) = ∑ i, t i := by rw [Finset.sum_comm]; exact hrow
  calc
    _ ≤ ∑ i, ∑ j, (F i j + F j i) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hc i j
    _ = _ := by
      simp only [Finset.sum_add_distrib, hrow, hcol, two_mul]
      rfl

end KWCol

namespace KWBand

open KWTail

variable {d n : ℕ} {v : Fin d → Fin d → ℂ}
variable {A B E : Matrix (Fin d) (Fin d) ℂ} {C : ℝ}

lemma scalar {a b x t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hb : b ≤ x)
    (h : |b-a| ≤ C * Real.sqrt (t * (a+t))) :
    (a-b)^2 ≤ (C * Real.sqrt (C^2+2))^2 * t * (max x 0 + t) := by
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg ht (add_nonneg ha ht))] at hsq
  rw [mul_pow, Real.sq_sqrt (show 0 ≤ C^2 + 2 by positivity)]
  have h1 : 0 ≤ C^2 * t * (max x 0 - b) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) ht) (sub_nonneg.mpr (hb.trans (le_max_left _ _)))
  have h2 : 0 ≤ C^4 * t * max x 0 :=
    mul_nonneg (mul_nonneg (by positivity) ht) (le_max_right _ _)
  linarith only [hsq, h1, h2, sq_nonneg (a-b-C^2*t)]

lemma herm (hE : E.IsHermitian) (v : Fin d → Fin d → ℂ) (m : Fin d) :
    (P v m * E * P v m).IsHermitian := by
  change (P v m * E * P v m)ᴴ = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, KWTail.herm, hE.eq, Matrix.mul_assoc]

lemma fixed (hv : IsOrderedEigenbasis B v) (m : Fin d) {x : Fin d → ℂ}
    {b : ℝ} (hb : b ≠ 0)
    (hx : (P v m * E * P v m) *ᵥ x = (b : ℂ) • x) :
    P v m *ᵥ x = x := by
  have he : P v m *ᵥ ((b : ℂ) • x) = (b : ℂ) • x := by
    rw [← hx, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact KWTail.twice hv _ _
  rw [Matrix.mulVec_smul] at he
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  exact (smul_right_injective _ hb') he

lemma on_tail {m : Fin d} {x : Fin d → ℂ} (hx : P v m *ᵥ x = x) :
    expect (P v m * E * P v m) x = expect E x := by
  have h : star x ᵥ* P v m = star x := by
    simpa only [Matrix.star_mulVec, KWTail.herm] using congrArg star hx
  rw [expect, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx, Matrix.dotProduct_mulVec, h]
  rfl

theorem spectrum (hA : A.PosSemidef) (hB : B.IsHermitian) (hrel : RelErr C n A B)
    (hv : IsOrderedEigenbasis B v) (m : Fin d) {u : Fin d → Fin d → ℂ}
    (hu : IsOrderedEigenbasis (P v m * (A - B) * P v m) u) (i : Fin d) :
    (spec (P v m * (A - B) * P v m) i)^2 ≤
      (C * Real.sqrt (C^2+2))^2 * (d/n : ℝ) * (max (spec B m) 0 + d/n) := by
  by_cases h : spec (P v m * (A - B) * P v m) i = 0
  · rw [h, zero_pow (by decide : 2 ≠ 0)]
    have := le_max_right (spec B m) 0
    positivity
  have fix := fixed hv m h (hu.2 i)
  have hu1 := KWCompress.unit hu i
  have hb : expect B (u i) ≤ spec B m := by
    apply KWCompress.low_ray hB hv m (u i) hu1
    intro j hj
    have e := KWTail.coeff hv m j (u i)
    rwa [fix, if_neg hj.not_ge] at e
  have ha : 0 ≤ expect A (u i) :=
    (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (u i))).1
  have h' := hrel (u i) hu1
  rw [KWCompress.subtract] at h'
  rw [← KWCompress.eigen_expect hu i, on_tail fix, KWCompress.subtract]
  exact scalar ha (by positivity) hb h'

end KWBand

theorem solution (C : ℝ) (d n : ℕ) (hn : 0 < n) (ρ ρhat : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (hρhat : ρhat.IsHermitian) (hrel : RelErr C n ρ ρhat)
    (v : Fin d → Fin d → ℂ) (hv : IsOrderedEigenbasis ρhat v) (m : Fin d) :
    ∑ i, ∑ j, (if min i j = m then ‖braket (v i) (ρ - ρhat) (v j)‖ ^ 2 else 0) ≤
      2 * (C * Real.sqrt (C ^ 2 + 2)) ^ 2 * (d / n : ℝ) * (max (spec ρhat m) 0 + d / n) := by
  -- The argument only needs nonnegativity of d/n.
  clear hn
  let E := ρ - ρhat
  let H := KWTail.P v m * E * KWTail.P v m
  let R := (C * Real.sqrt (C^2+2))^2 * (d/n : ℝ) * (max (spec ρhat m) 0 + d/n)
  have hE : E.IsHermitian := hρ.1.isHermitian.sub hρhat
  have hH : H.IsHermitian := KWBand.herm hE v m
  obtain ⟨u,hu⟩ := KWMeet.basis hH
  have hs : ∀ i, (spec H i)^2 ≤ R := KWBand.spectrum hρ.1 hρhat hrel hv m hu
  have hcol := KWCol.bound hH hu R hs (v m) (KWCompress.unit hv m)
  have he : ∑ i, (if m ≤ i then ‖braket (v i) E (v m)‖ ^ 2 else 0) =
      ∑ j, ‖(H *ᵥ v m) j‖ ^ 2 := by
    rw [← KWFan.parseval hv.1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show H = KWTail.P v m * E * KWTail.P v m from rfl,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      KWTail.on_basis hv m m, if_pos le_rfl, KWTail.coeff hv]
    split <;> simp [braket]
  calc
    _ ≤ 2 * ∑ i, (if m ≤ i then ‖braket (v i) E (v m)‖ ^ 2 else 0) := KWCol.shell hE v m
    _ ≤ 2 * R := mul_le_mul_of_nonneg_left (he.le.trans hcol) (by norm_num)
    _ = _ := by unfold R; ring
