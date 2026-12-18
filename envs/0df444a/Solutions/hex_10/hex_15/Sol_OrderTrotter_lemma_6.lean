-- Prove2me | solution 1 for OrderTrotter.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:31:15.198687+00:00
-- url     : https://prove2.me/submissions/72220169-0bee-4b49-a5dc-895490ba3252

import Mathlib
import Definitions.hex_4d.hex_0d.Def_OrderTrotter_Increments

set_option autoImplicit false

open OrderTrotter

namespace L6Aux

/-- The embedding of a Hermitian matrix is Hermitian. -/
lemma embedMat_isHermitian (n m j : ℕ) (B : QMat m) (hB : B.IsHermitian) :
    (embedMat n m j B).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, embedMat, Matrix.of_apply]
  have hsymm : (∀ i : Fin (n + 1), ((i : ℕ) + 1 < j ∨ j + m ≤ (i : ℕ) + 1) → y i = x i) ↔
      (∀ i : Fin (n + 1), ((i : ℕ) + 1 < j ∨ j + m ≤ (i : ℕ) + 1) → x i = y i) :=
    ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩
  by_cases hc : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < j ∨ j + m ≤ (i : ℕ) + 1) → x i = y i
  · rw [if_pos (hsymm.mpr hc), if_pos hc]
    have := congrFun (congrFun hB (fun t : Fin m => bit x (j - 1 + (t : ℕ))))
      (fun t : Fin m => bit y (j - 1 + (t : ℕ)))
    rw [Matrix.conjTranspose_apply] at this
    exact this
  · rw [if_neg (fun h => hc (hsymm.mp h)), if_neg hc, star_zero]

lemma term_star (n : ℕ) (h : ℕ → TwoQubit) (hh : IsHermitianChain n h) (j : ℕ) :
    star (term n h j) = term n h j := by
  unfold term
  split_ifs with hj
  · unfold embed
    rw [← map_star, Matrix.star_eq_conjTranspose, embedMat_isHermitian n 2 j (h j) (hh j hj.1 hj.2)]
  · exact (star_zero (Op n) : star (0 : Op n) = 0)

lemma Hsum_star (n : ℕ) (h : ℕ → TwoQubit) (hh : IsHermitianChain n h) (a b : ℕ) :
    star (Hsum n h a b) = Hsum n h a b := by
  unfold Hsum
  exact Finset.sum_induction _ (fun x : Op n => star x = x)
    (fun x y hx hy => (star_add x y).trans (congrArg₂ (· + ·) hx hy))
    (star_zero (Op n)) (fun j _ => term_star n h hh j)

/-- `e^{−itX} = exp(t • (−(i X)))` with a real-cast scalar. -/
lemma evol_eq {n : ℕ} (X : Op n) (t : ℝ) :
    evol X t = NormedSpace.exp ((t : ℂ) • (-(Complex.I • X))) := by
  unfold evol
  congr 1
  rw [smul_neg, smul_smul, show -(Complex.I * (t : ℂ)) = -((t : ℂ) * Complex.I) by ring, neg_smul]

lemma evol_neg_eq {n : ℕ} (X : Op n) (t : ℝ) :
    evol X (-t) = NormedSpace.exp ((t : ℂ) • (Complex.I • X)) := by
  rw [evol_eq]
  congr 1
  push_cast
  rw [neg_smul_neg]

lemma star_evol {n : ℕ} (X : Op n) (hX : star X = X) (t : ℝ) :
    star (evol X t) = evol X (-t) := by
  unfold evol
  rw [NormedSpace.star_exp, star_smul, hX]
  congr 2
  simp

lemma exp_add_comm {n : ℕ} {x y : Op n} (h : Commute x y) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) h
    (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
    (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)

lemma exp_mul_exp_neg {n : ℕ} (Y : Op n) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • Y) * NormedSpace.exp ((t : ℂ) • (-Y)) = 1 := by
  rw [smul_neg, ← exp_add_comm ((Commute.refl Y).smul_left (t : ℂ) |>.smul_right (t : ℂ) |>.neg_right),
    add_neg_cancel, NormedSpace.exp_zero]

lemma exp_neg_mul_exp {n : ℕ} (Y : Op n) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • (-Y)) * NormedSpace.exp ((t : ℂ) • Y) = 1 := by
  have := exp_mul_exp_neg (-Y) t
  rwa [neg_neg] at this

lemma exp_comm_self {n : ℕ} (Y : Op n) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • Y) * Y = Y * NormedSpace.exp ((t : ℂ) • Y) :=
  (((Commute.refl Y).smul_left (t : ℂ)).exp_left).eq

lemma hasDerivAt_exp {n : ℕ} (Y : Op n) (t : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp ((u : ℂ) • Y)) (NormedSpace.exp ((t : ℂ) • Y) * Y) t := by
  exact hasDerivAt_exp_smul_const (𝕂 := ℝ) Y t

/-- The core statement for self-adjoint `A`, `B = A + K`. -/
theorem core {n : ℕ} (A K B : Op n) (hA : star A = A) (hB : B = A + K) :
    star (evol A 0) * evol B 0 = 1 ∧
    (∀ τ : ℝ, HasDerivAt (fun t => star (evol A t) * evol B t)
      ((-Complex.I) • (evol A (-τ) * K * evol A τ) * (star (evol A τ) * evol B τ)) τ) ∧
    ∀ G : ℝ → Op n, G 0 = 1 →
      (∀ τ : ℝ, HasDerivAt G ((-Complex.I) • (evol A (-τ) * K * evol A τ) * G τ) τ) →
      ∀ τ : ℝ, G τ = star (evol A τ) * evol B τ := by
  set YA : Op n := Complex.I • A with hYA
  set YB : Op n := -(Complex.I • B) with hYB
  have hF : ∀ t : ℝ, star (evol A t) * evol B t =
      NormedSpace.exp ((t : ℂ) • YA) * NormedSpace.exp ((t : ℂ) • YB) := by
    intro t
    rw [star_evol A hA, evol_neg_eq, evol_eq]
  have hEAm : ∀ t : ℝ, evol A t = NormedSpace.exp ((t : ℂ) • (-YA)) := fun t => evol_eq A t
  have hEA : ∀ t : ℝ, evol A (-t) = NormedSpace.exp ((t : ℂ) • YA) := fun t => evol_neg_eq A t
  have hsum : YA + YB = (-Complex.I) • K := by
    rw [hYA, hYB, hB, smul_add, neg_add, ← add_assoc, add_neg_cancel, zero_add]
    exact (neg_smul Complex.I K).symm
  have hsum' : -YB + -YA = Complex.I • K := by
    rw [hYA, hYB, hB, neg_neg, smul_add]
    abel
  refine ⟨?_, ?_, ?_⟩
  · rw [hF]
    have z1 : ((0 : ℝ) : ℂ) • YA = 0 := by rw [Complex.ofReal_zero]; exact zero_smul ℂ YA
    have z2 : ((0 : ℝ) : ℂ) • YB = 0 := by rw [Complex.ofReal_zero]; exact zero_smul ℂ YB
    rw [z1, z2, NormedSpace.exp_zero, mul_one]
  · intro τ
    have hfun : (fun t => star (evol A t) * evol B t) =
        fun t : ℝ => NormedSpace.exp ((t : ℂ) • YA) * NormedSpace.exp ((t : ℂ) • YB) :=
      funext hF
    rw [hfun]
    have hd := (hasDerivAt_exp YA τ).mul (hasDerivAt_exp YB τ)
    have hval : (-Complex.I) • (evol A (-τ) * K * evol A τ) * (star (evol A τ) * evol B τ) =
        NormedSpace.exp ((τ : ℂ) • YA) * YA * NormedSpace.exp ((τ : ℂ) • YB) +
          NormedSpace.exp ((τ : ℂ) • YA) * (NormedSpace.exp ((τ : ℂ) • YB) * YB) := by
      rw [hF, hEA, hEAm]
      set EA := NormedSpace.exp ((τ : ℂ) • YA)
      set EB := NormedSpace.exp ((τ : ℂ) • YB)
      set EAm := NormedSpace.exp ((τ : ℂ) • (-YA))
      have h1 : EAm * EA = 1 := exp_neg_mul_exp YA τ
      have h2 : EB * YB = YB * EB := exp_comm_self YB τ
      calc (-Complex.I) • (EA * K * EAm) * (EA * EB)
          = (-Complex.I) • (EA * K * (EAm * EA) * EB) := by
            simp only [smul_mul_assoc, mul_assoc]
        _ = EA * ((-Complex.I) • K) * EB := by
            rw [h1, mul_one, mul_smul_comm, smul_mul_assoc]
        _ = EA * (YA + YB) * EB := by rw [hsum]
        _ = EA * YA * EB + EA * (EB * YB) := by
            rw [h2]
            noncomm_ring
    rw [hval]
    exact hd
  · intro G hG0 hG τ
    set Ft : ℝ → Op n := fun t => NormedSpace.exp ((t : ℂ) • (-YB)) *
      NormedSpace.exp ((t : ℂ) • (-YA)) with hFt
    have hD : ∀ t : ℝ, HasDerivAt (fun u => Ft u * G u) 0 t := by
      intro t
      have hd := ((hasDerivAt_exp (-YB) t).mul (hasDerivAt_exp (-YA) t)).mul (hG t)
      have hval : (0 : Op n) =
          (NormedSpace.exp ((t : ℂ) • (-YB)) * (-YB) * NormedSpace.exp ((t : ℂ) • (-YA)) +
            NormedSpace.exp ((t : ℂ) • (-YB)) * (NormedSpace.exp ((t : ℂ) • (-YA)) * (-YA))) * G t +
          (NormedSpace.exp ((t : ℂ) • (-YB)) * NormedSpace.exp ((t : ℂ) • (-YA))) *
            ((-Complex.I) • (evol A (-t) * K * evol A t) * G t) := by
        rw [hEA, hEAm]
        set EA := NormedSpace.exp ((t : ℂ) • YA)
        set EBm := NormedSpace.exp ((t : ℂ) • (-YB))
        set EAm := NormedSpace.exp ((t : ℂ) • (-YA))
        have h1 : EAm * EA = 1 := exp_neg_mul_exp YA t
        have h3 : EAm * (-YA) = (-YA) * EAm := exp_comm_self (-YA) t
        have e1 : EBm * (-YB) * EAm + EBm * (EAm * (-YA)) = EBm * (Complex.I • K) * EAm := by
          rw [h3, ← hsum']
          noncomm_ring
        have e2 : EBm * EAm * ((-Complex.I) • (EA * K * EAm) * G t) =
            ((-Complex.I) • (EBm * K * EAm)) * G t := by
          calc EBm * EAm * ((-Complex.I) • (EA * K * EAm) * G t)
              = (-Complex.I) • (EBm * (EAm * EA) * K * EAm * G t) := by
                simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
            _ = ((-Complex.I) • (EBm * K * EAm)) * G t := by
                rw [h1, mul_one, smul_mul_assoc]
        rw [e1, e2]
        simp only [mul_smul_comm, smul_mul_assoc]
        rw [show (-Complex.I) • (EBm * K * EAm * G t) = -(Complex.I • (EBm * K * EAm * G t)) from
          neg_smul Complex.I (EBm * K * EAm * G t), add_neg_cancel]
      rw [hval]
      exact hd
    have hconst : ∀ t : ℝ, Ft t * G t = 1 := by
      intro t
      have hdiff : Differentiable ℝ (fun u => Ft u * G u) := fun u => (hD u).differentiableAt
      have := is_const_of_deriv_eq_zero hdiff (fun u => (hD u).deriv) t 0
      rw [this]
      have z1 : ((0 : ℝ) : ℂ) • (-YA) = 0 := by rw [Complex.ofReal_zero]; exact zero_smul ℂ (-YA)
      have z2 : ((0 : ℝ) : ℂ) • (-YB) = 0 := by rw [Complex.ofReal_zero]; exact zero_smul ℂ (-YB)
      simp only [hFt]
      rw [z1, z2, NormedSpace.exp_zero, mul_one, hG0, mul_one]
    rw [hF]
    have hinv : NormedSpace.exp ((τ : ℂ) • YA) * NormedSpace.exp ((τ : ℂ) • YB) * Ft τ = 1 := by
      simp only [hFt]
      calc NormedSpace.exp ((τ : ℂ) • YA) * NormedSpace.exp ((τ : ℂ) • YB) *
            (NormedSpace.exp ((τ : ℂ) • (-YB)) * NormedSpace.exp ((τ : ℂ) • (-YA)))
          = NormedSpace.exp ((τ : ℂ) • YA) * (NormedSpace.exp ((τ : ℂ) • YB) *
            NormedSpace.exp ((τ : ℂ) • (-YB))) * NormedSpace.exp ((τ : ℂ) • (-YA)) := by
            simp only [mul_assoc]
        _ = 1 := by rw [exp_mul_exp_neg, mul_one, exp_mul_exp_neg]
    calc G τ = (NormedSpace.exp ((τ : ℂ) • YA) * NormedSpace.exp ((τ : ℂ) • YB) * Ft τ) * G τ := by
          rw [hinv, one_mul]
      _ = NormedSpace.exp ((τ : ℂ) • YA) * NormedSpace.exp ((τ : ℂ) • YB) * (Ft τ * G τ) := by
          rw [mul_assoc]
      _ = NormedSpace.exp ((τ : ℂ) • YA) * NormedSpace.exp ((τ : ℂ) • YB) := by
          rw [hconst τ, mul_one]

end L6Aux

open L6Aux in
/-- Lemma 6 (arXiv:2610.03672v1, p. 10). -/
theorem solution (n : ℕ) (h : ℕ → TwoQubit) (hh : IsHermitianChain n h) (k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    evolInc n h k 1 0 = 1 ∧
    (∀ τ : ℝ, HasDerivAt (fun t => evolInc n h k 1 t)
      ((-Complex.I) • (evol (Hsum n h 1 (k - 1)) (-τ) * term n h k *
        evol (Hsum n h 1 (k - 1)) τ) * evolInc n h k 1 τ) τ) ∧
    ∀ G : ℝ → Op n, G 0 = 1 →
      (∀ τ : ℝ, HasDerivAt G ((-Complex.I) • (evol (Hsum n h 1 (k - 1)) (-τ) * term n h k *
        evol (Hsum n h 1 (k - 1)) τ) * G τ) τ) →
      ∀ τ : ℝ, G τ = evolInc n h k 1 τ := by
  have hB : Hsum n h 1 k = Hsum n h 1 (k - 1) + term n h k := by
    unfold Hsum
    have : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [this, Finset.sum_insert (by simp; omega), add_comm]
  have hc := core (Hsum n h 1 (k - 1)) (term n h k) (Hsum n h 1 k)
    (Hsum_star n h hh 1 (k - 1)) hB
  exact hc
