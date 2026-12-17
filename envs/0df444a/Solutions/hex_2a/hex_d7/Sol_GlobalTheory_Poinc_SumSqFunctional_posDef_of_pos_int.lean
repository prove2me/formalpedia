-- Prove2me | solution 1 for GlobalTheory.Poinc.SumSqFunctional.posDef_of_pos_int
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T09:04:01.91751+00:00
-- url     : https://prove2.me/submissions/964e9c9f-9a6d-466c-8b8b-54c303ce0cf0

import Mathlib
set_option maxHeartbeats 400000

open IsLocalRing
open Matrix

theorem solution {r : ℕ} (L : Matrix (Fin r) (Fin r) ℤ) (hs : Lᵀ = L)
    (hp : ∀ v : Fin r → ℤ, v ≠ 0 → 0 < v ⬝ᵥ L *ᵥ v) :
    (L.map (Int.cast : ℤ → ℝ)).PosDef := by
  set M : Matrix (Fin r) (Fin r) ℝ := L.map (Int.cast : ℤ → ℝ) with hM
  have hq : ∀ v : Fin r → ℝ, 0 ≤ v ⬝ᵥ M *ᵥ v := by
    have hint : ∀ w : Fin r → ℤ, (fun i => (w i : ℝ)) ⬝ᵥ M *ᵥ (fun i => (w i : ℝ))
        = ((w ⬝ᵥ L *ᵥ w : ℤ) : ℝ) := by
      intro w
      simp [hM, Matrix.mulVec, dotProduct, Matrix.map_apply]
    have hrat : ∀ q : Fin r → ℚ, 0 ≤ (fun i => (q i : ℝ)) ⬝ᵥ M *ᵥ (fun i => (q i : ℝ)) := by
      intro q
      obtain ⟨D, hD, hDi⟩ : ∃ D : ℕ, 0 < D ∧ ∀ i, ∃ z : ℤ, (z : ℚ) = D * q i := by
        refine ⟨∏ i, (q i).den, Finset.prod_pos (fun i _ => (q i).den_pos), fun i => ?_⟩
        obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
        refine ⟨(q i).num * m, ?_⟩
        rw [hm]
        push_cast
        have := Rat.mul_den_eq_num (q i)
        calc ((q i).num : ℚ) * m = (q i * (q i).den) * m := by rw [this]
          _ = _ := by ring
      choose w hw using hDi
      have hq : (fun i => (q i : ℝ)) = (1 / (D : ℝ)) • (fun i => (w i : ℝ)) := by
        funext i
        have h1 : (w i : ℝ) = D * (q i : ℝ) := by exact_mod_cast hw i
        have hD' : (D : ℝ) ≠ 0 := by positivity
        simp only [Pi.smul_apply, smul_eq_mul, h1]
        field_simp
      rw [hq, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, hint, smul_eq_mul, smul_eq_mul]
      have hw0 : (0 : ℝ) ≤ ((w ⬝ᵥ L *ᵥ w : ℤ) : ℝ) := by
        by_cases h : w = 0
        · subst h; simp
        · exact_mod_cast (hp w h).le
      positivity
    intro v
    have hdense : DenseRange (fun q : Fin r → ℚ => fun i => (q i : ℝ)) :=
      DenseRange.piMap (fun _ => Rat.denseRange_cast)
    have hcont : Continuous (fun v : Fin r → ℝ => v ⬝ᵥ M *ᵥ v) := by
      unfold dotProduct Matrix.mulVec dotProduct
      fun_prop
    exact hdense.induction_on v (isClosed_le continuous_const hcont) hrat

  have hsym : Mᵀ = M := by
    rw [hM, ← Matrix.transpose_map, hs]
  have hker : ∀ x : Fin r → ℝ, x ⬝ᵥ M *ᵥ x = 0 → M *ᵥ x = 0 := by
    intro x hx
    have hcomm : ∀ a b : Fin r → ℝ, a ⬝ᵥ M *ᵥ b = b ⬝ᵥ M *ᵥ a := by
      intro a b
      rw [Matrix.dotProduct_mulVec, ← hsym, Matrix.vecMul_transpose, hsym, dotProduct_comm]
    have hexp : ∀ (y : Fin r → ℝ) (t : ℝ), (x + t • y) ⬝ᵥ M *ᵥ (x + t • y)
        = 2 * t * (y ⬝ᵥ M *ᵥ x) + t ^ 2 * (y ⬝ᵥ M *ᵥ y) := by
      intro y t
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, hx]
      rw [hcomm x y]
      ring
    funext i
    simp only [Pi.zero_apply]
    set y : Fin r → ℝ := Pi.single i 1 with hy
    have hc : y ⬝ᵥ M *ᵥ x = (M *ᵥ x) i := by simp [hy]
    by_contra hne
    have hne' : y ⬝ᵥ M *ᵥ x ≠ 0 := by rwa [hc]
    set c := y ⬝ᵥ M *ᵥ x with hcdef
    set q := y ⬝ᵥ M *ᵥ y with hqdef
    have hq0 : 0 ≤ q := hq y
    have := hq (x + (-c / (q + 1)) • y)
    rw [hexp] at this
    have hpos : 0 < q + 1 := by linarith
    have : 0 ≤ 2 * (-c / (q + 1)) * c + (-c / (q + 1)) ^ 2 * q := this
    have e : 2 * (-c / (q + 1)) * c + (-c / (q + 1)) ^ 2 * q = -(c ^ 2 * (q + 2)) / (q + 1) ^ 2 := by
      field_simp
      ring
    rw [e] at this
    have h2 : 0 < c ^ 2 * (q + 2) := by positivity
    have h3 : 0 < (q + 1) ^ 2 := by positivity
    have := div_neg_of_neg_of_pos (neg_neg_of_pos h2) h3
    linarith
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hsym]
  · intro x hx
    simp only [star_trivial]
    rcases (hq x).lt_or_eq with h | h
    · exact h
    · exfalso
      have hMx := hker x h.symm
      have hdet : M.det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨x, hx, hMx⟩
      have hdetL : L.det = 0 := by
        have : (L.det : ℝ) = 0 := by
          rw [← hdet, hM]
          exact (Int.castRingHom ℝ).map_det L
        exact_mod_cast this
      obtain ⟨v, hv0, hLv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdetL
      have := hp v hv0
      rw [hLv] at this
      simp at this

