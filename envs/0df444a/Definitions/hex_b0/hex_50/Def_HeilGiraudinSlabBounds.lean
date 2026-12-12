-- Prove2me | Definitions.hex_b0.hex_50.Def_HeilGiraudinSlabBounds
-- name    : HeilGiraudinSlabBounds
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T15:25:17.425837+00:00
-- url     : https://prove2.me/theorems/b050df33-0dae-505e-9de8-10efe153d2b6
-- title:
--   Heilbronn Giraudin module GiraudinSlabBounds
-- statement:
--   Module `GiraudinSlabBounds` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/GiraudinSlabBounds.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

/- Copyright OpenAI. Licensed under the Apache License, Version 2.0. -/
import Definitions.hex_0d.hex_cd.Def_HeilGiraudinSlabLaw
import Mathlib.NumberTheory.Bertrand

/-! Slab-law bounds and the choice of the §4 prime. Support and nonzero determinant
lemmas adapted from the local reference `AuxiliarySamplingSupport` and `SmallDeterminantWeight`. -/
namespace OAI


noncomputable section

namespace Problem355.AuxiliarySampling

open scoped BigOperators
open Heilbronn.Giraudin.LiftingProbability

namespace Law

variable {q H : ℕ} [Fact q.Prime]

theorem exists_outcome_of_weight_pos (L : Law q H) (p : Fin 3 → Fin 3 → ZMod q)
    (hpositive : 0 < auxiliaryWeight q L.size L.weight L.sets p) :
    ∃ ω : L.Outcome, ∀ i, p i ∈ L.sets ω := by
  classical
  have hinc : 0 < inclusionMass L.weight L.sets p := by
    by_contra hn
    have hn' : inclusionMass L.weight L.sets p ≤ 0 := le_of_not_gt hn
    have hbad : auxiliaryWeight q L.size L.weight L.sets p ≤ 0 := by
      unfold auxiliaryWeight
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hn'
    exact (not_le_of_gt hpositive) hbad
  by_contra hn
  have hnone : ∀ ω : L.Outcome, ¬ (∀ i, p i ∈ L.sets ω) := by
    intro ω hω
    exact hn ⟨ω, hω⟩
  have hz : inclusionMass L.weight L.sets p = 0 := by
    unfold inclusionMass
    apply Finset.sum_eq_zero
    intro ω hω
    exact if_neg (hnone ω)
  exact (ne_of_gt hinc) hz

theorem support_of_weight_pos (L : Law q H) (p : Fin 3 → Fin 3 → ZMod q)
    (hpositive : 0 < auxiliaryWeight q L.size L.weight L.sets p) :
    (∀ i, p i ≠ 0) ∧
      (AffineIndependent (ZMod q) p ∨ ∃ i j, i ≠ j ∧ p i = p j) ∧
      (AffineIndependent (ZMod q) p → ∀ x : Fin 3 → ℤ,
        (∀ i, |x i| ≤ (H : ℤ)) → x ≠ 0 →
          (∑ i, (x i : ZMod q) • p i) ≠ 0) := by
  classical
  obtain ⟨ω, hω⟩ := L.exists_outcome_of_weight_pos p hpositive
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    exact L.zero_not_mem ω (hi ▸ hω i)
  · by_cases hinj : Function.Injective p
    · exact Or.inl (AuxiliarySet.affineIndependent_of_mem_cap (L.isCap ω) hω hinj)
    · right
      simp only [Function.Injective] at hinj
      push Not at hinj
      obtain ⟨i, j, heq, hne⟩ := hinj
      exact ⟨i, j, hne, heq⟩
  · intro hAI x hx hne
    exact L.short_relation ω p hω hAI.injective x hx hne

theorem matrix_short_kernel_excluded (L : Law q H)
    (A : Matrix (Fin 3) (Fin 3) (ZMod q))
    (hpositive : 0 < auxiliaryWeight q L.size L.weight L.sets A.col)
    (hAI : AffineIndependent (ZMod q) A.col)
    (x : Fin 3 → ℤ) (hx : ∀ i, |x i| ≤ (H : ℤ)) (hne : x ≠ 0) :
    A.mulVec (fun i => (x i : ZMod q)) ≠ 0 := by
  intro hrel
  have hno := (L.support_of_weight_pos A.col hpositive).2.2 hAI x hx hne
  apply hno
  funext i
  have hi := congrFun hrel i
  simpa [Matrix.mulVec, Matrix.col, dotProduct, Finset.sum_apply, mul_comm] using hi

theorem slab_density_le {h : ℕ} (L : Law q (2 * h)) :
    (q : ℝ)^3 / L.size ≤ 8000 * (q : ℝ) * (h : ℝ)^2 := by
  have hs : (q : ℝ)^2 ≤ 2000 * (2 * (h : ℝ))^2 * L.size := by
    exact_mod_cast L.size_lower
  apply (div_le_iff₀ (by exact_mod_cast L.size_pos)).mpr
  calc
    (q : ℝ)^3 = (q : ℝ) * (q : ℝ)^2 := by ring
    _ ≤ (q : ℝ) * (2000 * (2 * (h : ℝ))^2 * L.size) :=
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
    _ = _ := by ring

theorem slab_weight_le_all {h : ℕ} (L : Law q (2 * h)) (p : Fin 3 → Fin 3 → ZMod q) :
    auxiliaryWeight q L.size L.weight L.sets p ≤
      (2 * 8000^2) * (q : ℝ)^2 * (h : ℝ)^4 := by
  calc
    _ ≤ 2 * ((q : ℝ)^3 / L.size)^2 := L.weight_le_two p
    _ ≤ 2 * (8000 * (q : ℝ) * (h : ℝ)^2)^2 := by
      gcongr
      exact L.slab_density_le
    _ = _ := by ring

theorem slab_weight_le_distinct {h : ℕ} (L : Law q (2 * h))
    (p : Fin 3 → Fin 3 → ZMod q) (hne : ∃ i j, p i ≠ p j) :
    auxiliaryWeight q L.size L.weight L.sets p ≤ (4 * 8000) * (q : ℝ) * (h : ℝ)^2 := by
  obtain ⟨i, j, hij⟩ := hne
  linarith only [L.weight_le_four p i j hij, L.slab_density_le]

end Law
end Problem355.AuxiliarySampling
end
end OAI
namespace OAI


noncomputable section

namespace Problem355.SmallDeterminantWeight

theorem intCast_ne_zero_of_abs_lt {q : ℕ} {t : ℤ}
    (ht : t ≠ 0) (hsmall : |t| < (q : ℤ)) : (t : ZMod q) ≠ 0 := by
  intro hzero
  have hdvd : (q : ℤ) ∣ t := (ZMod.intCast_zmod_eq_zero_iff_dvd t q).mp hzero
  have hle := Int.le_abs_of_dvd ht hdvd
  omega

theorem det_map_ne_zero {q : ℕ} (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hdet : A.det ≠ 0) (hsmall : |A.det| < (q : ℤ)) :
    (A.map (Int.castRingHom (ZMod q))).det ≠ 0 := by
  have hd := (Int.castRingHom (ZMod q)).map_det A
  change (A.det : ZMod q) = (A.map (Int.castRingHom (ZMod q))).det at hd
  rw [← hd]
  exact intCast_ne_zero_of_abs_lt hdet hsmall

theorem affineIndependent_columns {q : ℕ} [Fact q.Prime]
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hdet : A.det ≠ 0) (hsmall : |A.det| < (q : ℤ)) :
    AffineIndependent (ZMod q) (fun j i => (A i j : ZMod q)) := by
  exact (Matrix.linearIndependent_cols_of_det_ne_zero
    (det_map_ne_zero A hdet hsmall)).affineIndependent

end Problem355.SmallDeterminantWeight
end
end OAI

namespace Heilbronn.Giraudin

/-- The auxiliary prime `q` is distinct from every prime factor of the main modulus `h`. -/
theorem exists_giraudin_slab_prime (h : ℕ) (hh : 10 ≤ h) :
    ∃ q, q.Prime ∧ h^6 < q ∧ q ≤ 2*h^6 ∧ h.Coprime q ∧
      2000 * (2*h)^2 ≤ q := by
  have hp : 0 < h := by omega
  obtain ⟨q, hq, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (h^6) (pow_ne_zero _ hp.ne')
  have h4 : 8000 ≤ h^4 := by
    have ht := Nat.pow_le_pow_left hh 4
    norm_num at ht
    omega
  have h2 : 1 ≤ h^2 := pow_pos hp _
  have hle : h ≤ h^6 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp (by decide : 1 ≤ 6)
  refine ⟨q, hq, hlo, hhi, ?_, ?_⟩
  · rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
    intro hd
    exact (not_le_of_gt (hle.trans_lt hlo)) (Nat.le_of_dvd hp hd)
  · calc
      2000 * (2*h)^2 = 8000 * h^2 := by ring
      _ ≤ h^4 * h^2 := Nat.mul_le_mul_right _ h4
      _ = h^6 := by rw [← pow_add]
      _ ≤ q := hlo.le

end Heilbronn.Giraudin

#print axioms Heilbronn.Giraudin.exists_giraudin_slab_prime
#print axioms OAI.Problem355.AuxiliarySampling.Law.slab_weight_le_distinct


