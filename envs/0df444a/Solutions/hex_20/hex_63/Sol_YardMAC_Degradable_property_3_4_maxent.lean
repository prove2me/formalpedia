-- Prove2me | solution 1 for YardMAC.Degradable.property_3_4_maxent
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T00:05:15.749794+00:00
-- url     : https://prove2.me/submissions/c2c1ccff-3881-4048-be16-0fe34dad0b6c

import Mathlib
import Definitions.hex_db.hex_26.Def_YardMAC_Degradable_Dephasing


noncomputable section
namespace YardMAC.Degradable
open QAlgorithms
open scoped ComplexConjugate Matrix

theorem ym_sq (k : ℕ) :
    ((Real.sqrt k)⁻¹ : ℂ) * conj ((Real.sqrt k)⁻¹ : ℂ) = (((k : ℝ)⁻¹ : ℝ) : ℂ) := by
  have hk' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [← Complex.ofReal_inv, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt hk']

theorem ym_unit (k : ℕ) (hk : 0 < k) :
    ∑ ij, maxEntangledVec k ij * conj (maxEntangledVec k ij) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [maxEntangledVec]
  have : ∀ i : Fin k, ∑ j : Fin k, (if i = j then ((Real.sqrt k)⁻¹ : ℂ) else 0) *
      conj (if i = j then ((Real.sqrt k)⁻¹ : ℂ) else 0) = (((k : ℝ)⁻¹ : ℝ) : ℂ) := by
    intro i
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp only [if_true]; exact ym_sq k
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hk1 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  push_cast; field_simp

theorem ym_traceLeft (k : ℕ) :
    traceLeft (pureState (maxEntangledVec k)) = algebraMap ℝ (Matrix (Fin k) (Fin k) ℂ) ((k : ℝ)⁻¹) := by
  ext b b'
  simp only [traceLeft, pureState, maxEntangledVec, Matrix.of_apply, Matrix.algebraMap_matrix_apply]
  rw [Finset.sum_eq_single b (fun a _ ha => by simp [ha]) (by simp)]
  by_cases h : b = b'
  · subst h; simp only [if_true]; rw [ym_sq k]; rfl
  · simp [h]

theorem ym_pure_entropy {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : ι → ℂ)
    (hψ : ∑ i, ψ i * conj (ψ i) = 1) : vnEntropy (pureState ψ) = 0 := by
  have hsa : IsSelfAdjoint (pureState ψ) := by
    ext a b; simp [pureState, Matrix.star_apply, mul_comm]
  have hid : IsIdempotentElem (pureState ψ) := by
    ext a b
    simp only [pureState, Matrix.mul_apply, Matrix.of_apply]
    calc ∑ j, ψ a * conj (ψ j) * (ψ j * conj (ψ b)) = ψ a * conj (ψ b) * ∑ j, ψ j * conj (ψ j) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
      _ = _ := by rw [hψ, mul_one]
  have hsp := (isIdempotentElem_iff_spectrum_subset ℝ (pureState ψ) hsa).1 hid
  unfold vnEntropy
  rw [cfc_congr (g := fun _ => (0 : ℝ)) (fun x hx => by
    rcases hsp hx with h | h <;> simp_all [Set.mem_singleton_iff])]
  simp

theorem ym_main (k : ℕ) (hk : 0 < k) :
    coherentInfo (pureState (maxEntangledVec k)) = Real.logb 2 k := by
  unfold coherentInfo
  rw [ym_pure_entropy _ (ym_unit k hk), ym_traceLeft k]
  unfold vnEntropy
  rw [cfc_algebraMap]
  simp only [Matrix.algebraMap_eq_diagonal, Matrix.trace_diagonal]
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [Pi.algebraMap_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Real.logb_inv, Complex.coe_algebraMap]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  field_simp
  ring

end YardMAC.Degradable

theorem solution (k : ℕ) (hk : 0 < k) :
    YardMAC.Degradable.coherentInfo (YardMAC.Degradable.pureState (YardMAC.Degradable.maxEntangledVec k)) =
      Real.logb 2 k :=
  YardMAC.Degradable.ym_main k hk
