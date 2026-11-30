-- Prove2me | Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
-- name    : Nikodym_LowerBound_Lines_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:03:54.91171+00:00
-- url     : https://prove2.me/theorems/fd4b7ef8-168e-5bf2-ab29-60093424afcb
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
set_option autoImplicit true
namespace Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
theorem exists_ne_zero_of_ne_zero {v : Fin d → K} (hv : v ≠ 0) : ∃ i, v i ≠ 0 :=
  Function.ne_iff.mp hv
section LineRes
noncomputable def lineRes (b v : Fin d → K) : MvPolynomial (Fin d) K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval fun i ↦ Polynomial.C (b i) + Polynomial.C (v i) * Polynomial.X
variable (b v : Fin d → K)
@[simp]
theorem lineRes_X (i : Fin d) :
    lineRes b v (X i) = Polynomial.C (b i) + Polynomial.C (v i) * Polynomial.X :=
  aeval_X _ i
@[simp]
theorem lineRes_C (a : K) : lineRes b v (C a) = Polynomial.C a := by
  rw [lineRes, aeval_C, Polynomial.algebraMap_eq]
noncomputable def lineParam (i : Fin d) : MvPolynomial (Fin d) K :=
  C (v i)⁻¹ * (X i - C (b i))
theorem lineRes_lineParam {i : Fin d} (hi : v i ≠ 0) :
    lineRes b v (lineParam b v i) = Polynomial.X := by
  rw [lineParam, map_mul, map_sub, lineRes_C, lineRes_X, lineRes_C, add_sub_cancel_left,
    ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hi, Polynomial.C_1, one_mul]
theorem lineRes_surjective {v : Fin d → K} (hv : v ≠ 0) : Function.Surjective (lineRes b v) := by
  obtain ⟨i, hi⟩ := exists_ne_zero_of_ne_zero hv
  intro p
  refine ⟨Polynomial.aeval (lineParam b v i) p, ?_⟩
  rw [← Polynomial.aeval_algHom_apply, lineRes_lineParam b v hi, Polynomial.aeval_X_left_apply]
end LineRes
section LineIdeal
noncomputable def lineIdeal (b v : Fin d → K) : Ideal (MvPolynomial (Fin d) K) :=
  RingHom.ker (lineRes b v)
variable {b v : Fin d → K}
noncomputable def lineQuotEquiv (b : Fin d → K) (hv : v ≠ 0) :
    (MvPolynomial (Fin d) K ⧸ lineIdeal b v) ≃ₐ[K] Polynomial K :=
  Ideal.quotientKerAlgEquivOfSurjective (lineRes_surjective b hv)
end LineIdeal
section Degree
variable (b v : Fin d → K)
end Degree
section LineIn
def LineIn (I : Ideal (MvPolynomial (Fin d) K)) (b v : Fin d → K) : Prop :=
  I ≤ lineIdeal b v
variable {I : Ideal (MvPolynomial (Fin d) K)} {b v : Fin d → K}
end LineIn
section Points
variable (b v : Fin d → K)
end Points
section Reparam
variable (b v : Fin d → K)
end Reparam
section Lift
variable {F : Type*} [Field F] [Algebra F K]
def liftPt (x : Fin d → F) : Fin d → K := fun i ↦ algebraMap F K (x i)
variable (K)
variable {K}
end Lift
end Nikodym.LowerBound


