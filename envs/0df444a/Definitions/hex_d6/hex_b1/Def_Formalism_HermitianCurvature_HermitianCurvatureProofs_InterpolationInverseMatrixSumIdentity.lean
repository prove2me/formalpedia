-- Prove2me | Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T04:11:00.014899+00:00
-- url     : https://prove2.me/theorems/d6b10681-05de-4643-8bc2-cd81745a9a4b
-- title:
--   Interpolation Inverse Matrix Sum Identity
-- statement:
--   Definitions and structural lemmas for Interpolation Inverse Matrix Sum Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
namespace Formalism.FourierDecayAlt.P.NFx3
open Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.M Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P.NFx3
open Matrix Finset Polynomial
namespace Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
def xPoly (P : M.Par) (ρ : M.Ty P) : ℂ[X] := ∏ i ∈ Icc 1 (P.k - 1), (X + C (M.rho P ρ i : ℂ))
def lag {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℂ) (ρ : ι) : ℂ[X] :=
  ∏ σ ∈ Finset.univ.erase ρ, (C (x ρ - x σ)⁻¹ * (X - C (x σ)))
section Lin
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
end Lin
section Slices
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
  [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
variable (Xo : ActualOps k r z z' π π')
end Slices
section Main
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
  [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par} {z z' : Fin (2 * P.r + P.k + 1) → ℂ}
  {π : Mx P.k P.r → (Wp →L[ℂ] Wp)} {π' : Mx P.k P.r → (Wq →L[ℂ] Wq)}
end Main
end Formalism.FourierDecayAlt.P.NFx3
open Matrix Finset
namespace Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.NFx1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section Pair
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem sum_mul_sum (Pj : ι → Module.End ℂ V) (ho : ∀ i j, Pj i * Pj j = if i = j then Pj i else 0) (a b : ι → ℂ) :
    (∑ i, a i • Pj i) * (∑ j, b j • Pj j) = ∑ i, (a i * b i) • Pj i := by
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, ho, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
def kapOf (Pj : ι → Module.End ℂ V) (hs : ∑ i, Pj i = 1) (ho : ∀ i j, Pj i * Pj j = if i = j then Pj i else 0) :
    (ι → ℂ) →ₐ[ℂ] Q.Pr V where
  toFun f := Q.mkP (∑ i, f i • Pj i) (∑ i, star (f i) • Pj i)
  map_one' := by
    simp only [Pi.one_apply, one_smul, star_one, hs]
    rfl
  map_mul' f g := by
    simp only [Pi.mul_apply]
    rw [APL.mkPair_mul_mkPair, sum_mul_sum Pj ho, sum_mul_sum Pj ho]
    simp only [star_mul]
  map_zero' := by
    simp only [Pi.zero_apply, zero_smul, star_zero, Finset.sum_const_zero]
    rfl
  map_add' f g := by
    simp only [Pi.add_apply, add_smul, star_add, Finset.sum_add_distrib]
    rfl
  commutes' s := by
    simp only [Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← Finset.smul_sum, ← Finset.smul_sum, hs, APL.algebraMap_Pr, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one]
    rfl
end Pair
section Ops
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
  [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
end Ops
section Main
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
  [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
end Main
def padC {R : Type*} [Zero R] (m : ℕ) (ℓ : R) (C : ℕ → R) (j : ℕ) : R :=
  if j < m then C j else if j = m then ℓ else 0
def sel {R : Type*} (x00 x01 x10 x11 : R) (a b : Fin 2) : R :=
  if a = 0 then (if b = 0 then x00 else x01) else (if b = 0 then x10 else x11)
end Formalism.FourierDecayAlt.P.NFx3
namespace Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P


