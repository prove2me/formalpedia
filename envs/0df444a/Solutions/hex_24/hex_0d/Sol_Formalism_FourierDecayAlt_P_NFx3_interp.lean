-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx3.interp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T15:53:00.299748+00:00
-- url     : https://prove2.me/submissions/54aad39e-5d1d-4ee8-bc8e-10f05bb089b4

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Theorems.hex_98.hex_79.Thm_Formalism_FourierDecayAlt_P_NFx3_interpolation_inverse_matrix_sum_identity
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
open Matrix Finset Polynomial
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.NFx1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem solution {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (e : M →ₗ[ℂ] N) (he : Function.Injective e) (F : ℂ → Module.End ℂ M) (m : ℕ) (c : ℕ → M → N)
    (h : ∀ Y v, e (F Y v) = ∑ j ∈ Finset.range m, Y ^ j • c j v) :
    ∃ C : ℕ → Module.End ℂ M, ∀ Y, F Y = ∑ j ∈ Finset.range m, Y ^ j • C j := by
--EXTRA--
  have hinj : Function.Injective (fun i : Fin m => ((i : ℕ) : ℂ)) := fun a b hab => Fin.ext (by simpa using hab)
  have hdet : IsUnit (Matrix.vandermonde (fun i : Fin m => ((i : ℕ) : ℂ))).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)
  exact Formalism.FourierDecayAlt.P.NFx3.interpolation_inverse_matrix_sum_identity e he F m c h _ _
    (Matrix.nonsing_inv_mul _ hdet)

