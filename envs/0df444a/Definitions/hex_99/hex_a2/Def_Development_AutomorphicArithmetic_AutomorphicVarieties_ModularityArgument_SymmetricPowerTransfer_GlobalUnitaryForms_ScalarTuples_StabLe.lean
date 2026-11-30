-- Prove2me | Definitions.hex_99.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_StabLe
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_StabLe
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T18:19:50.543523+00:00
-- url     : https://prove2.me/theorems/99a2072c-6966-51a7-9f8d-b1ffb9979cbe
-- title:
--   Stab Le
-- statement:
--   Definitions and structural lemmas for Stab Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/ScalarTuples/StabLe.lean

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_c1.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FormsFin
import Definitions.hex_12.hex_ce.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsIntConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.V.Z.Sym.Glob
open Matrix Loc Polynomial
section Abs
variable {O : Type} [CommRing O]
end Abs
section DSide
variable {K : Type} [Field K] {Δ τ : K}
theorem mt_sq (G : Matrix (Fin 2) (Fin 2) (Lsq K Δ)) (hd : G.det = 1) (ht : G.trace = algebraMap K _ τ) :
    G * G = (-1 : K) • (1 : Matrix (Fin 2) (Fin 2) (Lsq K Δ)) + τ • G := by
  have hd' : G 0 0 * G 1 1 - G 0 1 * G 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact hd
  have ht' : G 0 0 + G 1 1 = algebraMap K _ τ := by rw [← ht, Matrix.trace_fin_two]
  have hs : ∀ x : Lsq K Δ, τ • x = (G 0 0 + G 1 1) * x := fun x => by rw [ht', Algebra.smul_def]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hs]
    linear_combination -hd'
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hs]
    ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hs]
    ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hs]
    linear_combination -hd'
def jA (γ : DX Δ) (h : HasTr γ τ) : Etau K τ →ₐ[K] Matrix (Fin 2) (Fin 2) (Lsq K Δ) :=
  QuadraticAlgebra.lift ⟨mt γ, mt_sq _ h.1 h.2⟩
end DSide
section USide
variable {K : Type} [Field K] {Δ τ : K}
end USide
end UpperTheory.V.Z.Sym.Glob


