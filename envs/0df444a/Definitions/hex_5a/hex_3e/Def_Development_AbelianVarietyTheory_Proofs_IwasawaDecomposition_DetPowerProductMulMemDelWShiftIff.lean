-- Prove2me | Definitions.hex_5a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetPowerProductMulMemDelWShiftIff
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetPowerProductMulMemDelWShiftIff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T07:30:46.899232+00:00
-- url     : https://prove2.me/theorems/5a3efd51-ac9a-570c-9eae-656631d77355
-- title:
--   Det Power Product Mul Mem Del WShift Iff
-- statement:
--   Definitions and structural lemmas for Det Power Product Mul Mem Del WShift Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetPowerProductMulMemDelWShiftIff.lean

import Mathlib
import Definitions.hex_72.hex_70.Def_Formalism_UnipotentAdelicQuotients_WeylLatDual
import Definitions.hex_6e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFunApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.DetShiftWeyl
open MvPolynomial WeylLatticeDuality GlobalTheory.IntegralityCompare
def polFunAdd (K : Type) [CommRing K] (T : Type) (N : ℕ) :
    MvPolynomial (T × Fin N × Fin N) K →+ ((T → Matrix (Fin N) (Fin N) K) → K) where
  toFun := polFun
  map_zero' := by funext y; simp [polFun]
  map_add' := by intro a b; funext y; simp [polFun]
def detMul (K : Type) [CommRing K] {T : Type} [Fintype T] (N : ℕ) (k : T → ℕ) :
    ((T → Matrix (Fin N) (Fin N) K) → K) →+ ((T → Matrix (Fin N) (Fin N) K) → K) :=
  AddMonoidHom.mulLeft (fun y => ∏ τ, (y τ).det ^ k τ)
def detPoly (K : Type) [CommRing K] {T : Type} [Fintype T] (N : ℕ) (k : T → ℕ) : MvPolynomial (T × Fin N × Fin N) K :=
  ∏ τ, (Matrix.of fun a b : Fin N => (X (τ, a, b) : MvPolynomial (T × Fin N × Fin N) K)).det ^ k τ
end GlobalTheory.DetShiftWeyl
end


