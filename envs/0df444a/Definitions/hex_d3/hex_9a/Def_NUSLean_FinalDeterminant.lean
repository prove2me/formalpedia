-- Prove2me | Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
-- name    : NUSLean_FinalDeterminant
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T03:18:31.009704+00:00
-- url     : https://prove2.me/theorems/d39a16e4-7212-4fb5-8486-d1480f5eb4fd
-- title:
--   Final Determinant
-- statement:
--   Definitions and structural lemmas for Final Determinant, from Xinjie He (xinjiegit/ben_27_formalization; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Near-quadratic lower bound for sets in F_p with no unique sum development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/FinalDeterminant.lean

import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply


set_option autoImplicit false
namespace NUS
open Finset Matrix
def castZQ {n : ℕ} : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℚ) where
  toFun v i := v i
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
noncomputable def quotientCoordsZ {n K : ℕ} {Q : Submodule ℤ (Fin n → ℤ)}
    (b : Module.Basis (Fin K) ℤ ((Fin n → ℤ) ⧸ Q))
    (x : (Fin n → ℤ) ⧸ Q) : Fin K → ℤ := fun k => b.repr x k
noncomputable def quotientCoordsQ {n K : ℕ} {Q : Submodule ℤ (Fin n → ℤ)}
    (b : Module.Basis (Fin K) ℤ ((Fin n → ℤ) ⧸ Q))
    (x : (Fin n → ℤ) ⧸ Q) : Fin K → ℚ := fun k => b.repr x k
end NUS


