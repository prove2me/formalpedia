-- Prove2me | solution 1 for BN.succAboveStrictMono_bijective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:58:56.455122+00:00
-- url     : https://prove2.me/submissions/e6f8f203-f0c9-40e0-b79c-3b8ae0bae951

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Theorems.hex_4d.hex_61.Thm_BN_exists_eq_succAbove_of_strictMono

set_option autoImplicit true
open Function Matrix
open BN
variable {m n : Type*} [LinearOrder m] [LinearOrder n]
namespace BN
theorem _root_.solution : Bijective succAboveStrictMono := by
  refine ⟨fun a b h ↦ ?_, fun S ↦ ?_⟩
  · simpa [succAboveStrictMono, Fin.succAbove_left_inj] using congrArg Subtype.val h
  · obtain ⟨k, hk⟩ := exists_eq_succAbove_of_strictMono S.2
    exact ⟨k, Subtype.ext hk.symm⟩
end BN
