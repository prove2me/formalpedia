-- Prove2me | Definitions.hex_f9.hex_fa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FormMemLin
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_FormMemLin
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:27:32.127037+00:00
-- url     : https://prove2.me/theorems/f9fa2ec9-2b2b-5d69-91f4-ed4606695da2
-- title:
--   Form Mem Lin
-- statement:
--   Definitions and structural lemmas for Form Mem Lin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FormMemLin.lean

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_6d.hex_71.Def_ReciprocityTheory_DualLattices_ExistsSmulMemOfMemSpan
import Definitions.hex_14.hex_25.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ComapFgOfValuationRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
namespace PositivityTheory.HtPt.Rh
section
variable {C : Type} [Field C] (R : Type) [CommRing R] [Algebra R C]
def formR (p : ℕ) (ι : Type) [Fintype ι] : (ι → R) →ₗ[R] ((ι → ZMod p) → R) where
  toFun l x := ∑ i, l i * ((x i).val : R)
  map_add' l l' := by ext x; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c l := by ext x; simp [Finset.mul_sum, mul_assoc]
variable (C) in

def toC (X : Type) : (X → R) →ₗ[R] (X → C) := (Algebra.linearMap R C).compLeft X
variable {R}
end
end PositivityTheory.HtPt.Rh


