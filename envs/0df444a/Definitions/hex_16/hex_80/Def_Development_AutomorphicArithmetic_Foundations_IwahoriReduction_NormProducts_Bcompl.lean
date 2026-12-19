-- Prove2me | Definitions.hex_16.hex_80.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_Bcompl
-- name    : Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_Bcompl
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T17:20:02.586822+00:00
-- url     : https://prove2.me/theorems/1680bd17-4953-57eb-bdcc-ff9b32094469
-- title:
--   Bcompl
-- statement:
--   Definitions and structural lemmas for Bcompl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/Bcompl.lean

import Mathlib
import Definitions.hex_da.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_LUnH
import Definitions.hex_50.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitEvalEqKummerClassStatement
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.Kd.K4 Polynomial
open scoped Matrix MatrixGroups
namespace UpperTheory.Kd.K4.BoundedComplement
section Abs
variable {R : Type*} [CommRing R] (p : R) {M : Type*} [AddCommGroup M] [Module R M]
def IsS (x : ℕ → M) (s : M) : Prop :=
  ∀ n, ∃ y : M, s = ∑ k ∈ Finset.range n, p ^ k • x k + p ^ n • y
end Abs
section Conc
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {ε : Ω →+* ℂ}
end Conc
end UpperTheory.Kd.K4.BoundedComplement


