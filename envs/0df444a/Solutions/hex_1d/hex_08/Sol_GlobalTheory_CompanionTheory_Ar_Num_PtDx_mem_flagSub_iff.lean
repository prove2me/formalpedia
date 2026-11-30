-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PtDx.mem_flagSub_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:37:27.398501+00:00
-- url     : https://prove2.me/submissions/f1cb420b-1b21-4e66-b01e-badd7ee95dde

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_1f.hex_6d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemFlagSubIff
import Definitions.hex_a9.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemFirstLatticeIff
import Theorems.hex_ea.hex_27.Thm_UpperTheory_Reformulated_B_Qi34_mem_flagSub_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PtDx
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.GR ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
variable {o C : Type} [CommRing o] [Field C] [Algebra o C] (RC : Subalgebra o C)
  {F : Type} [Field F] {n : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Num.PtDx
theorem _root_.solution (i : ℕ) (x : Fin n → F) :
    x ∈ flagSub (Pi.basisFun F (Fin n)) i ↔ ∀ j : Fin n, i ≤ (j : ℕ) → x j = 0 :=
  _root_.UpperTheory.Reformulated.B.Qi34.mem_flagSub_iff i x
end GlobalTheory.CompanionTheory.Ar.Num.PtDx
