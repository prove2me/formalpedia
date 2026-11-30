-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PtDx.step_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:49:25.763874+00:00
-- url     : https://prove2.me/submissions/cd0abbb5-20be-43ef-828a-614b1a11a4a3

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_1f.hex_6d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemFlagSubIff
import Definitions.hex_a9.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemFirstLatticeIff
import Theorems.hex_1d.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtDx_mem_flagSub_iff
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
variable {Sg : Type} {r s : Sg → ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Num.PtDx
theorem _root_.solution (i : Fin n) (a : F) (k : Fin n → F)
    (hk : k ∈ flagSub (Pi.basisFun F (Fin n)) (i : ℕ)) :
    (∀ j : Fin n, (i : ℕ) + 1 ≤ (j : ℕ) → (a • Pi.basisFun F (Fin n) i + k) j = 0) ∧
      (a • Pi.basisFun F (Fin n) i + k) i = a := by
  have hk' := (mem_flagSub_iff i k).1 hk
  constructor
  · intro j hj
    have hne : j ≠ i := by rintro rfl; omega
    simp [Pi.single_apply, hne, hk' j (by omega)]
  · simp [hk' i le_rfl]
end GlobalTheory.CompanionTheory.Ar.Num.PtDx
