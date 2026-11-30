-- Prove2me | solution 1 for GlobalTheory.NormDl.tr_subHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:56:07.151894+00:00
-- url     : https://prove2.me/submissions/ec9a99d6-cf59-4c6c-af1f-52e8d0c9e516

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstUpperTriangularHahnMulAndOne
import Definitions.hex_15.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaBasisLinearCombination
import Definitions.hex_fd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowHeckeNorm
import Theorems.hex_e3.hex_10.Thm_GlobalTheory_NormDl_coeff_subHom
import Theorems.hex_56.hex_2c.Thm_GlobalTheory_NormDl_coeff_tr
import Theorems.hex_be.hex_6b.Thm_GlobalTheory_CyclotomicQExpansion_eOm_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue GlobalTheory.ThAdd
open scoped MatrixGroups
open GlobalTheory GlobalTheory.NormDl
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] (ε : Ω →+* ℂ)
namespace GlobalTheory.NormDl
theorem _root_.solution (i j : ℚ) (d : ℕ) [NeZero d] (φ : HahnSeries ℚ Ω) :
    subHom ε j 1 (subHom ε i d φ) = subHom ε (i + j) d φ := by
  ext r
  rw [coeff_tr, coeff_subHom, coeff_subHom, mul_add, eOm_add]; ring
end GlobalTheory.NormDl
