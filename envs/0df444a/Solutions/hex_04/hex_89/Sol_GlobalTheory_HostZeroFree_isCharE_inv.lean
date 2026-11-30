-- Prove2me | solution 1 for GlobalTheory.HostZeroFree.isCharE_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:13:34.159258+00:00
-- url     : https://prove2.me/submissions/8dcf2971-e4bc-4cc9-908f-82a57bf2008b

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_c6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfEqOnCoprime
import Definitions.hex_d5.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RiemannZetaNeZeroOfMemIoo
import Definitions.hex_5a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DirichletLZeroSymmetry
import Definitions.hex_d3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoprimeFourMulTwoPow
import Theorems.hex_e1.hex_b8.Thm_GlobalTheory_HostZeroFree_chi0_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.HostZeroFree
namespace GlobalTheory.HostZeroFree
theorem _root_.solution {n q d N : ℕ} {χ : DirichletCharacter ℂ N} (h : GlobalTheoryTheory.IsCharE n q d χ) :
    GlobalTheoryTheory.IsCharE n q d χ⁻¹ := by
  obtain ⟨hp, i, ξ, hξ, hv⟩ := h
  refine ⟨?_, i, ξ⁻¹, ?_, fun a ha => ?_⟩
  · rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]; exact hp
  · rw [DirichletCharacter.Even, MulChar.inv_apply_eq_inv', (hξ : ξ (-1) = 1), inv_one]
  · rw [MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv', hv a ha, mul_inv, chi0_inv]
end GlobalTheory.HostZeroFree
