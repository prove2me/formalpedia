-- Prove2me | solution 1 for GlobalTheory.ChowZeroExt.exists_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T19:00:50.034816+00:00
-- url     : https://prove2.me/submissions/6085813c-e184-40f9-83ea-eafeef3c3640

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_7c.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialSolvabilityTransferAlgClosedFieldsStatement
import Definitions.hex_80.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishTransferOfVanishOverAlgebraicClosureStatement
import Definitions.hex_f1.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormZeroSetExtensionFieldIffCommonConeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.HSChoice
open GlobalTheory GlobalTheory.ChowZeroExt
namespace GlobalTheory.ChowZeroExt
theorem _root_.solution {Ω : Type} [Field Ω] {N : ℕ} {y : Fin N → Ω} (hy : y ≠ 0) :
    ∃ z : Fin N → Ω, ∑ j, z j * y j = 1 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  refine ⟨Pi.single j (y j)⁻¹, ?_⟩
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]
    exact inv_mul_cancel₀ hj
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ j) h
end GlobalTheory.ChowZeroExt
