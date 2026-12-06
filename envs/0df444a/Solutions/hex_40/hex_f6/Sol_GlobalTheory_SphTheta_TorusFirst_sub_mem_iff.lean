-- Prove2me | solution 1 for GlobalTheory.SphTheta.TorusFirst.sub_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:44:09.218311+00:00
-- url     : https://prove2.me/submissions/214d36da-925e-47d6-8687-7280f5638a41

import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_c8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumOpTransversal
import Definitions.hex_72.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergQuotientOpSumVacuumCommensurableSelfDuStatement
import Definitions.hex_74.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeisenbergInvariantLinearFormIsotropicVacuStatement
import Definitions.hex_5e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelFormValueTorusGeneratorFirstGroup
import Theorems.hex_00.hex_47.Thm_GlobalTheory_SphTheta_TorusFirst_mem_intL_iff_mul
import Theorems.hex_2c.hex_52.Thm_GlobalTheory_SphTheta_TorusFirst_mk_liftO
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil GlobalTheory.SphTheta ValuativeRel Classical
open GlobalTheory.LFun (HasSatU IsSatVecU heckeVec)
open GlobalTheory.LGrp (bcParam extProd)
open GlobalTheory.WeilM (UG IsQuad Darboux symp sbClass SB IsWeilB IsWeilPair TestClass schr dbl diagCols)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalThetaInertPlace (str chi IsUnramAdd)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SphTheta GlobalTheory.SphTheta.TorusFirst
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
theorem solution {ϖ : L} {σ : L →+* L} {q : ℕ} (hU : IsUnramInv ϖ σ q) (hϖ : ϖ ≠ 0) {z : L} (hz : ϖ * z ∈ intL L)
    (c : ResF L) : z - ϖ⁻¹ * liftR c ∈ intL L ↔ c = Ideal.Quotient.mk (IsLocalRing.maximalIdeal (OV L)) (⟨ϖ * z, hz⟩ : OV L) := by
  have e : ϖ * (z - ϖ⁻¹ * liftR c) = (((⟨ϖ * z, hz⟩ : OV L) - liftO c : OV L) : L) := by
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hϖ, one_mul]
    rfl
  rw [mem_intL_iff_mul hU, e, ← Valuation.mem_maximalIdeal_iff, ← Ideal.Quotient.eq, mk_liftO, eq_comm]
