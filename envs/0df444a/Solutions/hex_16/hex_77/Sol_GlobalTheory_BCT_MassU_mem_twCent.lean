-- Prove2me | solution 1 for GlobalTheory.BCT.MassU.mem_twCent
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T00:22:15.241063+00:00
-- url     : https://prove2.me/submissions/31c0676c-2eb9-4b80-9d98-3fb465d867d5

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Definitions.hex_57.hex_b4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_TwistedGLMassFormulaStatement
import Definitions.hex_9a.hex_06.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_UnitaryMassFormula
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.MassU
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}

theorem solution (c : R →+* R) (B g : GL (Fin n) R) :
    g ∈ twCent (thetaGL n c) (B * (PhiU n R)⁻¹) ↔ g * B = B * tau n c g := by
  change g * (B * (PhiU n R)⁻¹) = (B * (PhiU n R)⁻¹) * thetaGL n c g ↔ g * B = B * tau n c g
  have hth : thetaGL n c g = PhiU n R * tau n c g * (PhiU n R)⁻¹ := rfl
  rw [hth]
  simp only [mul_assoc, inv_mul_cancel_left]
  rw [← mul_assoc g B, ← mul_assoc B (tau n c g)]
  exact mul_left_inj (PhiU n R)⁻¹
