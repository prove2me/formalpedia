-- Prove2me | solution 1 for GlobalTheory.SteinitzOrder.exists_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:22:55.329217+00:00
-- url     : https://prove2.me/submissions/3839b752-a557-4f98-b0bd-eaf9ef1a655a

import Mathlib
import Definitions.hex_d3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableRisingS
import Definitions.hex_57.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIntegersOfMemHatO
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
import Definitions.hex_9e.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicCompactDensity_ExistsNatLocal
import Definitions.hex_f5.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderLatticeEqSteinitzFormCm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.SteinitzOrder
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E]
local notation "𝔽" => maximalRealSubfield E
local notation "cc" => IsCMField.complexConj E
namespace GlobalTheory.SteinitzOrder
theorem _root_.solution {z : 𝔽} (h : IsIntegral ℤ (z : E)) : ∃ r : OF E, algebraMap (OF E) 𝔽 r = z :=
  ⟨⟨z, (isIntegral_algHom_iff ((𝔽).subtype.toIntAlgHom) Subtype.val_injective).1 h⟩, rfl⟩
end GlobalTheory.SteinitzOrder
