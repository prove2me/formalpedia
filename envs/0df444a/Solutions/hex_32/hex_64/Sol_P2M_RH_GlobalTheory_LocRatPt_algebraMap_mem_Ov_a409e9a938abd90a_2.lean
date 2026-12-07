-- Prove2me | solution 2 for P2M_RH_GlobalTheory_LocRatPt_algebraMap_mem_Ov_a409e9a938abd90a
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:33:09.300499+00:00
-- url     : https://prove2.me/submissions/0b57d0d0-adf1-42cf-8c7d-b79b9571eb7a

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_00.hex_9c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_01.hex_34.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CocycleMultiplicative
import Definitions.hex_9e.hex_83.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_LocalPointsIntegralAlmostAll
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_4a.hex_5c.Thm_GlobalTheory_LocRatPt_algebraMap_mem_Ov

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LocRatPt
open scoped ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem _root_.solution {w : Pl E} {x : E} (h : w.valuation E x ≤ 1) :
    algebraMap E (w.adicCompletion E) x ∈ Ov E w := by
  first
  | exact (GlobalTheory.LocRatPt.algebraMap_mem_Ov h)
  | (intros; exact (GlobalTheory.LocRatPt.algebraMap_mem_Ov h))
  | (apply GlobalTheory.LocRatPt.algebraMap_mem_Ov <;> first | assumption | infer_instance)
