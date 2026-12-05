-- Prove2me | solution 1 for GlobalTheory.VacInert.placeIdem_facts
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:40:55.658838+00:00
-- url     : https://prove2.me/submissions/48b3a44e-7c45-4be9-9524-d225c3e8e412

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_94.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumPowersUnramifiedEtaTildeStatement
import Definitions.hex_1f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumTwistHeckeCharactersStatement
import Definitions.hex_d2.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumUniqueOnThetaFunctionsStatement
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormOneRootCongruentOddHostField
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_75.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumFixesVacuumNonSplitPlaceUnramified

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.VacInert
variable {D : D7}
theorem solution {v : HeightOneSpectrum (𝓞 D.host.F)} {ε : AF D.host.F} (hε : IsPlaceIdem D v ε) :
    ε * ε = ε ∧ infPart D (algebraMap (AF D.host.F) (AE D) ε) = 0 ∧
      finPart D (algebraMap (AF D.host.F) (AE D) ε) ∈ intAE D := by
  obtain ⟨α, rfl, h1, h0⟩ := hε
  refine ⟨Prod.ext (mul_zero _) (Subtype.ext (funext fun w => ?_)), TensorProduct.zero_tmul _ _,
    AddSubgroup.subset_closure ⟨α, fun w => ?_, 1, rfl⟩⟩
  · change evalV D.host.F w α * evalV D.host.F w α = evalV D.host.F w α
    by_cases hw : w = v
    · rw [hw, h1, one_mul]
    · rw [h0 w hw, zero_mul]
  · by_cases hw : w = v
    · rw [hw, h1]; exact one_mem _
    · rw [h0 w hw]; exact zero_mem _
