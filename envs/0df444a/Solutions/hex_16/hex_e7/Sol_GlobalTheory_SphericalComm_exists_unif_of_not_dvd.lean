-- Prove2me | solution 1 for GlobalTheory.SphericalComm.exists_unif_of_not_dvd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:28:17.479309+00:00
-- url     : https://prove2.me/submissions/8d830d75-adf7-4019-af2a-5f49b1fe377b

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_e3.hex_54.Def_Formalism_LocalToGlobal_IndefiniteReal_IndefiniteWeightData
import Definitions.hex_3d.hex_d2.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeTupleStatement
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_c5.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetOperatorsCommOfAntiInvolution
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_0e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAntiStatement
import Definitions.hex_47.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabelStatement
import Definitions.hex_b3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeOperatorOffDifferent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SphericalComm
theorem solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (P : HeightOneSpectrum (𝓞 E)) (h : ¬ P.asIdeal ∣ differentIdeal (𝓞 F) (𝓞 E)) :
    ∃ x : 𝓞 F, ∃ y : 𝓞 E, (y : E) = algebraMap F E (x : F) ∧ y ∈ P.asIdeal ∧ y ∉ P.asIdeal ^ 2 := by
  by_contra hne
  push Not at hne
  apply h
  have hle : (P.asIdeal.under (𝓞 F)).map (algebraMap (𝓞 F) (𝓞 E)) ≤ P.asIdeal ^ 2 := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    exact hne x _ rfl hx
  haveI := P.isMaximal
  haveI : (P.asIdeal.under (𝓞 F)).IsMaximal := Ideal.IsMaximal.under _ _
  have hb : P.asIdeal.under (𝓞 F) ≠ ⊥ := Ideal.under_ne_bot _ P.ne_bot
  have := pow_sub_one_dvd_differentIdeal (𝓞 F) P.asIdeal 2 hb (Ideal.dvd_iff_le.2 hle)
  simpa using this
