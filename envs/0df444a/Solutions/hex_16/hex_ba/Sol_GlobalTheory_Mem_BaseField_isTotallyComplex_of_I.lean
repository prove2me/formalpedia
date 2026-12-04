-- Prove2me | solution 1 for GlobalTheory.Mem.BaseField.isTotallyComplex_of_I
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:30:50.289486+00:00
-- url     : https://prove2.me/submissions/bc15146c-688a-4af9-942c-3d3233f18496

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_12.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGaloisSubfieldConjStable
import Definitions.hex_7c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetTypeNormPrincipal
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_b1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AuxiliaryFrameNormalizedSpaces
import Definitions.hex_74.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FoundationsPrimeFact
import Definitions.hex_4d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsBaseTwoWords

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.BaseField
namespace GlobalTheory.Mem.BaseField
theorem _root_.solution (K : IntermediateField ℚ ℂ) [NumberField K] (h : Complex.I ∈ K) :
    IsTotallyComplex K := by
  refine ⟨fun v => ?_⟩
  rw [← InfinitePlace.not_isReal_iff_isComplex]
  intro hv
  have h1 : (⟨Complex.I, h⟩ : K) * ⟨Complex.I, h⟩ = -1 := Subtype.ext Complex.I_mul_I
  have h2 := congrArg (InfinitePlace.embedding_of_isReal hv) h1
  rw [map_mul, map_neg, map_one] at h2
  nlinarith [mul_self_nonneg (InfinitePlace.embedding_of_isReal hv ⟨Complex.I, h⟩)]
end GlobalTheory.Mem.BaseField
