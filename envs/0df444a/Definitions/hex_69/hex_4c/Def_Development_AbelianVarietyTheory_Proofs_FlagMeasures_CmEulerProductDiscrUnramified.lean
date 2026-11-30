-- Prove2me | Definitions.hex_69.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmEulerProductDiscrUnramified
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmEulerProductDiscrUnramified
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T06:57:37.947741+00:00
-- url     : https://prove2.me/theorems/694c36a5-57ee-46e1-9eaf-5f7188566f28
-- title:
--   Cm Euler Product Discr Unramified
-- statement:
--   Definitions and structural lemmas for Cm Euler Product Discr Unramified, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CmEulerProductDiscrUnramified.lean

import Mathlib
import Definitions.hex_a7.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualUnramifiedPlaces
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_c7.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFieldAdicCompletionTensorOfInert
import Definitions.hex_4f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotIsFieldAdicCompletionTensorOfSplit
import Definitions.hex_93.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadraticUnramifiedIffInertOrSplit
import Definitions.hex_29.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootDiscrGeThreeHalvesOfIsTotallyComplex
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
namespace GlobalTheory.DensityEuler
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
def conjInt (hc : Formalism.BasicNotions.CMData F E) : 𝓞 E →ₐ[𝓞 F] 𝓞 E := RingOfIntegers.mapAlgHom hc.sig
omit [NumberField F] [StarRing E] in
theorem isMaximal_of_mem (v : HeightOneSpectrum (𝓞 F)) {P : Ideal (𝓞 E)}
    (hP : P ∈ v.asIdeal.primesOver (𝓞 E)) : P.IsMaximal := by
  have := hP.1
  have := hP.2
  exact hP.1.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P)
def fibreEquiv (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] :
    (Σ v : HeightOneSpectrum (𝓞 F), v.asIdeal.primesOver (𝓞 E)) ≃
      {P : Ideal (𝓞 E) // P.IsMaximal} :=
  Equiv.ofBijective (fun x => ⟨x.2.1, isMaximal_of_mem x.1 x.2.2⟩) <| by
    constructor
    · rintro ⟨v, P, hP⟩ ⟨w, Q, hQ⟩ h
      obtain rfl : P = Q := congrArg Subtype.val h
      obtain rfl : v = w := HeightOneSpectrum.ext (hP.2.over.trans hQ.2.over.symm)
      rfl
    · rintro ⟨P, hP⟩
      have hm : (P.under (𝓞 F)).IsMaximal := Ideal.IsMaximal.under _ P
      exact ⟨⟨⟨P.under (𝓞 F), hm.isPrime,
        Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField F)⟩,
        P, hP.isPrime, ⟨rfl⟩⟩, rfl⟩
end GlobalTheory.DensityEuler


