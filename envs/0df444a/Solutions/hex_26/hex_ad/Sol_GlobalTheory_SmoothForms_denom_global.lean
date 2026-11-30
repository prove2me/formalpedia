-- Prove2me | solution 1 for GlobalTheory.SmoothForms.denom_global
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:50:13.662304+00:00
-- url     : https://prove2.me/submissions/2aad43c5-db05-433e-b300-0db89538875f

import Mathlib
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_c4.hex_25.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsNatMulIsIntegral
import Definitions.hex_01.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsNatMulMemRingOfIntegers
import Definitions.hex_96.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormNatCastAdicCompletionLeOne
import Definitions.hex_72.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsNatMulNormLeOne
import Definitions.hex_52.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormNatCastLe
import Definitions.hex_22.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulApply
import Definitions.hex_cd.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLatticeDenominatorHeightBoundProof
import Theorems.hex_3d.hex_57.Thm_GlobalTheory_AdicNormZpowEstimates_exists_denominator


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms Matrix
open NumberField IsDedekindDomain
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SmoothForms
namespace GlobalTheory.SmoothForms
theorem _root_.solution {F : Type} [Field F] [NumberField F] (H : HeightOneSpectrum (𝓞 F) → NNReal)
    (hH : ∀ v, 1 ≤ H v) (hf : (Function.mulSupport H).Finite) :
    ∃ d : ℕ, 0 < d ∧ (d : NNReal) ≤ ∏ᶠ v, H v ∧
      ∀ v, ∀ y : v.adicCompletion F, ‖y‖₊ ≤ H v → ‖(d : v.adicCompletion F) * y‖ ≤ 1 := by
  first
  | exact @_root_.GlobalTheory.AdicNormZpowEstimates.exists_denominator
  | exact _root_.GlobalTheory.AdicNormZpowEstimates.exists_denominator
  | (apply _root_.GlobalTheory.AdicNormZpowEstimates.exists_denominator <;> assumption)
  | (intros; apply _root_.GlobalTheory.AdicNormZpowEstimates.exists_denominator <;> assumption)
  | (intros; apply @_root_.GlobalTheory.AdicNormZpowEstimates.exists_denominator <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.AdicNormZpowEstimates.exists_denominator ..)
end GlobalTheory.SmoothForms
