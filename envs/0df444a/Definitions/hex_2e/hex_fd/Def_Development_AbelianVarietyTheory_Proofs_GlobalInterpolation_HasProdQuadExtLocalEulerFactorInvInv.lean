-- Prove2me | Definitions.hex_2e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HasProdQuadExtLocalEulerFactorInvInv
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HasProdQuadExtLocalEulerFactorInvInv
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:34:01.867345+00:00
-- url     : https://prove2.me/theorems/2efd4925-b47e-51b3-a2bd-b3d8538cd8a2
-- title:
--   Has Prod Quad Ext Local Euler Factor Inv Inv
-- statement:
--   Definitions and structural lemmas for Has Prod Quad Ext Local Euler Factor Inv Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HasProdQuadExtLocalEulerFactorInvInv.lean

import Mathlib
import Definitions.hex_c9.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDualIndex
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSubConjNotMem
import Definitions.hex_c7.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFieldAdicCompletionTensorOfInert
import Definitions.hex_4f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotIsFieldAdicCompletionTensorOfSplit
import Definitions.hex_93.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadraticUnramifiedIffInertOrSplit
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
namespace GlobalTheory.EtaEulerProduct
open scoped TensorProduct Pointwise
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex GlobalTheory.SelfDualLatticeCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
def below (F : Type) [Field F] [NumberField F] [Algebra F E] (P : {P : Ideal (𝓞 E) // P.IsMaximal}) :
    HeightOneSpectrum (𝓞 F) :=
  HeightOneSpectrum.under (𝓞 F) (⟨P.1, P.2.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField P.2
    (RingOfIntegers.not_isField E)⟩ : HeightOneSpectrum (𝓞 E))
omit [StarRing E] in

def fibreEquiv (v : HeightOneSpectrum (𝓞 F)) :
    {P : {P : Ideal (𝓞 E) // P.IsMaximal} // below F P = v} ≃ v.asIdeal.primesOver (𝓞 E) where
  toFun P := ⟨P.1.1, P.1.2.isPrime, ⟨by obtain ⟨P, rfl⟩ := P; rfl⟩⟩
  invFun P := ⟨⟨P.1, by
      have := P.2.1
      have := P.2.2
      have := v.isMaximal
      exact Ideal.IsMaximal.of_liesOver_isMaximal P.1 v.asIdeal⟩,
    HeightOneSpectrum.ext P.2.2.over.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
end GlobalTheory.EtaEulerProduct


