-- Prove2me | solution 1 for GlobalTheory.ConjValChar.conj_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:46:06.46485+00:00
-- url     : https://prove2.me/submissions/84096c36-0896-4b26-a4d9-bc66a5fbaebd

import Mathlib
import Definitions.hex_6a.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LatticeNormTransport
import Definitions.hex_4f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfTameLoc
import Definitions.hex_67.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatHeckeCharacterTrivialCongruentUnits
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_d2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharFiniteOrderUnitIdele
import Definitions.hex_85.hex_89.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExGen
import Definitions.hex_65.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjugateCmValueCharacterPermutedWeight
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
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.CMVal
open GlobalTheory GlobalTheory.ConjValChar
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.CMVal
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
variable [IsCMField E] {φ : I → E →+* ℂ} {σ : ℂ ≃+* ℂ} {p : Equiv.Perm I} {hp : ∀ i x, σ (φ i x) = φ (p i) x}
  {χ : HChar E} {m : I → ℤ} {hχ : HasInf χ φ m}
namespace GlobalTheory.ConjValChar
theorem _root_.solution (ψ : E →+* ℂ) (k : maximalRealSubfield E) :
    starRingEnd ℂ (ψ (algebraMap (maximalRealSubfield E) E k)) = ψ (algebraMap (maximalRealSubfield E) E k) := by
  rw [← IsCMField.complexEmbedding_complexConj, AlgEquiv.commutes]
end GlobalTheory.ConjValChar
