-- Prove2me | solution 1 for GlobalTheory.UnitLemma.OrbitAll.prod_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:57:25.715258+00:00
-- url     : https://prove2.me/submissions/40c8b13e-c310-456d-9b69-3ce49859c0a1

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_ac.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KappaSumZeroAndStableSumMulZeroOfNotIntegralStatement
import Definitions.hex_b7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgIdentityProdOfUnitResultantStatement
import Definitions.hex_ba.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgebraProductIdentityStatement
import Definitions.hex_86.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLemmaLocalAnyResidueCharOfLieAlgebraStatement
import Definitions.hex_80.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLemmaUnitaryGroupEveryResidueOfLie
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.OrbitAll
open GlobalTheory.UnitLemma.Orbit
open GlobalTheory.UnitLemma Polynomial
variable {K : UQ}
namespace GlobalTheory.UnitLemma.OrbitAll
theorem _root_.solution (B₁ B₂ : InvAlg K) (f : K.O[X]) :
    aeval (B₁.prod B₂).g f = ((aeval B₁.g f, aeval B₂.g f) : B₁.A × B₂.A) :=
  Prod.ext (aeval_algHom_apply (AlgHom.fst K.O B₁.A B₂.A) (B₁.g, B₂.g) f).symm
    (aeval_algHom_apply (AlgHom.snd K.O B₁.A B₂.A) (B₁.g, B₂.g) f).symm
end GlobalTheory.UnitLemma.OrbitAll
