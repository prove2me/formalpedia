-- Prove2me | Definitions.hex_52.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxThetaVanishingFinite
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxThetaVanishingFinite
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:54:42.753042+00:00
-- url     : https://prove2.me/theorems/52300696-185b-54c4-90fb-b22cad38e2b0
-- title:
--   Max Theta Vanishing Finite
-- statement:
--   Definitions and structural lemmas for Max Theta Vanishing Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxThetaVanishingFinite.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_22.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieDerivativePolynomialFockArchimedeanUnitaryStatement
import Definitions.hex_35.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUniqueDual
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_7f.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommuteIsomSmul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct
noncomputable section
open scoped Classical
namespace GlobalTheory.ThKLocSS
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
def IsLineDer {n d : ℕ} {Y : Spc F E n} {W : Spc F E d} (om : Rep σ Y W) (γ : Multiplicative ℝ →* UA σ W.J)
    (Ψ Ψ₁ : Fn F n d) : Prop :=
  ∀ x, HasDerivAt (fun t : ℝ => om (1, γ (Multiplicative.ofAdd t)) Ψ x) (Ψ₁ x) 0
section Lin
variable {n d : ℕ} {Y : Spc F E n} {W : Spc F E d} (om : Rep σ Y W) (γ : Multiplicative ℝ →* UA σ W.J)
end Lin
end GlobalTheory.ThKLocSS
namespace GlobalTheory.ThKLocSS
open GlobalTheory.ThetaFac
end GlobalTheory.ThKLocSS
end


