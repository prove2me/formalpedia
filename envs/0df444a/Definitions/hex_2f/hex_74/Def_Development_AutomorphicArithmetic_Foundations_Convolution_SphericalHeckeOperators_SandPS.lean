-- Prove2me | Definitions.hex_2f.hex_74.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SandPS
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SandPS
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-30T15:51:36.56473+00:00
-- url     : https://prove2.me/theorems/2f7478ee-c42d-5e6a-a22d-2bf6ac3225a9
-- title:
--   Sand PS
-- statement:
--   Definitions and structural lemmas for Sand PS, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/SandPS.lean

import Definitions.hex_c5.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SymSum
import Definitions.hex_47.hex_7b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_DcoShape
import Definitions.hex_fa.hex_94.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_EigBasis
import Definitions.hex_bb.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_VandSum
import Definitions.hex_a0.hex_c4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_Mac
import Definitions.hex_94.hex_13.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_HlEval
import Definitions.hex_fc.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_GapDom
import Definitions.hex_96.hex_45.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_PsDimDecomp
import Definitions.hex_1c.hex_04.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_IntegralConv
import Definitions.hex_22.hex_09.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_ThPMul
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
import Theorems.hex_48.hex_be.Thm_GroundTheory_Automorphic_Parabolic_isSmooth_parabolicInd
import Theorems.hex_af.hex_9f.Thm_GroundTheory_Automorphic_indicator_mem_locallyConstantCompactSupport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa UpperTheory.ConvolutionTheory.H
open GroundTheory.Automorphic.HeckeAlgebra GroundTheory.Automorphic.Parabolic
noncomputable section
section SlopeTestRemainingChoices
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
abbrev Wz (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    (z : Fin n → ℂˣ) : Submodule ℂ (GL (Fin n) F → ℂ) :=
  principalSeriesSpace F n (paramChar F z)
abbrev rz (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    (z : Fin n → ℂˣ) : Representation ℂ (GL (Fin n) F) (Wz F z) :=
  principalSeries F n (paramChar F z)
abbrev Vz (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    (z : Fin n → ℂˣ) : Submodule ℂ (Wz F z) :=
  fixedVectors (rz F z) (iwahori F n)
theorem sm (z : Fin n → ℂˣ) (v : Wz F z) : v ∈ smoothVectors (rz F z) :=
  isSmooth_parabolicInd (F := F) (n := n) (β := (id : Fin n → Fin n)) (charRep (paramChar F z)) v
def evy (z : Fin n → ℂˣ) (y : GL (Fin n) F) : Module.Dual ℂ (Wz F z) :=
  (LinearMap.proj y).comp (Wz F z).subtype
theorem oneK_mem : oneK F n ∈ locallyConstantCompactSupport (GL (Fin n) F) ℂ ℂ :=
  indicator_mem_locallyConstantCompactSupport (isCompact_integralGL F n) (isOpen_integralGL F n) 1
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)] (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure]
def act (z : Fin n → ℂˣ) {φ : GL (Fin n) F → ℂ} (hφ : φ ∈ locallyConstantCompactSupport (GL (Fin n) F) ℂ ℂ) :
    Module.End ℂ (Wz F z) where
  toFun := heckeAct μ (rz F z) φ
  map_add' v w := heckeAct_add_right hφ (sm z v) (sm z w)
  map_smul' c v := heckeAct_smul_right hφ c (sm z v)
end SlopeTestRemainingChoices
end


