-- Prove2me | Definitions.hex_19.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalisedThetaFamilyNormalisedAtStandardPrime
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalisedThetaFamilyNormalisedAtStandardPrime
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T03:13:53.85571+00:00
-- url     : https://prove2.me/theorems/19109377-f6c1-5150-a4db-cb791945ce52
-- title:
--   Normalised Theta Family Normalised At Standard Prime
-- statement:
--   Definitions and structural lemmas for Normalised Theta Family Normalised At Standard Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormalisedThetaFamilyNormalisedAtStandardPrime.lean

import Mathlib
import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
import Definitions.hex_85.hex_cc.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementIota
import Definitions.hex_42.hex_99.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_LocNormAmbOfOf
import Definitions.hex_35.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_IsTorsionPointStandardCM
import Definitions.hex_0d.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualComap
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_73.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_StdDataCmProof
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_70.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_Th0CharMulOpUTh0HalfPeriodEq
import Definitions.hex_02.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalNormalisationIntertwinerPrimeIndexStatement
import Definitions.hex_9d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CurveIdealBaseThetaVectorNormalisedEveryPlaceStatement
import Definitions.hex_39.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalNormalisationTensorPowersStatement
import Definitions.hex_e9.hex_05.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalNormalizationIntegralScalarStatement
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H (cmL CmOK matH IsIsom taylorMv)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
noncomputable section
open scoped BigOperators ComplexConjugate
namespace GlobalTheory.ThLoc.LocStd
open Formalism.L2.Th1.H (Sesq IsSelfDual IsHerm dualLat altE Th alphaQ blk4 pow4 slice imgLat)
open Formalism.L2.Th1.F (cmTheta)
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
section Base
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ)
end Base
end GlobalTheory.ThLoc.LocStd
namespace GlobalTheory.ThLoc.LocStd
open Formalism.L2.Th1.H (Sesq IsSelfDual IsHerm dualLat altE Th alphaQ blk4 pow4 slice imgLat)
open Formalism.L2.Th1.F (cmTheta)
section Reindex₂
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] (σ : n' ≃ n)
abbrev reixE : (n' → ℂ) ≃ₗ[ℂ] (n → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ σ.symm
end Reindex₂
section Main
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
end Main
end GlobalTheory.ThLoc.LocStd


