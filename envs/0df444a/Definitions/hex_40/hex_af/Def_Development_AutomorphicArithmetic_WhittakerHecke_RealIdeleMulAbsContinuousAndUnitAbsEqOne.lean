-- Prove2me | Definitions.hex_40.hex_af.Def_Development_AutomorphicArithmetic_WhittakerHecke_RealIdeleMulAbsContinuousAndUnitAbsEqOne
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_RealIdeleMulAbsContinuousAndUnitAbsEqOne
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T00:59:42.839992+00:00
-- url     : https://prove2.me/theorems/40af6025-3026-5aa3-a0fd-036d9367e5b3
-- title:
--   Real Idele Mul Abs Continuous And Unit Abs Eq One
-- statement:
--   Definitions and structural lemmas for Real Idele Mul Abs Continuous And Unit Abs Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/RealIdeleMulAbsContinuousAndUnitAbsEqOne.lean

import Definitions.hex_55.hex_69.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_Aa
import Definitions.hex_7d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleModuleInfId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical ENNReal NNReal
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
noncomputable def cu (y : ℝ) (h : y ≠ 0) : (TR.Rinf ℚ)ˣ :=
  ⟨fun _ => y, fun _ => y⁻¹, funext fun _ => mul_inv_cancel₀ h, funext fun _ => inv_mul_cancel₀ h⟩


