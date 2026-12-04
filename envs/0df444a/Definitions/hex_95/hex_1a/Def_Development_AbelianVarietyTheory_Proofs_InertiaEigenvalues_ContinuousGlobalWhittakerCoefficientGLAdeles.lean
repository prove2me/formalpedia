-- Prove2me | Definitions.hex_95.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousGlobalWhittakerCoefficientGLAdeles
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousGlobalWhittakerCoefficientGLAdeles
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T21:33:00.156151+00:00
-- url     : https://prove2.me/theorems/951a6440-5002-5c01-9a5c-cff2a682f0a0
-- title:
--   Continuous Global Whittaker Coefficient GLAdeles
-- statement:
--   Definitions and structural lemmas for Continuous Global Whittaker Coefficient GLAdeles, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousGlobalWhittakerCoefficientGLAdeles.lean

import Mathlib
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.CuspRep
open scoped ENNReal ComplexConjugate nonZeroDivisors
noncomputable section
namespace GlobalTheory.JSW.WhitCont
open GroundTheory.Automorphic.FourierWhittaker
end GlobalTheory.JSW.WhitCont


