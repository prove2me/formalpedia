-- Prove2me | Definitions.hex_0c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateChartDerivative
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateChartDerivative
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-08T17:28:29.339055+00:00
-- url     : https://prove2.me/theorems/0cf9c4d7-648b-5be0-bc28-f3796bcc3ae8
-- title:
--   Conjugate Chart Derivative
-- statement:
--   Definitions and structural lemmas for Conjugate Chart Derivative, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateChartDerivative.lean

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory.CxForm
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ComplexConjugate
namespace GlobalTheory.ConjDeriv
open GlobalTheory.ConjChart
noncomputable def conjLI (d : ℕ) : V d ≃ₗᵢ[ℝ] V d :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin d => Complex.conjLIE)
end GlobalTheory.ConjDeriv


