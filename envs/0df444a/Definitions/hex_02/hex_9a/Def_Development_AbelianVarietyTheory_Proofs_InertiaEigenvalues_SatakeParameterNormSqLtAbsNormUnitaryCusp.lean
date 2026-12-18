-- Prove2me | Definitions.hex_02.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterNormSqLtAbsNormUnitaryCusp
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterNormSqLtAbsNormUnitaryCusp
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T01:12:08.195946+00:00
-- url     : https://prove2.me/theorems/029aaade-9097-563d-a3da-37f86ef6c0a0
-- title:
--   Satake Parameter Norm Sq Lt Abs Norm Unitary Cusp
-- statement:
--   Definitions and structural lemmas for Satake Parameter Norm Sq Lt Abs Norm Unitary Cusp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SatakeParameterNormSqLtAbsNormUnitaryCusp.lean

import Mathlib
import Definitions.hex_4c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGoodEmptyIff
import Definitions.hex_5b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergPartialLPoleAtOneConjStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.JSW Filter Topology Formalism.UG GlobalTheory.RSNonvan
namespace GlobalTheory.RSStrict
def gfac (q : ℕ) (x : ℝ) (p : ℂˣ × ℂˣ) : ℂ := (1 - (p.1 : ℂ) * p.2 * (q : ℂ) ^ (-(x : ℂ)))⁻¹
end GlobalTheory.RSStrict


