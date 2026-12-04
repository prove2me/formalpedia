-- Prove2me | Definitions.hex_f1.hex_76.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsArchConv
-- name    : GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsArchConv
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T08:17:15.169616+00:00
-- url     : https://prove2.me/theorems/f17665b1-a829-527e-a828-49cefd12160b
-- title:
--   Summands Arch Conv
-- statement:
--   Definitions and structural lemmas for Summands Arch Conv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsArchConv.lean

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped InnerProductSpace ContDiff
namespace GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
namespace CuspidalSpectrum
open Reduction AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
section Integrated
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (σ : UnitaryRep (normOneGL K n) H)
  (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
  (ν : Measure (ArchUnits K n)) [ν.IsHaarMeasure]
  {β : ArchMatrix K n → ℝ}
end Integrated
variable (K n) in

def archGroupEquiv : archGroup K n ≃ₜ* ArchUnits K n where
  toMulEquiv := Subgroup.topEquiv
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _
section Conversion
variable (K n) in
open scoped Classical in

def matExt (κ : archGroup K n → ℂ) (M : ArchMatrix K n) : ℂ :=
  if h : IsUnit M then κ ⟨h.unit, Subgroup.mem_top _⟩ else 0
end Conversion
end CuspidalSpectrum
end
end GroundTheory.Automorphic


