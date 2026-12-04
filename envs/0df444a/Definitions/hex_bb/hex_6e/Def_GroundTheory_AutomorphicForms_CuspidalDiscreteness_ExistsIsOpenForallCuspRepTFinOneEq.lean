-- Prove2me | Definitions.hex_bb.hex_6e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsIsOpenForallCuspRepTFinOneEq
-- name    : GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsIsOpenForallCuspRepTFinOneEq
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T08:28:32.592633+00:00
-- url     : https://prove2.me/theorems/bb6eb51a-35d9-5ec8-85b1-ba9be195b7ef
-- title:
--   Exists Is Open Forall Cusp Rep TFin One Eq
-- statement:
--   Definitions and structural lemmas for Exists Is Open Forall Cusp Rep TFin One Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/ExistsIsOpenForallCuspRepTFinOneEq.lean

import Mathlib
import Definitions.hex_61.hex_5d.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsContRep
import Definitions.hex_19.hex_e9.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_FixedOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped InnerProductSpace
namespace GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
namespace CuspidalSpectrum
open AutomorphicForm RightCosetSpace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
def CuspL2 : Type _ := cuspidalL2 μ
instance : NormedAddCommGroup (CuspL2 μ) := inferInstanceAs (NormedAddCommGroup (cuspidalL2 μ))
instance : InnerProductSpace ℂ (CuspL2 μ) := inferInstanceAs (InnerProductSpace ℂ (cuspidalL2 μ))
instance : CompleteSpace (CuspL2 μ) := inferInstanceAs (CompleteSpace (cuspidalL2 μ))
def toLp : CuspL2 μ →L[ℂ] Lp ℂ 2 (quotientMeasure Γ₁ μ) := (cuspidalL2 μ).subtypeL
def cuspRepT : UnitaryRep (normOneGL K n) (CuspL2 μ) := cuspRep μ
def archURepT : UnitaryRep (archGroup K n) (CuspL2 μ) :=
  (cuspRepT μ).comapHom (archP K n) continuous_archP
def archRepT : BanachRep (archGroup K n) (CuspL2 μ) := BanachRep.ofUnitary (archURepT μ)
variable (ν : Measure (archGroup K n)) [ν.IsHaarMeasure]
end CuspidalSpectrum
end
end GroundTheory.Automorphic


