-- Prove2me | Definitions.hex_c4.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_GrpEqMemArchCompact
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_GrpEqMemArchCompact
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T22:02:43.751457+00:00
-- url     : https://prove2.me/theorems/c4af10ef-6329-5515-a1b4-536f73cdd4ef
-- title:
--   Grp Eq Mem Arch Compact
-- statement:
--   Definitions and structural lemmas for Grp Eq Mem Arch Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ArchimedeanCompact/GrpEqMemArchCompact.lean

import Definitions.hex_a9.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_InfEmbGrpEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped ContDiff Topology
namespace UpperTheory.V.Cm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (E a) in

def archEq : Lie E a ≃L[ℝ] ArchMatrix E a :=
  LinearEquiv.toContinuousLinearEquiv
    ((matEq E a).toLinearEquiv : Lie E a ≃ₗ[ℝ] ArchMatrix E a)
end UpperTheory.V.Cm


