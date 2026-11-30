-- Prove2me | Definitions.hex_44.hex_1c.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlock
-- name    : GroundTheory_AutomorphicForms_GL2_GJFEBlock
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T16:25:36.373403+00:00
-- url     : https://prove2.me/theorems/441ce84d-e0d7-5e2a-ac33-9dd20ecd8507
-- title:
--   GJFEBlock
-- statement:
--   Definitions and structural lemmas for GJFEBlock, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlock.lean

import Mathlib
import Definitions.hex_46.hex_b0.Def_GroundTheory_AutomorphicForms_GL2_GJFEDefs
import Definitions.hex_70.hex_91.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GroundTheory.Automorphic
namespace GodementJacquet
open GLnLocal MeasureTheory Polynomial GJMatrix
open scoped NNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  {m : ℕ} [NeZero m] [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]
  {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [TotallyDisconnectedSpace H]
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (GL (Fin m) F × H) W}
def reflPoly (κ : ℂ) (d : ℕ) (P : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ Finset.range (d + 1), C (P.coeff i * κ ^ i) * X ^ (d - i)
end GodementJacquet
end GroundTheory.Automorphic


