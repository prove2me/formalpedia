-- Prove2me | Definitions.hex_41.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_HeckeMem
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_HeckeMem
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:22:14.052107+00:00
-- url     : https://prove2.me/theorems/416a55f6-9622-51d0-9009-55743a9e11bc
-- title:
--   Hecke Mem
-- statement:
--   Definitions and structural lemmas for Hecke Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/HeckeMem.lean

import Definitions.hex_b3.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_InnerEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB.Desc
namespace UpperTheory.V.Z.GSp4Splitting
section Abs
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
def cos (U : Subgroup G) (a : G) : Set G := {y | a⁻¹ * y ∈ U}
end Abs
end UpperTheory.V.Z.GSp4Splitting


