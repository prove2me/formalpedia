-- Prove2me | Definitions.hex_99.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_AutomorphicRepresentations_PGenLoc
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_AutomorphicRepresentations_PGenLoc
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T01:13:06.395574+00:00
-- url     : https://prove2.me/theorems/993de855-d2fd-55ac-a987-ac2160adde94
-- title:
--   PGen Loc
-- statement:
--   Definitions and structural lemmas for PGen Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/AutomorphicRepresentations/PGenLoc.lean

import Definitions.hex_83.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_AutomorphicRepresentations_SlotBasic
import Definitions.hex_54.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_FinprodSplitAlt
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Z.Tf.GlobalTraceComparison UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi UpperTheory.Zero.ConvolutionTheory.EB PositivityTheory.Rg.BcB.Desc
open NumberField IsDedekindDomain Matrix Filter GlobalTheory.BCT GlobalTheory.LFun GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep
open scoped Classical
namespace UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi.two_block_test_function_reduce
def dcs {H : Type} [Group H] (N : Subgroup H) (q : H) : Set H := {x | ∃ a ∈ N, ∃ b ∈ N, x = a * q * b}
section Abs
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (K : Subgroup G)
def cs (f : G → ℂ) : Set (G ⧸ K) := {q | f q.out ≠ 0}
end Abs
section Gen
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (K : Subgroup G)
end Gen
section Slots
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end Slots
end UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi.two_block_test_function_reduce


