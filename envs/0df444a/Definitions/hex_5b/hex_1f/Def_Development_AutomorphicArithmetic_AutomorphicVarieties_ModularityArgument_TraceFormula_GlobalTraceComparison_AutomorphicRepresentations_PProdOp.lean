-- Prove2me | Definitions.hex_5b.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_AutomorphicRepresentations_PProdOp
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_AutomorphicRepresentations_PProdOp
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T01:12:04.650927+00:00
-- url     : https://prove2.me/theorems/5b1f880d-f4be-5f88-bb69-a6bf7ba66aed
-- title:
--   PProd Op
-- statement:
--   Definitions and structural lemmas for PProd Op, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/AutomorphicRepresentations/PProdOp.lean

import Definitions.hex_83.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_AutomorphicRepresentations_SlotBasic
import Definitions.hex_54.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_FinprodSplitAlt
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.Desc
open UpperTheory.V.Z.Tf.GlobalTraceComparison UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi UpperTheory.Zero.ConvolutionTheory.EB
open scoped Classical
namespace UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def tm (F : ∀ w : Pl E, Bool → GLw n w → ℂ) (g : GF E n) (w : Pl E) : ℂ :=
  F w false (qw n w false g) * if IsSplitAt w then F w true (qw n w true g) else 1
def rs (N : ∀ w : Pl E, Subgroup (GLw n w)) (F : ∀ w : Pl E, Bool → GLw n w → ℂ)
    (i : Pl E × Bool) : ∀ w : Pl E, Bool → GLw n w → ℂ :=
  fun w b => if (w, b) = i then (N w : Set (GLw n w)).indicator 1 else F w b
end
end UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi
end


