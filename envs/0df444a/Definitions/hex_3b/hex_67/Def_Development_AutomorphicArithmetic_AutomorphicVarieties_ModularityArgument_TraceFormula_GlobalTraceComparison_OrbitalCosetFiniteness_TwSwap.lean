-- Prove2me | Definitions.hex_3b.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_OrbitalCosetFiniteness_TwSwap
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_OrbitalCosetFiniteness_TwSwap
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T01:13:24.182135+00:00
-- url     : https://prove2.me/theorems/3b67b0a6-b232-5c59-9ead-dad18e6f95c6
-- title:
--   Tw Swap
-- statement:
--   Definitions and structural lemmas for Tw Swap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/OrbitalCosetFiniteness/TwSwap.lean

import Definitions.hex_99.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_OrbitalCosetFiniteness_CvGelfandAlt
import Definitions.hex_10.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_CvHecke
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralTwistedConjInvariant
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace UpperTheory.V.Z.Tf.GlobalTraceComparison.Th
open GlobalTheory.BCT UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm
open scoped Pointwise
section SlopeTestRemainingChoices
variable {G : Type} [Group G]
noncomputable def orbOf (T K : Subgroup G) (d : DoubleCoset.Quotient (T : Set G) (K : Set G)) :
    MulAction.orbitRel.Quotient T (G ⧸ K) := Quotient.mk'' ((Quotient.out d : G) : G ⧸ K)
noncomputable def Fk (K : Subgroup G) (θ : G →* G) (δ : G) (f g : G → ℂ) (q q' : G ⧸ K) : ℂ :=
  f (q.out⁻¹ * q'.out) * g (q'.out⁻¹ * δ * θ q.out)
end SlopeTestRemainingChoices
end UpperTheory.V.Z.Tf.GlobalTraceComparison.Th


