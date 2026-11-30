-- Prove2me | Definitions.hex_c9.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_LatSpanLeSpan
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_LatSpanLeSpan
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:16:09.998955+00:00
-- url     : https://prove2.me/theorems/c9091a93-97b1-5a59-9851-6bdd1715d24c
-- title:
--   Lat Span Le Span
-- statement:
--   Definitions and structural lemmas for Lat Span Le Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/LatSpanLeSpan.lean

import Definitions.hex_d0.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_FrameTop
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_de.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_TraceOneHolds
import Definitions.hex_60.hex_07.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CntPartners
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Formalism.L2.S.Pv.ClassCounting
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.TermsAtPtFiniteW
  PI.TermsAtPtFiniteW.HeisW PI.TermsAtPtFiniteW.LeviW Formalism.L2.SG.Saturated
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (Λ : Submodule (𝓞 E) S.V) (aa : Fin r → FractionalIdeal (nonZeroDivisors (𝓞 E)) E) (e f : Fin r → S.V)
  (L : Submodule (𝓞 E) S.V)
end Gen
end Formalism.L2.S.Pv.ClassCounting
end


