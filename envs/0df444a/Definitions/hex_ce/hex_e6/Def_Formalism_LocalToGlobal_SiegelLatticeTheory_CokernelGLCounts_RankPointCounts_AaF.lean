-- Prove2me | Definitions.hex_ce.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AaF
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AaF
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:05:50.02788+00:00
-- url     : https://prove2.me/theorems/cee672b0-4ab9-50d1-aa5d-0563c1c1117c
-- title:
--   Aa F
-- statement:
--   Definitions and structural lemmas for Aa F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/AaF.lean

import Mathlib
import Definitions.hex_b1.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_GlobEntry
import Definitions.hex_f7.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_StepGram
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
namespace Formalism.L2.SG.Pf.FibQ
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat PI.PairValDefs PI.NRCW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Glob
variable (D : D7)
abbrev aaF (a : Fin (D.R.rS + 1)) : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E :=
  ddS D ^ (-((D.R.rS : ℤ) - (a : ℕ)))
end Glob
end Formalism.L2.SG.Pf.FibQ


