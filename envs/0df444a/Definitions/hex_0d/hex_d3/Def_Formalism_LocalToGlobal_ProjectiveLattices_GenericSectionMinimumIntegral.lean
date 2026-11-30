-- Prove2me | Definitions.hex_0d.hex_d3.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenericSectionMinimumIntegral
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_GenericSectionMinimumIntegral
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T21:06:46.010037+00:00
-- url     : https://prove2.me/theorems/0dd3a213-3a4a-583f-a5ff-971c1b6929e1
-- title:
--   Generic Section Minimum Integral
-- statement:
--   Definitions and structural lemmas for Generic Section Minimum Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/GenericSectionMinimumIntegral.lean

import Definitions.hex_b5.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_SumT0MulRatioEqOne
import Definitions.hex_f0.hex_9d.Def_Formalism_LocalToGlobal_ProjectiveLattices_TotalDegreePderivLt
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj.GenericSectionMinimum
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain IsLocalRing
section Inst
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
  {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
end Inst
end Formalism.L2.Pj.GenericSectionMinimum


