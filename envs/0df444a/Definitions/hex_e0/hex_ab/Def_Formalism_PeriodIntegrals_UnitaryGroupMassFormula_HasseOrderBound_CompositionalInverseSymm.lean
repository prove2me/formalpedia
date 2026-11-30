-- Prove2me | Definitions.hex_e0.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_CompositionalInverseSymm
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_CompositionalInverseSymm
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:16:10.893834+00:00
-- url     : https://prove2.me/theorems/e0ab1ac4-3ecb-5e61-be02-921ce75274de
-- title:
--   Compositional Inverse Symm
-- statement:
--   Definitions and structural lemmas for Compositional Inverse Symm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HasseOrderBound/CompositionalInverseSymm.lean

import Definitions.hex_52.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_Development
import Definitions.hex_70.hex_2e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TayInvPow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps MvPowerSeries
namespace PI.HasseOrdBdW
section
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
  {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
def s0 : Lc X la w := algebraMap (Rp X la N) (Lc X la w) (sec X la w 0)
def cS (p : Idx D j N) : Lc X la w := hasse X la w (Finsupp.single p 1) (s0 X la w)
end
end PI.HasseOrdBdW


