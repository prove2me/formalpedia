-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HassePresH.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:54:46.249693+00:00
-- url     : https://prove2.me/submissions/a7502050-ed20-45cb-b3d6-960935c1b27d

import Definitions.hex_53.hex_58.Def_Formalism_PeriodIntegrals_HassePresH
import Definitions.hex_55.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseDerivativeFiltration_HasseMemHfr
import Theorems.hex_0f.hex_95.Thm_PI_UnitaryGroupMassFormula_HassePresH_hasse_mem_Hfr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.Gaps.EtaleWeightGaps Finset.HasAntidiagonal
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HassePresH
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j)
  (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
namespace PI.UnitaryGroupMassFormula.HassePresH
theorem _root_.solution : PI.HassePresH := by
  intro D B P j X la N wL w u β x hx
  exact hasse_mem_Hfr X la w u β x hx
end PI.UnitaryGroupMassFormula.HassePresH
