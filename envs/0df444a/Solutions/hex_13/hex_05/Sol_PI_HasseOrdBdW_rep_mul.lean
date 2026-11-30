-- Prove2me | solution 1 for PI.HasseOrdBdW.rep_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:15:04.543133+00:00
-- url     : https://prove2.me/submissions/2efa0add-ea28-456e-8dba-33d3900d9f27

import Definitions.hex_52.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_Development
import Definitions.hex_4d.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_OrthogonalSplitPolarizationVanishes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PI PI.HasseOrdBdW
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j)
variable {X}
namespace PI.HasseOrdBdW
theorem _root_.solution {wL u : WeightFamilies.Wt D j} (x : B.Cusp j wL) {F : X.Forms} (hF : Rep X u F) :
    Rep X (wadd wL u) (X.inc wL x * F) := by
  obtain ⟨g, rfl⟩ := hF
  obtain ⟨H, hH⟩ := X.inc_mul wL u x g
  exact ⟨H, hH.symm⟩
end PI.HasseOrdBdW
