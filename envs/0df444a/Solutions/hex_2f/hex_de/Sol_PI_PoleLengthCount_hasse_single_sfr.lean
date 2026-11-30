-- Prove2me | solution 1 for PI.PoleLengthCount.hasse_single_sfr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:41:55.334375+00:00
-- url     : https://prove2.me/submissions/b0883e2d-b2d8-46cc-8dbe-674687a8aad5

import Definitions.hex_0f.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_YmDerivSt
import Definitions.hex_8b.hex_8c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorRep
import Definitions.hex_09.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_YmDeriv
import Theorems.hex_6d.hex_24.Thm_PI_PoleLengthCount_hasse_sfr
import Theorems.hex_04.hex_68.Thm_PI_PoleLengthCount_coe_wfr_Lc
import Theorems.hex_fb.hex_1b.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseRp_single
import Theorems.hex_d5.hex_ed.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_pdRp_sec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps Finset.HasAntidiagonal
open PI PI.PoleLengthCount
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
namespace PI.PoleLengthCount
theorem _root_.solution (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO)) (jj : Fin G.N)
    (l : Fin (WeightFamilies.dimY D j)) :
    hasse X la G.w (Finsupp.single ((l.succ, jj) : Idx D j G.N) 1)
        ((sfr X la G.w l.succ : ↥(Frac0 X la G.w)) : Lw X la G.w) =
      ((PoleLengthBounds.wfr G la jj : ↥(Frac0 X la G.w)) : Lw X la G.w) := by
  have hn : NoRow0 (Finsupp.single ((l.succ, jj) : Idx D j G.N) 1) := fun k => by
    rw [Finsupp.single_apply, if_neg]
    exact fun e => Fin.succ_ne_zero l (congrArg Prod.fst e)
  rw [hasse_sfr X la G.w hn, hasseRp_single, pdRp_sec, if_pos rfl, coe_wfr_Lc]
end PI.PoleLengthCount
