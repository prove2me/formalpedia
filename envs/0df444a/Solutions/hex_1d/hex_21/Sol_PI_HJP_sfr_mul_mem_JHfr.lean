-- Prove2me | solution 1 for PI.HJP.sfr_mul_mem_JHfr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:14:59.569715+00:00
-- url     : https://prove2.me/submissions/fdb028cd-da99-481c-aed0-bf7201fd915c

import Definitions.hex_c8.hex_f8.Def_Formalism_PeriodIntegrals_HasseJidPow
import Definitions.hex_53.hex_58.Def_Formalism_PeriodIntegrals_HassePresH
import Definitions.hex_cd.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseJacobsonPowers_SfrMulMemJHfr
import Theorems.hex_b9.hex_19.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Jid_smul_JHs_le
import Theorems.hex_1c.hex_91.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_sfr_succ_mem_Jid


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
open PI PI.HJP
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
  {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
namespace PI.HJP
theorem _root_.solution {u : WeightFamilies.Wt D j} {a : ℕ} (i : Fin (WeightFamilies.dimY D j)) {y : Lw X la w}
    (hy : y ∈ JHfr X la w u a) : (sfr X la w i.succ : Lw X la w) * y ∈ JHfr X la w u (a + 1) :=
  Jid_smul_JHs_le X la w u a (Submodule.smul_mem_smul (sfr_succ_mem_Jid X la w i) (show y ∈ JHs X la w u a from hy))
end PI.HJP
