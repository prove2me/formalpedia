-- Prove2me | solution 1 for PI.CntNotIntW.integral_on_pairs_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:17:23.998746+00:00
-- url     : https://prove2.me/submissions/88b2bf64-6a60-4a37-872e-e5359d151da7

import Definitions.hex_5f.hex_01.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CntNotInt
import Definitions.hex_1c.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FiberCount
import Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
import Definitions.hex_f7.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefNotInt
import Theorems.hex_46.hex_57.Thm_PI_CntNotIntW_intOnEZR_of
import Theorems.hex_46.hex_d0.Thm_PI_CntNotIntW_intLR_of
import Theorems.hex_6d.hex_b9.Thm_PI_CntNotIntW_intGR_of
import Theorems.hex_a7.hex_f0.Thm_PI_CntNotIntW_normGR_of
import Theorems.hex_1c.hex_c5.Thm_PI_CntNotIntW_congruence_global_holds
import Theorems.hex_42.hex_53.Thm_PI_CntNotIntW_different_lattice_index
import Theorems.hex_05.hex_74.Thm_PI_CntNotIntW_dualApprox_of
import Theorems.hex_d8.hex_65.Thm_PI_CntNotIntW_dual_lattice_powers
import Theorems.hex_8f.hex_ea.Thm_PI_CntNotIntW_frIntG_of
import Theorems.hex_9d.hex_6d.Thm_PI_CntNotIntW_locDiff_of
import Theorems.hex_75.hex_4a.Thm_PI_CntNotIntW_locGen_of
import Theorems.hex_82.hex_2e.Thm_PI_CntNotIntW_small_powers_bound
import Theorems.hex_c0.hex_8d.Thm_PI_CntNotIntW_tensorLiftSurjective
import Theorems.hex_3a.hex_39.Thm_PI_CntNotIntW_trace_dual_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CntNotIntW
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.CntNotIntW
theorem _root_.solution : IntOnEZR :=
  have hD : LocDiff := locDiff_of trace_dual_lattice (dualApprox_of small_powers_bound tensorLiftSurjective) small_powers_bound
  intOnEZR_of (intLR_of (locGen_of hD dual_lattice_powers)) (intGR_of (normGR_of (frIntG_of hD different_lattice_index) congruence_global_holds))
end PI.CntNotIntW
