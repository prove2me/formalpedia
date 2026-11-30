-- Prove2me | solution 1 for UpperTheory.V.KT.torsBoundPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:48:00.130267+00:00
-- url     : https://prove2.me/submissions/194957d2-005b-41cf-a3f0-eb26f100092d

import Definitions.hex_60.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Imports
import Definitions.hex_7c.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_ColsMinSmul
import Definitions.hex_c6.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_ImportsAlt
import Definitions.hex_41.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Orbnum
import Definitions.hex_2c.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_AcycSimp
import Definitions.hex_7e.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_TupExact
import Definitions.hex_de.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_TorsBoundOf
import Definitions.hex_23.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_NumT
import Definitions.hex_71.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Assembly
import Theorems.hex_f5.hex_4c.Thm_UpperTheory_V_KT_torsBound
import Theorems.hex_0f.hex_94.Thm_UpperTheory_V_K_numT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix UpperTheory.V
open UpperTheory UpperTheory.V UpperTheory.V.KT
namespace UpperTheory.V.KT
theorem _root_.solution : ∃ C : ℝ, K.TorsBoundPow C := by
  obtain ⟨C, hC⟩ := K.numT (2 * 24 + 1)
  refine ⟨C, fun L _ _ hL e he => ?_⟩
  obtain ⟨h1, h2⟩ := torsBound L hL e he
  exact ⟨h1, h2.trans (hC e _ _ he Module.finrank_pos (Int.natAbs_pos.2 (discr_ne_zero L)))⟩
end UpperTheory.V.KT
