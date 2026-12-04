-- Prove2me | solution 1 for Formalism.L2.SG.Pf.rInvC_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:05:59.399945+00:00
-- url     : https://prove2.me/submissions/62715d11-4831-4216-92b2-8932b3f17975

import Definitions.hex_f4.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DoubleCosetSingleUnfolding
import Definitions.hex_dd.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfAll
import Definitions.hex_f5.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHLeaf
import Definitions.hex_55.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabFinal
import Theorems.hex_0d.hex_91.Thm_Formalism_L2_SG_Pf_rInvC_of
import Theorems.hex_88.hex_99.Thm_P2M_Formalism_L2_SG_Pf_nilradical_conj_level__bd15f1846c29


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.Pf.Slab
namespace Formalism.L2.SG.Pf
theorem _root_.solution : RInvC := rInvC_of nilradical_conj_level'
end Formalism.L2.SG.Pf
