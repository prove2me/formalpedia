-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.muInf_compact_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:18:13.056368+00:00
-- url     : https://prove2.me/submissions/ccae88af-0eb0-428f-b378-9f801184b4e4

import Mathlib
import Definitions.hex_55.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcReal
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Definitions.hex_3c.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConst
import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
import Definitions.hex_e3.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProductExactness
import Definitions.hex_6a.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal
open MeasureTheory Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.NcReal
theorem _root_.solution : ∃ K : Set X.B.I.Ginf, IsCompact K ∧ 0 < Formalism.L2.SG.ProjRows.muInf X.B.I K ∧
    Formalism.L2.SG.ProjRows.muInf X.B.I K < ⊤ := by
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds (1 : X.B.I.Ginf)
  refine ⟨K, hK, ?_, hK.measure_lt_top⟩
  first
    | exact Measure.measure_pos_of_mem_nhds _ hKn
    | exact MeasureTheory.Measure.measure_pos_of_mem_nhds _ hKn
    | exact (measure_pos_of_nonempty_interior _ ⟨1, mem_interior_iff_mem_nhds.mpr hKn⟩)
end Formalism.L2.SG.Pf.NcReal
