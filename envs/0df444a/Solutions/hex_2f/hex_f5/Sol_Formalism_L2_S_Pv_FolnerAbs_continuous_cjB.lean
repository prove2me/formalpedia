-- Prove2me | solution 1 for Formalism.L2.S.Pv.FolnerAbs.continuous_cjB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:58:11.083462+00:00
-- url     : https://prove2.me/submissions/868656ec-55aa-4f8a-9b63-56112f8e9faa

import Mathlib
import Definitions.hex_cd.hex_79.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyAbs
import Definitions.hex_fb.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HaarOn
import Definitions.hex_44.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_FolnerAbs
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Measure Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.FolnerAbs
open Formalism.L2.SG.Pf.EnergyAbs
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
namespace Formalism.L2.S.Pv.FolnerAbs
theorem _root_.solution (b : G) : Continuous (cjB b) := by
  exact (continuous_const.mul continuous_id).mul continuous_const
end Formalism.L2.S.Pv.FolnerAbs
