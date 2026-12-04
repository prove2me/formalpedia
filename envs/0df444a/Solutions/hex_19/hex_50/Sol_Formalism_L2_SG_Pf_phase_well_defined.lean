-- Prove2me | solution 1 for Formalism.L2.SG.Pf.phase_well_defined
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:24:12.664343+00:00
-- url     : https://prove2.me/submissions/c3147cf0-cbb5-459b-8aaa-d699b76bfe55

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_3b.hex_6c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellBru
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Theorems.hex_97.hex_a4.Thm_Formalism_L2_SG_Pf_simple_decomposition_holds
import Theorems.hex_a7.hex_72.Thm_Formalism_L2_SG_Pf_phaseWellDef_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hM : NormRepMove D u u') (hrows : IsRowReps D F0 what₂) : PhaseWellDef D u u' F0 what₂ :=
  phaseWellDef_of simple_decomposition_holds hM hrows
end Formalism.L2.SG.Pf
