-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_f__big_7bd75e5759fe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:24:51.69615+00:00
-- url     : https://prove2.me/submissions/0dc40cd6-04fd-42ff-bcea-9e930a3cb3a2

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_3b.hex_6c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellBru
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Theorems.hex_27.hex_d4.Thm_P2M_Formalism_L2_SG_Pf_p__big_7ded6172c837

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
variable {K : Type} [Field K] {N : ℕ}
namespace Formalism.L2.SG.Pf
theorem _root_.solution (p : Point K N) (h : ∀ b ∈ p.1, b.2 = 1) (a : Fin N) : fσ p a = a :=
  Fin.ext (pσ_big p.1 h a)
end Formalism.L2.SG.Pf
