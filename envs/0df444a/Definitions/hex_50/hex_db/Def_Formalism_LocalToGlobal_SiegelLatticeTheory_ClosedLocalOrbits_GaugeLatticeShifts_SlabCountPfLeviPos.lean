-- Prove2me | Definitions.hex_50.hex_db.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPfLeviPos
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPfLeviPos
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T15:44:47.037222+00:00
-- url     : https://prove2.me/theorems/50dbdb0a-9397-5bb9-b52a-13810ba4e07e
-- title:
--   Slab Count Pf Levi Pos
-- statement:
--   Definitions and structural lemmas for Slab Count Pf Levi Pos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SlabCountPfLeviPos.lean

import Definitions.hex_b5.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPfLeviSteps
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace ComplexConjugate
open Matrix Finset
namespace Formalism.L2.SG.PoincareInHH.Cut
section PosDef
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end PosDef
end Formalism.L2.SG.PoincareInHH.Cut
namespace Formalism.L2.SG.Pf.SlabCount
open Formalism.L2.SG.PoincareInHH.Cut Formalism.MainNotions.S.Lat
end Formalism.L2.SG.Pf.SlabCount


