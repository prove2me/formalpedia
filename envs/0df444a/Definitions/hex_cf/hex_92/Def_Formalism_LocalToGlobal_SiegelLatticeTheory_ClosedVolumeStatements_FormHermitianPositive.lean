-- Prove2me | Definitions.hex_cf.hex_92.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_FormHermitianPositive
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_FormHermitianPositive
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T11:09:32.894616+00:00
-- url     : https://prove2.me/theorems/cf92856e-970a-5d24-a9f4-8940921b62b5
-- title:
--   Form Hermitian Positive
-- statement:
--   Definitions and structural lemmas for Form Hermitian Positive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedVolumeStatements/FormHermitianPositive.lean

import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_4b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictK
import Definitions.hex_b5.hex_35.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ColPhaseCut
import Definitions.hex_d6.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiNCut
import Definitions.hex_ed.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AdmNPf
import Definitions.hex_6b.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RankOneTensors
import Definitions.hex_15.hex_60.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TermsAtPtFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.TermOp Formalism.L2.SG.NormCut
namespace Formalism.L2.SG.Closed
section Cols
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Lat.Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Lat.Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (NumberField.RingOfIntegers D.host.E) (VS D).V)}
end Cols
end Formalism.L2.SG.Closed


