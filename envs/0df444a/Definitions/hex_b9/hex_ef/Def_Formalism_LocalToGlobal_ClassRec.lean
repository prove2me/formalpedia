-- Prove2me | Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_ClassRec
-- name    : Formalism_LocalToGlobal_ClassRec
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T19:53:50.26173+00:00
-- url     : https://prove2.me/theorems/b9efd3e9-7fd7-57db-8cbf-419eb03d6897
-- title:
--   Class Rec
-- statement:
--   Definitions and structural lemmas for Class Rec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ClassRec.lean

import Definitions.hex_a2.hex_86.Def_Formalism_LocalToGlobal_ClassS
import Definitions.hex_61.hex_14.Def_Formalism_LocalToGlobal_ClassSK
import Definitions.hex_57.hex_9e.Def_Formalism_LocalToGlobal_ClassSLinks
import Definitions.hex_6e.hex_cf.Def_Formalism_LocalToGlobal_ClassSR
import Definitions.hex_1a.hex_16.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPinMin
import Definitions.hex_23.hex_27.Def_Formalism_LocalToGlobal_RatioJoints_CharacterProductEqOne
import Definitions.hex_32.hex_8d.Def_Formalism_LocalToGlobal_UnitaryNorms_DatumS
import Definitions.hex_5d.hex_33.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeilEq
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.L2
section
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {K : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC}
structure RecT (ex : Extra D L hT Gi Gl K Y cX) where

  T : TiedDataSK ex

  pin : Rows.RowPinMin T

  joints : JointsS T.toTiedDataS

  host : HostDatumS T.toTiedDataS

  weq : Theta.WeilCompatibleEquivariance T.toTiedDataS.theta.W
def TiedRec (ex : Extra D L hT Gi Gl K Y cX) : Prop := Nonempty (RecT ex)
end
def LayerTwoFamilyClass : FamClass := fun {_} Fm =>
  (∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x, TiedRec (Fm.ex x hx i)) ∧ LinkedFamiliesAligned Fm
end Formalism.L2


