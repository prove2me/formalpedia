-- Prove2me | Definitions.hex_53.hex_15.Def_Formalism_LocalToGlobal_ThetaChr
-- name    : Formalism_LocalToGlobal_ThetaChr
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T09:55:21.904806+00:00
-- url     : https://prove2.me/theorems/5315a1ac-a43b-5bc1-8fa4-1366928b67da
-- title:
--   Theta Chr
-- statement:
--   Definitions and structural lemmas for Theta Chr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ThetaChr.lean

import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_a9.hex_a5.Def_Formalism_LocalToGlobal_GaloisLevelStructure_LinkHost
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_bc.hex_e0.Def_Formalism_LocalToGlobal_UnitaryNorms_CharGal
import Definitions.hex_29.hex_59.Def_Formalism_LocalToGlobal_HermitianForms_RankEqFirstLevel
import Definitions.hex_4b.hex_35.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwAll
import Definitions.hex_c0.hex_85.Def_Formalism_LocalToGlobal_JointCharacters_SameChr
import Definitions.hex_03.hex_a2.Def_Formalism_LocalToGlobal_HilbertRowConditions_KaTiedIffKapDef
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_67.hex_f5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_EMtLevel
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
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {K : G.Consts} {Y : DivX D} {cX : ExtraC}
structure LocalGlobalCompatibilityData (ex : Extra D L hT Gi Gl K Y cX) where

  host : Host.HostTied D

  level : Host.LevelTied D

  cols : Forms.ColsTied D

  full : Forms.ColsFull cols

  extra : Forms.ColumnsExtraCompatible full ex

  provA : TH.ProvA
  theta : Theta.AllTied D ex.th provA

  twIn : TwIn D
  n : NormalizedTwistCompatibility D ex.nch twIn

  frameN : Host.SameFrameN host n.gal.fr.jE

  thetaChr : Host.ThetaChrTied D n.cf ex.nch n.tp ex.th

  chrVal : Host.ValLL0 D n.cf

  chrDt : Host.DtTied D n.cf

  chrN : Host.NCharTied D n.cf ex.nch n.tp

  chrGal : Host.NGalChrTied D n.cf ex.nch n.tp

  chrPsi : Host.PsiChoiceCompatible D n.cf ex.nch n.tp

  tw : Forms.TwistedColumnsCompatible n.tp cols ex.tw

  sameChr : JoinChr.SameChr theta.T thetaChr

  what₂ : Rows.RowsCompatible D host n.cf n.tp
def Tied (ex : Extra D L hT Gi Gl K Y cX) : Prop := Nonempty (LocalGlobalCompatibilityData ex)
end
def C2 : FamClass := fun {_} Fm =>
  ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x, Tied (Fm.ex x hx i)
end Formalism.L2


