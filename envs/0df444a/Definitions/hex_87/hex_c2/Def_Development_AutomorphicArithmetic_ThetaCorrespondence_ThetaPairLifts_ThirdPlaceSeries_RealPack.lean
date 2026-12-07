-- Prove2me | Definitions.hex_87.hex_c2.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_RealPack
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_RealPack
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-07T18:28:29.549514+00:00
-- url     : https://prove2.me/theorems/87c2723d-0d77-5dbe-9349-2e0dcd63668a
-- title:
--   Real Pack
-- statement:
--   Definitions and structural lemmas for Real Pack, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/RealPack.lean

import Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CxTiesOf
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_87.hex_49.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LayerTwoFamilyClass
import Definitions.hex_8e.hex_4b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_STiesR
import Definitions.hex_9c.hex_ec.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_IndefRRealT
import Definitions.hex_7b.hex_24.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ColJoinSOfSTiesR
import Definitions.hex_28.hex_31.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LinkedFamiliesFixedValues
import Definitions.hex_f5.hex_88.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LinkedFamiliesKernelFrame
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
section
noncomputable section
open scoped InnerProductSpace
open Formalism.BasicNotions Formalism.MainNotions Formalism.DivisionValues Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Cx
  Formalism.IndefR.Links Formalism.L2.SG.PackageTie2 Formalism.L2.SG.KerJoinS Formalism.IndefR.CxPass
namespace GlobalTheory.MiS
open Formalism Formalism.IndefR Formalism.IndefR.Mi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {Kc : MainNotions.G.Consts}
  {Yd : DivX D} {cX : ExtraC}
structure RealPackAlt (ex : Extra D L hT Gi Gl Kc Yd cX) where
  R : _root_.Formalism.L2.RecTAlt ex
  S : _root_.Formalism.L2.SG.SpectralTiesReal.STiesRAlt R
  P : RowSideFamily ex
  Dcf : ∀ Zs : DefSub P.A3.fam3.amb3, DefCols (P.A3.side3 P.Ps P.ψs Zs)
  Spf : ∀ Zs : DefSub P.A3.fam3.amb3, SPer (Dcf Zs)
  Zscf : DefSub P.A3.fam3.amb3 → IndefScale P.A3.fam3.base3
  Ks : Type
  [fKs : Field Ks]
  [nKs : NumberField Ks]
  [aKs : Algebra Ks D.what₂.LL]
  Q : _root_.Formalism.IndefR.IndefiniteRealisation R P Dcf Spf Zscf S Ks
attribute [instance] _root_.GlobalTheory.MiS.RealPackAlt.fKs _root_.GlobalTheory.MiS.RealPackAlt.nKs _root_.GlobalTheory.MiS.RealPackAlt.aKs
variable {ex : Extra D L hT Gi Gl Kc Yd cX}
def HypothesisAtPackage (W : _root_.GlobalTheory.MiS.RealPackAlt ex) : Prop :=
  Nonempty (_root_.Formalism.L2.SG.JoinSI.IndefiniteRealisationJoin W.R W.S W.Q) ∧
    (∀ u, Formalism.L2.SG.ColDict.LevelMatch W.S.X (W.S.tr u) W.S.Y.hK) ∧ DcPtG W.P ∧ W.Q.Rl.Char3 W.Q.F ∧ FramesOKg2 W.Q.Rl
abbrev packageCoefficientSpace (W : _root_.GlobalTheory.MiS.RealPackAlt ex) := W.Q.Rl.toCx3 W.Q.F
def LevelHypothesis (W : _root_.GlobalTheory.MiS.RealPackAlt ex) : Prop :=
  (∃ s, W.P.A3.fam3.Ok3 s) ∧ (_root_.GlobalTheory.MiS.packageCoefficientSpace W).RatZ ∧
    ∃ gE : Representation ℂ W.P.Gp (_root_.GlobalTheory.MiS.packageCoefficientSpace W).EE, GUnit3 (_root_.GlobalTheory.MiS.packageCoefficientSpace W) gE ∧ GEquiv3 W.P.A3 (_root_.GlobalTheory.MiS.packageCoefficientSpace W) gE ∧
      PrincipalLevelBijectivity W.P.A3 (_root_.GlobalTheory.MiS.packageCoefficientSpace W) (P1 := W.P.Ps) (ψ1 := W.P.ψs) (Dc := W.Dcf) (Sp := W.Spf) (Zsc := W.Zscf) ∧
      LevType3 W.P.A3 (_root_.GlobalTheory.MiS.packageCoefficientSpace W) (P1 := W.P.Ps) (ψ1 := W.P.ψs) (Dc := W.Dcf) (Sp := W.Spf) (Zsc := W.Zscf) gE false W.P.P0 W.P.ψ0 ∧
      LevType3 W.P.A3 (_root_.GlobalTheory.MiS.packageCoefficientSpace W) (P1 := W.P.Ps) (ψ1 := W.P.ψs) (Dc := W.Dcf) (Sp := W.Spf) (Zsc := W.Zscf) gE true W.P.Ps W.P.ψs
end GlobalTheory.MiS
end
end


