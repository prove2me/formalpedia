-- Prove2me | Definitions.hex_2f.hex_76.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_IndefRRealTB
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_IndefRRealTB
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T18:36:58.385327+00:00
-- url     : https://prove2.me/theorems/2f76ca18-bd7e-5dfe-a977-ad7242f91293
-- title:
--   Indef RReal TB
-- statement:
--   Definitions and structural lemmas for Indef RReal TB, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/IndefRRealTB.lean

import Definitions.hex_66.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_RealTB
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_87.hex_49.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LayerTwoFamilyClass
import Definitions.hex_8e.hex_4b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_STiesR
import Definitions.hex_9c.hex_ec.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_IndefRRealT
import Theorems.hex_13.hex_35.Thm_Formalism_FourierDecayAlt_P_Dual_alg
import Theorems.hex_3e.hex_76.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_MW
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_ca.hex_f5.Thm_PI_TermsAtPtFiniteW_HeisW_alg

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
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.L2.Pj Formalism.IndefR.FWT
namespace Formalism.IndefR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {K : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl K Y cX}
set_option genInjectivity false in
set_option genSizeOfSpec false in
structure RealTBAlt (Rc : _root_.Formalism.L2.RecTAlt ex) (P : RowSideFamily ex) (Dcf : ∀ Zs : DefSub P.A3.fam3.amb3, DefCols (P.A3.side3 P.Ps P.ψs Zs))
    (Spf : ∀ Zs : DefSub P.A3.fam3.amb3, SPer (Dcf Zs)) (Zscf : DefSub P.A3.fam3.amb3 → IndefScale P.A3.fam3.base3)
    (S : _root_.Formalism.L2.SG.SpectralTiesReal.STiesRAlt Rc) : Type 1 where
  T : CoreJ D
  [alg : Algebra T.Q.c.F D.what₂.LL]
  Q : _root_.Formalism.IndefR.IndefiniteRealisation Rc P Dcf Spf Zscf S T.Q.c.F
  κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)
  v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (Q.Rl.toRealDat.MW i σ).Vec
  fw : FWTie T Q.Rl.toRealDat κ v₀
  bar : BarTie fw
  O : ∀ i, OMDat T.toCore Q.Rl.toRealDat i Unit (fun _ => P.A3.A.μ0)
  pins : ∀ i, OMPins T Q.Rl.toRealDat κ v₀ O i
  rhoGeo : RhoGeo fw O
  equivAll : EquivAll T Q.Rl.toRealDat κ O
  cTie : ∀ i, CTie T Q.Rl.toRealDat κ v₀ O i
  phase : ∀ i, Q.Rl.toRealDat.LUnif → PhaseTie T Q.Rl.toRealDat κ v₀ O (phEff Q.Rl) i
attribute [instance] _root_.Formalism.IndefR.RealTBAlt.alg
variable {Rc : _root_.Formalism.L2.RecTAlt ex} {P : RowSideFamily ex} {Dcf : ∀ Zs : DefSub P.A3.fam3.amb3, DefCols (P.A3.side3 P.Ps P.ψs Zs)}
  {Spf : ∀ Zs : DefSub P.A3.fam3.amb3, SPer (Dcf Zs)} {Zscf : DefSub P.A3.fam3.amb3 → IndefScale P.A3.fam3.base3}
  {S : _root_.Formalism.L2.SG.SpectralTiesReal.STiesRAlt Rc}
structure IndefiniteRealisationBoundedRows (B : _root_.Formalism.IndefR.RealTBAlt Rc P Dcf Spf Zscf S) : Prop where
  ioExt : IoExt B.Q.Rl.toRealDat
  oneMap : ∀ i, OneMapRowR B.T B.Q.Rl.toRealDat B.κ B.v₀ B.O (phEff B.Q.Rl) i
end Formalism.IndefR
end
end


