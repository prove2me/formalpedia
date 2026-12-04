-- Prove2me | Definitions.hex_66.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_RealTB
-- name    : Formalism_LocalToGlobal_IndefiniteReal_RealTB
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T09:40:06.923587+00:00
-- url     : https://prove2.me/theorems/6683e2a7-26e3-5c8b-8f50-37d09c2cfee9
-- title:
--   Real TB
-- statement:
--   Definitions and structural lemmas for Real TB, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RealTB.lean

import Definitions.hex_48.hex_ef.Def_Formalism_LocalToGlobal_IndefiniteReal_TrISepWith
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_3a.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapEq
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Theorems.hex_13.hex_35.Thm_Formalism_FourierDecayAlt_P_Dual_alg
import Theorems.hex_3e.hex_76.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_MW
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_c7.hex_0e.Thm_Formalism_IndefR_FWT_FWTie_dimMatch
import Theorems.hex_c4.hex_26.Thm_Formalism_IndefR_FWT_FWTie_jEvExists
import Theorems.hex_ca.hex_f5.Thm_PI_TermsAtPtFiniteW_HeisW_alg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.L2.Pj Formalism.IndefR.FWT
namespace Formalism.IndefR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {K : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl K Y cX}
def phEff {G Pl0 I0 T0 : Type} [Group G] [Fintype G] {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T0 D.R.m}
    {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (Rl : RealDat3 D A3 Ks) : Fin D.R.m → ℂ :=
  fun i => cj (twAt D.what₂.embLL A3.A.v0) (Rl.phs i)
set_option genInjectivity false in
set_option genSizeOfSpec false in

structure RealTB (Rc : Formalism.L2.RecT ex) (P : RowSideFamily ex) (Dcf : ∀ Zs : DefSub P.A3.fam3.amb3, DefCols (P.A3.side3 P.Ps P.ψs Zs))
    (Spf : ∀ Zs : DefSub P.A3.fam3.amb3, SPer (Dcf Zs)) (Zscf : DefSub P.A3.fam3.amb3 → IndefScale P.A3.fam3.base3)
    (S : Formalism.L2.SG.SpectralTiesReal.STiesR Rc) : Type 1 where

  T : CoreJ D

  [alg : Algebra T.Q.c.F D.what₂.LL]

  Q : RealT Rc P Dcf Spf Zscf S T.Q.c.F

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
attribute [instance] RealTB.alg
variable {Rc : Formalism.L2.RecT ex} {P : RowSideFamily ex} {Dcf : ∀ Zs : DefSub P.A3.fam3.amb3, DefCols (P.A3.side3 P.Ps P.ψs Zs)}
  {Spf : ∀ Zs : DefSub P.A3.fam3.amb3, SPer (Dcf Zs)} {Zscf : DefSub P.A3.fam3.amb3 → IndefScale P.A3.fam3.base3}
  {S : Formalism.L2.SG.SpectralTiesReal.STiesR Rc}
structure RowsB (B : RealTB Rc P Dcf Spf Zscf S) : Prop where

  ioExt : IoExt B.Q.Rl.toRealDat

  oneMap : ∀ i, OneMapRowR B.T B.Q.Rl.toRealDat B.κ B.v₀ B.O (phEff B.Q.Rl) i
structure InB (B : RealTB Rc P Dcf Spf Zscf S) : Prop where

  jEvExists : JEvExists B.T B.Q.Rl.toRealDat B.κ B.v₀

  jEvBar : JEvBar B.T B.Q.Rl.toRealDat B.κ

  evInj : EvInj B.T B.Q.Rl.toRealDat B.v₀

  jUnif : JUnif B.T B.Q.Rl.toRealDat B.κ B.v₀

  geoAct : GeoAct B.T B.Q.Rl.toRealDat B.κ B.v₀

  latFull : LatFull B.T B.κ

  dimMatch : DimMatch B.T B.Q.Rl.toRealDat B.κ
end Formalism.IndefR


