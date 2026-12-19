-- Prove2me | Definitions.hex_3b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EnlargedBaseLb2Transport
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EnlargedBaseLb2Transport
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T07:27:53.319492+00:00
-- url     : https://prove2.me/theorems/3bf0105e-9957-5ca0-bc0c-76a645a59e31
-- title:
--   Enlarged Base Lb2 Transport
-- statement:
--   Definitions and structural lemmas for Enlarged Base Lb2 Transport, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EnlargedBaseLb2Transport.lean

import Mathlib
import Definitions.hex_6b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnlocalizedSaturatedState
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_1f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DofOTw
import Definitions.hex_12.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaPsi
import Definitions.hex_59.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExtTwistedPlaces
import Definitions.hex_0d.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThirdLevelOfGoodTwists
import Theorems.hex_e5.hex_23.Thm_Formalism_FourierDecayAlt_P_GeometricRayBounds_nexp
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_de.hex_8e.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L4_xLam
import Theorems.hex_a7.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx6_L4_xLam
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_8e.hex_e0.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_int
import Theorems.hex_80.hex_9d.Thm_Formalism_L2_Host_NGalChrTied_delta
import Theorems.hex_b1.hex_b9.Thm_Formalism_LFunctionChainParameters_LChain6_Chi8_chi1
import Theorems.hex_e2.hex_04.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_int
import Theorems.hex_a8.hex_01.Thm_Formalism_PairingDivisionLocalBalance_GeV_int
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_68.hex_0d.Thm_GlobalTheory_DatumLaw_IsMul_int
import Theorems.hex_32.hex_95.Thm_GlobalTheory_GalChar_IsGal_side
import Theorems.hex_ee.hex_b9.Thm_GlobalTheory_Mem_Col2_IdxEx_Rep_int
import Theorems.hex_7b.hex_eb.Thm_GlobalTheory_Mem_Top_TwChar_plUnder_surjective
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_44.hex_8f.Thm_GlobalTheory_Serre_IsLinearHom_int
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_59.hex_bd.Thm_PI_BlockRatReal_UnitaryGroupMassFormula_s2
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HeightCounting.Up.CopyEx
section Gen
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Rows Formalism.MainNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.TwInputs.Move
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
structure Cp (D : D7) {R : Ranks} {H : Host R} {r : Rows.Data R} [NumberField r.LL] [StarRing r.LL] {L : IntermediateField ℚ r.LL}
    {N : NData R H r} (e : ↥L ≃+* ↥D.LL0) (X : NTw R H r L N) (Y : NExp R H r L N X) : Prop where
  xcc : HEq D.ntw.cc X.cc
  xTw : HEq D.ntw.Tw X.Tw
  xl : HEq D.ntw.l X.l
  fixedFieldTransport_baseIntegerRing_heq : HEq D.ntw.O0 X.O0
  fixedFieldTransport_baseIntegerCommRing_heq : HEq D.ntw.crO0 X.crO0
  fixedFieldTransport_baseIntegerAlgebra_heq : HEq D.ntw.algO0 X.algO0
  fixedFieldTransport_baseIntegerTopology_heq : HEq D.ntw.topO0 X.topO0
  xO : HEq D.ntw.O X.O
  xcrO : HEq D.ntw.crO X.crO
  xalgO : HEq D.ntw.algO X.algO
  xOk : HEq D.ntw.Ok X.Ok
  xcrOk : HEq D.ntw.crOk X.crOk
  xalgOk : HEq D.ntw.algOk X.algOk
  xzk : HEq D.ntw.zk X.zk
  xpD : HEq D.ntw.pD X.pD
  xchi1 : HEq D.ntw.chi1 X.chi1
  xSig : HEq D.ntw.Sig X.Sig
  xfinSig : HEq D.ntw.finSig X.finSig
  xjS : HEq D.ntw.jS X.jS
  xside : HEq D.ntw.side X.side
  xrhoS : HEq D.ntw.rhoS X.rhoS
  fixedFieldTransport_initialPlaceSet_heq : HEq D.ntw.S0 X.S0
  xhEig : HEq D.ntw.hEig X.hEig
  xLam : HEq D.ntw.abelian₂ X.abelian₂
  xsideL : HEq D.ntw.sideL X.sideL
  xRCG : HEq D.ntw.RCG X.RCG
  xgrpRCG : HEq D.ntw.grpRCG X.grpRCG
  xfinRCG : HEq D.ntw.finRCG X.finRCG
  xart : HEq D.ntw.art X.art
  xth : HEq D.ntw.th X.th
  xdelta : HEq D.ntw.delta X.delta
  xB : HEq D.ntw.B X.B
  xacgB : HEq D.ntw.acgB X.acgB
  xmodB : HEq D.ntw.modB X.modB
  xTheta : HEq D.ntw.Theta X.Theta
  xhk : HEq D.ntw.hk X.hk
  xThetaPsi : HEq D.ntw.ThetaPsi X.ThetaPsi
  xtopO : HEq D.ntw.topO X.topO
  xfinLam : HEq D.ntw.finLam X.finLam
  xjL : HEq D.ntw.jL X.jL
  xs2 : HEq D.ntw.s2 X.s2
  xlamG : HEq D.ntw.lamG X.lamG
  xXv : HEq D.ntw.Xv X.Xv
  xqs : HEq D.ntw.qs X.qs
  xres : HEq D.ntw.res X.res
  yFm : HEq D.nexp.Fm Y.Fm
  yacgFm : HEq D.nexp.acgFm Y.acgFm
  ymodFmK : HEq D.nexp.modFmK Y.modFmK
  ymodFmO : HEq D.nexp.modFmO Y.modFmO
  yactG : HEq D.nexp.actG Y.actG
  yU : HEq D.nexp.U Y.U
  ypsiU : HEq D.nexp.psiU Y.psiU
  yeAlg : HEq D.nexp.eAlg Y.eAlg
  yDat : HEq D.nexp.Dat Y.Dat
  yth : HEq D.nexp.th Y.th
  ylev : HEq D.nexp.lev Y.lev
  ythPsi : HEq D.nexp.thPsi Y.thPsi
  yMtV : HEq D.nexp.MtV Y.MtV
  yacgMt : HEq D.nexp.acgMt Y.acgMt
  ymodMtK : HEq D.nexp.modMtK Y.modMtK
  ymodMtO : HEq D.nexp.modMtO Y.modMtO
  yMtLat : HEq D.nexp.MtLat Y.MtLat
  ythP : HEq D.nexp.thP Y.thP
  yhkF : HEq D.nexp.hkF Y.hkF
  yBsup : HEq D.nexp.Bsup Y.Bsup
  yembB : HEq D.nexp.embB Y.embB
  ythU : HEq D.nexp.thU Y.thU
  ydelU : HEq D.nexp.delU Y.delU
  ytwPsi : HEq D.nexp.twPsi Y.twPsi
  ytwDel : HEq D.nexp.twDel Y.twDel
  yeH : HEq D.nexp.eH Y.eH
  emb0 : ∀ i i', HEq i i' → ∀ x, HEq (D.ntw.emb0 i (e x)) (X.emb0 i' x)
  emb0b : ∀ i i', HEq i i' → ∀ x, HEq (D.ntw.emb0b i (e x)) (X.emb0b i' x)
  eLL0 : ∀ g g', HEq g g' → e (Y.eLL0 g') = D.nexp.eLL0 g
  grp : G0g D.nd = G0g N
  int : ∀ i i', HEq i i' → ∀ x : L,
    (∃ y ∈ IsLocalRing.maximalIdeal (D.ntw.O0 i), algebraMap (D.ntw.O0 i) (FractionRing (D.ntw.O0 i)) y = D.ntw.emb0 i (e x)) ↔
      ∃ y ∈ IsLocalRing.maximalIdeal (X.O0 i'), algebraMap (X.O0 i') (FractionRing (X.O0 i')) y = X.emb0 i' x
end Gen
section Types
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem.Top
end Types
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.TwistChoice
open GlobalTheory.Mem.Top.TwChar (plUnder incl embLL_incl mem_plUnder plUnder_surjective)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
variable {K : Ctx} {B B' : Base} {f : Top.Fr B.toPre} {f' : Top.Fr B'.toPre} {T : TwDat B} {T' : TwDat B'} {w : ColW B f T}
  {w' : ColW B' f' T'}
end GlobalTheory.HeightCounting.Up.CopyEx
end


