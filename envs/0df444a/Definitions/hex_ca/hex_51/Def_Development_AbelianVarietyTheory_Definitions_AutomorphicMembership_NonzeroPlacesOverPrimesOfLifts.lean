-- Prove2me | Definitions.hex_ca.hex_51.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroPlacesOverPrimesOfLifts
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroPlacesOverPrimesOfLifts
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T12:26:12.248953+00:00
-- url     : https://prove2.me/theorems/ca514997-7a32-5f62-b7de-df6eb9da0c02
-- title:
--   Nonzero Places Over Primes Of Lifts
-- statement:
--   Definitions and structural lemmas for Nonzero Places Over Primes Of Lifts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonzeroPlacesOverPrimesOfLifts.lean

import Mathlib
import Definitions.hex_ab.hex_5f.Def_P2M_NonzeroPlacesLifts_435d0cd3ea15
import Definitions.hex_04.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinTypRepCast
import Definitions.hex_7b.hex_b8.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_IrrationalRotationBk
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Theorems.hex_c6.hex_0f.Thm_Formalism_GM_leadingTermLemmas_core
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_75.hex_0b.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Branch_core
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_5a.hex_39.Thm_Formalism_L2_Th1_F_EtaEis_core
import Theorems.hex_e4.hex_f4.Thm_Formalism_L2_Th1_F_ThreeTermRelation_core
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_5e.hex_63.Thm_Formalism_LatticeBaseChangeAlt_LatticeIndexBis_core
import Theorems.hex_06.hex_0e.Thm_Formalism_MainNotions_G_symbolGeneratorData_core
import Theorems.hex_34.hex_d5.Thm_Formalism_MainNotions_PlaneGram_TwistData_SameBlockAlt_refl
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_be.hex_24.Thm_GlobalTheory_CubeFace_face
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_1f.hex_dd.Thm_GlobalTheory_MemLoc_TateTwist_full
import Theorems.hex_8d.hex_b9.Thm_GlobalTheory_Mem_Top_Bl_StepW_trans
import Theorems.hex_c5.hex_6e.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_3f.hex_0c.Thm_PI_TwistedEisensteinNonvanishing_W_core
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3.Tr
namespace GlobalTheory.Mem.R3.Rw.StateChecks
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {Wt : Set B.places.Pl}
section Types
variable {C : Cols B} {a : Late B C} (b : Late B C) {G : Type} [Group G] [Fintype G] {Pl0 T₀ : Type}
  {Ks : Type} [Field Ks] [NumberField Ks] [iK : Algebra Ks a.D.what₂.LL] {A : FamIn a.D.what₂.LL G Pl0 T₀ a.D.R.m}
  {R : RealDat a.D A Ks} (F : Face a.D A) (y : Hd R) (y' : HdB b R) (E : Hs)
abbrev chB : ChainReal b.D := letI := alg b iK; y'.C (face b F)
abbrev lfB : LiftReal b.D (chB b F y') := letI := alg b iK; y'.L (face b F)
end Types
def copyR {Z : w.Lt} (Z' : w.Lt) {hX : B.fields.Ok} (z : Dat (w.st Z) w.I hX T Wt) :
    @RealDat3 (w.st Z').toD7 _ _ _ _ _ _ (famR (w.st Z') w.I hX (usedOf w.I T Wt) z.Xg z.tr) (coreJ (a := Z) Z' z.core).Q.c.F _ _
      ((by exact @alg B (@ColW.C B f T w) Z Z' (↥(@ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F (@Formalism.HC.HostRaw.E (@ColW.st B f T w Z).toD7.R.toFrame (@Formalism.HC.HostAx.toHostRaw (@ColW.st B f T w Z).toD7.R.toFrame (@Host.toHostAx (@ColW.st B f T w Z).toD7.R (@ColW.st B f T w Z).toD7.host))) (@Formalism.HC.HostRaw.instField (@ColW.st B f T w Z).toD7.R.toFrame (@Formalism.HC.HostAx.toHostRaw (@ColW.st B f T w Z).toD7.R.toFrame (@Host.toHostAx (@ColW.st B f T w Z).toD7.R (@ColW.st B f T w Z).toD7.host))) (@Formalism.HC.HostRaw.instNF (@ColW.st B f T w Z).toD7.R.toFrame (@Formalism.HC.HostAx.toHostRaw (@ColW.st B f T w Z).toD7.R.toFrame (@Host.toHostAx (@ColW.st B f T w Z).toD7.R (@ColW.st B f T w Z).toD7.host))) (Formalism.L2.Pj.instCMHost (@ColW.st B f T w Z).toD7) (@Formalism.L2.Pj.Par.H (@ColW.st B f T w Z).toD7 (@Formalism.L2.Pj.Core.Q (@ColW.st B f T w Z).toD7 (@Formalism.L2.Pj.CoreJ.toCore (@ColW.st B f T w Z).toD7 (@Dat.core (@ColW.st B f T w Z) (@ColW.px B f T w) (@ColW.I B f T w) hX T Wt z)))) (@Formalism.L2.Pj.Par.l (@ColW.st B f T w Z).toD7 (@Formalism.L2.Pj.Core.Q (@ColW.st B f T w Z).toD7 (@Formalism.L2.Pj.CoreJ.toCore (@ColW.st B f T w Z).toD7 (@Dat.core (@ColW.st B f T w Z) (@ColW.px B f T w) (@ColW.I B f T w) hX T Wt z)))) (@Formalism.L2.Pj.Par.c (@ColW.st B f T w Z).toD7 (@Formalism.L2.Pj.Core.Q (@ColW.st B f T w Z).toD7 (@Formalism.L2.Pj.CoreJ.toCore (@ColW.st B f T w Z).toD7 (@Dat.core (@ColW.st B f T w Z) (@ColW.px B f T w) (@ColW.I B f T w) hX T Wt z)))))) (@IntermediateField.toField Rat Complex Rat.instField Complex.instField (@DivisionRing.toRatAlgebra Complex (@Field.toDivisionRing Complex Complex.instField) Complex.instCharZero) (@ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F (@Formalism.HC.HostRaw.E (@ColW.st B f T w Z).toD7.R.toFrame (@Formalism.HC.HostAx.toHostRaw (@ColW.st B f T w Z).toD7.R.toFrame (@Host.toHostAx (@ColW.st B f T w Z).toD7.R (@ColW.st B f T w Z).toD7.host))) (@Formalism.HC.HostRaw.instField (@ColW.st B f T w Z).toD7.R.toFrame (@Formalism.HC.HostAx.toHostRaw (@ColW.st B f T w Z).toD7.R.toFrame (@Host.toHostAx (@ColW.st B f T w Z).toD7.R (@ColW.st B f T w Z).toD7.host))) (@Formalism.HC.HostRaw.instNF (@ColW.st B f T w Z).toD7.R.toFrame (@Formalism.HC.HostAx.toHostRaw (@ColW.st B f T w Z).toD7.R.toFrame (@Host.toHostAx (@ColW.st B f T w Z).toD7.R (@ColW.st B f T w Z).toD7.host))) (Formalism.L2.Pj.instCMHost (@ColW.st B f T w Z).toD7) (@Formalism.L2.Pj.Par.H (@ColW.st B f T w Z).toD7 (@Formalism.L2.Pj.Core.Q (@ColW.st B f T w Z).toD7 (@Formalism.L2.Pj.CoreJ.toCore (@ColW.st B f T w Z).toD7 (@Dat.core (@ColW.st B f T w Z) (@ColW.px B f T w) (@ColW.I B f T w) hX T Wt z)))) (@Formalism.L2.Pj.Par.l (@ColW.st B f T w Z).toD7 (@Formalism.L2.Pj.Core.Q (@ColW.st B f T w Z).toD7 (@Formalism.L2.Pj.CoreJ.toCore (@ColW.st B f T w Z).toD7 (@Dat.core (@ColW.st B f T w Z) (@ColW.px B f T w) (@ColW.I B f T w) hX T Wt z)))) (@Formalism.L2.Pj.Par.c (@ColW.st B f T w Z).toD7 (@Formalism.L2.Pj.Core.Q (@ColW.st B f T w Z).toD7 (@Formalism.L2.Pj.CoreJ.toCore (@ColW.st B f T w Z).toD7 (@Dat.core (@ColW.st B f T w Z) (@ColW.px B f T w) (@ColW.I B f T w) hX T Wt z)))))) (@Dat.alg (@ColW.st B f T w Z) (@ColW.px B f T w) (@ColW.I B f T w) hX T Wt z))) :=
  (by with_unfolding_all exact ((real3 (a := Z) Z' (iK := z.alg) z.R) :))
def St.rowsAre {P : Pre2 K w} (x : St P) (h : ∀ j v, 1 ≤ j → j ≤ B.R.m → x.o.η j v = P.q.eta j v) :
    RowsAre (w.st x.o.Z) w.I P.hX T P.Wt (Equiv.refl _) x.s.p0 where
  z := x.m.z
  intersectionNumber_baseChange := x.m.intersectionNumber_baseChange
  Y := x.r.Y
  Z := x.r.Z.full fun j v a b => (h j v a b).trans (x.m.eta j v).symm
  tup_ix t := (congrFun x.r.tup t).trans (x.m.tup t)
section Std
variable {C : Cols B} {a : Late B C} (b : Late B C) {px : PreX B.toPre} {I : ColIn B px} {hX : B.fields.Ok}
def cpR (z : Dat a.st I hX T Wt) :
    @RealDat3 b.st.toD7 _ _ _ _ _ _ (famR b.st I hX (usedOf I T Wt) z.Xg z.tr) (coreJ b z.core).Q.c.F _ _ ((by exact @alg B C a b (↥(@ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F (@Formalism.HC.HostRaw.E (@Late.st B C a).toD7.R.toFrame (@Formalism.HC.HostAx.toHostRaw (@Late.st B C a).toD7.R.toFrame (@Host.toHostAx (@Late.st B C a).toD7.R (@Late.st B C a).toD7.host))) (@Formalism.HC.HostRaw.instField (@Late.st B C a).toD7.R.toFrame (@Formalism.HC.HostAx.toHostRaw (@Late.st B C a).toD7.R.toFrame (@Host.toHostAx (@Late.st B C a).toD7.R (@Late.st B C a).toD7.host))) (@Formalism.HC.HostRaw.instNF (@Late.st B C a).toD7.R.toFrame (@Formalism.HC.HostAx.toHostRaw (@Late.st B C a).toD7.R.toFrame (@Host.toHostAx (@Late.st B C a).toD7.R (@Late.st B C a).toD7.host))) (Formalism.L2.Pj.instCMHost (@Late.st B C a).toD7) (@Formalism.L2.Pj.Par.H (@Late.st B C a).toD7 (@Formalism.L2.Pj.Core.Q (@Late.st B C a).toD7 (@Formalism.L2.Pj.CoreJ.toCore (@Late.st B C a).toD7 (@Dat.core (@Late.st B C a) px I hX T Wt z)))) (@Formalism.L2.Pj.Par.l (@Late.st B C a).toD7 (@Formalism.L2.Pj.Core.Q (@Late.st B C a).toD7 (@Formalism.L2.Pj.CoreJ.toCore (@Late.st B C a).toD7 (@Dat.core (@Late.st B C a) px I hX T Wt z)))) (@Formalism.L2.Pj.Par.c (@Late.st B C a).toD7 (@Formalism.L2.Pj.Core.Q (@Late.st B C a).toD7 (@Formalism.L2.Pj.CoreJ.toCore (@Late.st B C a).toD7 (@Dat.core (@Late.st B C a) px I hX T Wt z)))))) (@IntermediateField.toField Rat Complex Rat.instField Complex.instField (@DivisionRing.toRatAlgebra Complex (@Field.toDivisionRing Complex Complex.instField) Complex.instCharZero) (@ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F (@Formalism.HC.HostRaw.E (@Late.st B C a).toD7.R.toFrame (@Formalism.HC.HostAx.toHostRaw (@Late.st B C a).toD7.R.toFrame (@Host.toHostAx (@Late.st B C a).toD7.R (@Late.st B C a).toD7.host))) (@Formalism.HC.HostRaw.instField (@Late.st B C a).toD7.R.toFrame (@Formalism.HC.HostAx.toHostRaw (@Late.st B C a).toD7.R.toFrame (@Host.toHostAx (@Late.st B C a).toD7.R (@Late.st B C a).toD7.host))) (@Formalism.HC.HostRaw.instNF (@Late.st B C a).toD7.R.toFrame (@Formalism.HC.HostAx.toHostRaw (@Late.st B C a).toD7.R.toFrame (@Host.toHostAx (@Late.st B C a).toD7.R (@Late.st B C a).toD7.host))) (Formalism.L2.Pj.instCMHost (@Late.st B C a).toD7) (@Formalism.L2.Pj.Par.H (@Late.st B C a).toD7 (@Formalism.L2.Pj.Core.Q (@Late.st B C a).toD7 (@Formalism.L2.Pj.CoreJ.toCore (@Late.st B C a).toD7 (@Dat.core (@Late.st B C a) px I hX T Wt z)))) (@Formalism.L2.Pj.Par.l (@Late.st B C a).toD7 (@Formalism.L2.Pj.Core.Q (@Late.st B C a).toD7 (@Formalism.L2.Pj.CoreJ.toCore (@Late.st B C a).toD7 (@Dat.core (@Late.st B C a) px I hX T Wt z)))) (@Formalism.L2.Pj.Par.c (@Late.st B C a).toD7 (@Formalism.L2.Pj.Core.Q (@Late.st B C a).toD7 (@Formalism.L2.Pj.CoreJ.toCore (@Late.st B C a).toD7 (@Dat.core (@Late.st B C a) px I hX T Wt z)))))) (@Dat.alg (@Late.st B C a) px I hX T Wt z))) :=
  (by with_unfolding_all exact ((real3 b (iK := z.alg) z.R) :))
end Std
section StdState
end StdState
end GlobalTheory.Mem.R3.Rw.StateChecks
end


