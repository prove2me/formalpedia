-- Prove2me | solution 1 for GlobalTheory.HeightCounting.Up.SeriesStep.listSt_oTw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T09:02:53.432299+00:00
-- url     : https://prove2.me/submissions/dfd5bb18-d546-4a42-bccd-cf25fc48f71a

import Mathlib
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_7b.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistList
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceModelImp
import Definitions.hex_1f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DofOTw
import Definitions.hex_96.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GridStaircaseLatticeFirstColumnTransportStages
import Definitions.hex_e4.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeEquiv
import Definitions.hex_55.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedStateTransportHeqLevelsStatement
import Definitions.hex_62.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNewTwistLamFullStatement
import Definitions.hex_4e.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SecondBoundOfPrimitive
import Theorems.hex_5b.hex_37.Thm_GlobalTheory_HeightCounting_Up_SeriesStep_listPin_oTw
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.Up.SeriesStep
open GlobalTheory.Mem.R3.Tr
variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {P : Pre2 K w}
namespace GlobalTheory.HeightCounting.Up.SeriesStep
theorem _root_.solution (cDep : ℝ) (x : St P) (N : TwNew (Dof x))
    (hN : ∀ Z : GlobalTheory.LamTie.LamDat (Dof x), GlobalTheory.LamTie.IsLamTieFull (Dof x).ntw Z → GlobalTheory.LamTie.IsLamTieFull N.tw Z)
    (x' : St P) (ho : x'.o = oTw x N)
    (hR : HEq x'.m.z.R.toRealDat.toLevCh (GlobalTheory.Mem.R3.Tr.levCh (a := x.o.Z) (oTw x N).Z x.m.z.R.toRealDat.toLevCh))
    (h : ListSt cDep x) : ListSt cDep x' := by
  unfold ListSt
  generalize x'.m.z.R.toRealDat.toLevCh = Lc' at hR ⊢
  revert Lc'
  unfold Dof
  rw [ho]
  intro Lc' hR
  rw [eq_of_heq hR]
  exact listPin_oTw x N hN _ _ _ h
end GlobalTheory.HeightCounting.Up.SeriesStep
