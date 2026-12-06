-- Prove2me | solution 1 for GlobalTheory.OppConv.zip_opp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:41:27.757543+00:00
-- url     : https://prove2.me/submissions/602bf267-720f-4cf3-8215-4370a111287d

import Mathlib
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeSndRel
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlippedFiniteTensorOfRepresentingOppositePath
import Theorems.hex_31.hex_bc.Thm_GlobalTheory_OppConv_restrictPol_append
import Theorems.hex_88.hex_3b.Thm_GlobalTheory_OppConv_zip_append
import Theorems.hex_4e.hex_e7.Thm_GlobalTheory_OppConv_zip_row
import Theorems.hex_fc.hex_21.Thm_GlobalTheory_OppConv_zip_down
import Theorems.hex_bb.hex_ab.Thm_GlobalTheory_OppConv_restrictPol_row
import Theorems.hex_ad.hex_ac.Thm_GlobalTheory_OppConv_restrictPol_down
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e3.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_pair
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.OppConv
open GlobalTheory.FlipRun GlobalTheory.RowClaim
variable {D : D7} {T : Type}
variable {L : LevCh D T} {sc : Consts} {G : GridData L sc} {X Y : Node}
variable (t : T)
namespace GlobalTheory.OppConv
theorem _root_.solution (W : G.Weil) (P : PolE G) (d : SchRow G × SchDown G t) :
    Path.Fam.zip (fun a (f : Sch G a) Q => W.fock a.pair f Q) (oppFam t d) (restrictPol P (oppPath t D.R.m)) =
      oppPure W t (toOpp P) d := by
  unfold oppPath oppFam oppPure
  rw [restrictPol_append, zip_append, restrictPol_row, restrictPol_down, zip_row, zip_down]
  rfl
end GlobalTheory.OppConv
