-- Prove2me | solution 2 for GlobalTheory.DownLift.SplitIntLift.int_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T18:48:07.747567+00:00
-- url     : https://prove2.me/submissions/2f8dc881-eb53-45c2-9163-1841625b28ce

import Mathlib
import Definitions.hex_2a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankWeightComponentEq
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_79.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitProjAdeleComponentChartProperties
import Definitions.hex_d8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitIdempotentPrimeProjectionCorrespondence
import Definitions.hex_d9.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceUnitaryIntegralMatrixKeepsLattice
import Theorems.hex_47.hex_f9.Thm_GlobalTheory_DownLift_SplitIntLift_rdE_finSw
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_2d.hex_f5.Thm_GlobalTheory_LevSplit_swapAE_int
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_09.hex_8c.Thm_GlobalTheory_SplitProjChart_chart_rdA
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (FinPl idem SplitProj IsIdemOf IsProjAt adjCo grpCo frCo)
open GlobalTheory.DownLift.GenSplit
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.SplitIntLift
open GlobalTheory.LevSplit GlobalTheory.ParahoricLift Formalism.L2.NTheta GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting
variable {D : D7}
namespace GlobalTheory.DownLift.SplitIntLift
theorem _root_.solution {v : FinPl D} {φ : SplitProj D v} {e : Formalism.L2.Theta.AE D} (he : IsIdemOf φ e) (o : OI v) :
    ∃ s : Formalism.L2.Herm.intAf D.host.F D.host.E, rdE φ s = algebraMap (OI v) (Fv D.host.F v) o := by
  obtain ⟨h1, -, -, h4⟩ := (GlobalTheory.SplitProjChart.chart_rdA D v φ e he).1
  obtain ⟨a, ha⟩ := h1 (algebraMap (OI v) (Fv D.host.F v) o)
  refine ⟨⟨finSw D (e * a), swapAE_int ((h4 a).2 ⟨o, ha.symm⟩)⟩, ?_⟩
  show rdE φ (finSw D (e * a)) = _
  rw [rdE_finSw, RingHom.map_mul, he.2.2, one_mul, ha]
end GlobalTheory.DownLift.SplitIntLift
