-- Prove2me | solution 1 for GlobalTheory.ThetaSquare.finRealComm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:40:19.511834+00:00
-- url     : https://prove2.me/submissions/5eb107ab-eab4-4733-8498-b0f9a20f8e13

import Mathlib
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_0b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSquareIntegrable
import Theorems.hex_b9.hex_4a.Thm_GlobalTheory_FinTranslate_dRho_heisO
import Theorems.hex_29.hex_d3.Thm_GlobalTheory_FinTranslate_heisO_heisO
import Theorems.hex_32.hex_73.Thm_GlobalTheory_FinTranslate_symplOH_fin_real
import Theorems.hex_00.hex_b3.Thm_GlobalTheory_OrientedHeis_heisO_heisO
import Theorems.hex_6f.hex_93.Thm_GlobalTheory_OrientedHeis_symplOH_fin_real
import Theorems.hex_36.hex_c2.Thm_GlobalTheory_SplitScalar_heisO_heisO
import Theorems.hex_18.hex_bf.Thm_GlobalTheory_WeilVacMove_heisO_heisO
import Theorems.hex_15.hex_61.Thm_GlobalTheory_WeilVacMove_symplOH_fin_real
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Ker (ipO)
open GlobalTheory.OrientedHeis GlobalTheory.FockCompare GlobalTheory.IndefiniteRowSideFullHecke.HermitianSymplecticScalars
open scoped TensorProduct ComplexConjugate
open GlobalTheory GlobalTheory.ThetaSquare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {V W : HSp D}
namespace GlobalTheory.ThetaSquare
theorem _root_.solution (hθ : IsInfFam θ) : FinRealComm ψ θ V W := by
  refine fun u hu => ⟨fun v hv f => ?_, fun τ z f _ => (GlobalTheory.FinTranslate.dRho_heisO hθ hu τ z f).symm⟩
  rw [heisO_heisO, heisO_heisO, (symplOH_fin_real hu hv).1, (symplOH_fin_real hu hv).2, add_comm]
end GlobalTheory.ThetaSquare
