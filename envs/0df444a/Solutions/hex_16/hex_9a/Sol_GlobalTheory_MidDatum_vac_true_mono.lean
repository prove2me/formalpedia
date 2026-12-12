-- Prove2me | solution 1 for GlobalTheory.MidDatum.vac_true_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:22:30.038918+00:00
-- url     : https://prove2.me/submissions/1318e2b0-ebca-412f-94a9-1dfe1e9d0133

import Definitions.hex_5e.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_QLev
import Definitions.hex_f0.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ProdDat
import Definitions.hex_f8.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaAtSeesawProductDatumEqVacuumCombinationsStatement
import Definitions.hex_b0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DescentDataStepLatticeStatement
import Definitions.hex_78.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DescentDataStepVectorStatement
import Definitions.hex_03.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DescentDataStepSelfDualStatement
import Definitions.hex_00.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalCombinationsComposeFinitelyManyPlacesStatement
import Definitions.hex_4d.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationsDistinctSplitPlacesCollectStatement
import Definitions.hex_86.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FoldrSplitPlaceSecondCombinationsVacuumNeZeroStatement
import Definitions.hex_bc.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DescentDataChainStep
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_ce.hex_e1.Thm_GlobalTheory_Core_Rk_TrueD_elim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.LocMod GlobalTheory.MiS ValuativeRel
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Fam
open GlobalTheory GlobalTheory.MidDatum
namespace GlobalTheory.MidDatum
theorem _root_.solution {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {LS : GlobalTheory.FinPl.Lat S} {LT : GlobalTheory.FinPl.Lat T}
    (P : GlobalTheory.FinPl.Pl D → Prop) {F : WO S T → ℂ} (h : GlobalTheory.FinPl.Vac ψ S T LS LT (fun _ => True) F) :
    GlobalTheory.FinPl.Vac ψ S T LS LT P F := by
  have hle : latO S T (LS : Set _) (LT : Set _) P ≤ latO S T (LS : Set _) (LT : Set _) (fun _ => True) := by
    apply AddSubgroup.closure_mono
    rintro w ⟨α, hα, -, rest⟩
    exact ⟨α, hα, fun _ hv => (hv trivial).elim, rest⟩
  exact ⟨h.1, fun u hu => h.2.1 u (hle hu), fun e he u hu hh => h.2.2 e he u (hle hu) hh⟩
end GlobalTheory.MidDatum
