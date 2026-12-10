-- Prove2me | solution 1 for GlobalTheory.LevelLast.vac_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T14:18:32.29891+00:00
-- url     : https://prove2.me/submissions/53e3fc1f-04dc-4e74-b30c-03aac7ef05e8

import Mathlib
import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_2a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationDisjointPlacesCommuteVacuaStatement
import Definitions.hex_0a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixSupportedAtPlaceOfIsHalfSplitPointStatement
import Definitions.hex_b4.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaConstMul
import Definitions.hex_4b.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntIndFromCols
import Definitions.hex_f5.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceDoubleStepKernelLocalModelsStatement
import Definitions.hex_ce.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AtMostOneHolds
import Definitions.hex_00.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapBesselToFourierJacobiLocalModelStatement
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatThetaMapsConvergeThetaFunctionsStatement
import Definitions.hex_23.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapsSatisfyFlatLawsFinitePlacesStatement
import Definitions.hex_b4.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumLocalModelFormulaStatement
import Definitions.hex_5e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralIndicatorGivesLocalVacuumSplitPlaceStatement
import Definitions.hex_f6.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatContrIntIndicator
import Definitions.hex_d3.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselFourierJacobiNormalFramesExistSplitPlace
import Definitions.hex_07.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapsPreserveSchwartzBruhatAndSurjective
import Definitions.hex_51.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumTransportSourceRationalIsometry
import Definitions.hex_42.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsThetaFunOConstMul
import Definitions.hex_13.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceMatrixOfIsNonarchimedeanLocalField
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_e4.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawLastTwoStepsValueFixedLevelPlaces
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_ce.hex_e1.Thm_GlobalTheory_Core_Rk_TrueD_elim
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_2c.hex_c9.Thm_GlobalTheory_T_heisenbergCombination_disjoint_places_commute_vacua
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LevelLast
open GlobalTheory.LocMod GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain ValuativeRel
variable {D : D7} {c : Comm D} {v : VCom c}
namespace GlobalTheory.LevelLast
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {S T : HSp D} {LS LT} (hS : IsSelfDualC S LS)
    (hT : IsSelfDualC T LT) {P : Pl D → Prop} {w : Pl D} (hw : P w) {f} (hf : Vac ψ S T LS LT P f) :
    Vac ψ S T LS LT (· = w) f := by
  have e : (fun p => p = w ∨ (P p ∧ p ≠ w)) = P := funext fun p => propext
    ⟨fun h => h.elim (fun h => h ▸ hw) And.left, fun h => (em (p = w)).imp id fun h' => ⟨h, h'⟩⟩
  have := (GlobalTheory.T.heisenbergCombination_disjoint_places_commute_vacua D ψ hψ S T (· = w) (fun p => P p ∧ p ≠ w) fun p h1 h2 => h2.2 h1).2.2.2.2 LS LT f hS hT
  rw [e] at this
  exact (this.1 hf).1
end GlobalTheory.LevelLast
