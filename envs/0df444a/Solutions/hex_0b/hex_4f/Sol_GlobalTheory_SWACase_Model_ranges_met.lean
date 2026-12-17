-- Prove2me | solution 1 for GlobalTheory.SWACase.Model.ranges_met
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:08:34.570481+00:00
-- url     : https://prove2.me/submissions/7cb1d11f-f492-4aaf-b54f-00134e6bde96

import Mathlib
import Definitions.hex_09.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WeilRangeOfAll
import Definitions.hex_bf.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermNDNegGram
import Definitions.hex_85.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConclusionZero_fadac190426f6728
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Definitions.hex_dd.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsField
import Theorems.hex_e1.hex_11.Thm_GlobalTheory_SWACase_Model_hypsMet
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_26.hex_d7.Thm_Formalism_FourierDecayAlt_Q_TInvW_coord
import Theorems.hex_ae.hex_26.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Herm4_coord
import Theorems.hex_00.hex_60.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SD_coord
import Theorems.hex_2e.hex_09.Thm_Formalism_L2_Th1_F_Cm1_coord
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_a8.hex_a7.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_coord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.SWLit GlobalTheory.SWLink
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (UA incM ratU)
open GlobalTheory.WeilM (Darboux symp schA thetaSum UG)
open GlobalTheory.SiegelFormula (coord)
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SWACase GlobalTheory.SWACase.Model
namespace GlobalTheory.SWACase.Model
theorem _root_.solution (D : D7) (n : ℕ) (hn : 1 ≤ n) :
    (∃ m, 1 ≤ m ∧ 2 * n < m ∧ HypsMet D.host.F D.host.E D.sp.cm.sig n m) ∧
    (∃ m, 1 ≤ m ∧ (n < m ∧ m ≤ 2 * n) ∧ HypsMet D.host.F D.host.E D.sp.cm.sig n m) ∧
    ∃ m, 1 ≤ m ∧ m ≤ n ∧ HypsMet D.host.F D.host.E D.sp.cm.sig n m :=
  ⟨⟨2 * n + 1, by omega, by omega, hypsMet D _ _⟩, ⟨2 * n, by omega, by omega, hypsMet D _ _⟩,
    ⟨n, hn, le_rfl, hypsMet D _ _⟩⟩
end GlobalTheory.SWACase.Model
