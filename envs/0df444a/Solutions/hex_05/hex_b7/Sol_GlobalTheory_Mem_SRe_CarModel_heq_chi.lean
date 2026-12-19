-- Prove2me | solution 1 for GlobalTheory.Mem.SRe.CarModel.heq_chi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:26:44.115599+00:00
-- url     : https://prove2.me/submissions/bf1d09a8-0e94-4031-99d3-e6c7066411a1

import Mathlib
import Definitions.hex_65.hex_09.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_UpLReStage
import Definitions.hex_b8.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPtOfMulJ0Decoration
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_ee.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSameFOfDiv
import Definitions.hex_2a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpectralComparisonTransportedDivisionLatticeChan
import Definitions.hex_cd.hex_98.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotLv3MvFixH
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SRe GlobalTheory.Mem.SRe.CarModel
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TopCh GlobalTheory.Mem.ColAd Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.SRe.CarModel
theorem _root_.solution {G : Type} [Group G] {U U' : Subgroup G} {chi : U →* ℂˣ} {chi' : U' →* ℂˣ}
    (h : ∀ x : U, ∃ hx : x.1 ∈ U', chi' ⟨x.1, hx⟩ = chi x) (h' : ∀ x : U', ∃ hx : x.1 ∈ U, chi ⟨x.1, hx⟩ = chi' x) :
    U' = U ∧ HEq chi' chi := by
  have e : U' = U := le_antisymm (fun x hx => (h' ⟨x, hx⟩).1) (fun x hx => (h ⟨x, hx⟩).1)
  subst e
  exact ⟨rfl, heq_of_eq (MonoidHom.ext fun x => (h x).2)⟩
end GlobalTheory.Mem.SRe.CarModel
