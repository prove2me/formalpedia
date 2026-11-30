-- Prove2me | solution 1 for GlobalTheory.KerZero.xOfZ_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:47:23.688376+00:00
-- url     : https://prove2.me/submissions/a2c811ad-2f28-4bc6-bebc-d2fb59de8cc2

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e5.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementB
import Definitions.hex_4c.hex_7f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HurwitzSubstituteTwoSeries
import Definitions.hex_0b.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OfClosedInt
import Definitions.hex_c7.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralOrbitSeriesStatement
import Definitions.hex_e8.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AddCoordExponentIntegralJetsUnramifiedStatement
import Definitions.hex_81.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StandardOrbitSeriesValuationBoundZero
import Theorems.hex_36.hex_a6.Thm_GlobalTheory_KerZero_hur_expF
import Theorems.hex_04.hex_c2.Thm_GlobalTheory_KerZero_hur_psubst
import Theorems.hex_82.hex_11.Thm_GlobalTheory_KerZero_cc_psubst
import Theorems.hex_8d.hex_22.Thm_GlobalTheory_KerZero_uL_spec
import Theorems.hex_57.hex_b3.Thm_GlobalTheory_KerZero_vL_spec
import Theorems.hex_ec.hex_11.Thm_GlobalTheory_KerZero_cc_expF
import Theorems.hex_6f.hex_39.Thm_GlobalTheory_KerZero_xOfZ_false
import Theorems.hex_f2.hex_30.Thm_GlobalTheory_KerZero_xOfZ_true
import Theorems.hex_8b.hex_0a.Thm_Formalism_ELL_FormalGroupPointsTorsion_two_le
import Theorems.hex_91.hex_8a.Thm_Formalism_ELL_FormalGroupQuadraticJets_cc_psubst
import Theorems.hex_2d.hex_6f.Thm_Formalism_FG_FormalGroupCoefficients_cc_subst
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_20.hex_65.Thm_Formalism_L2_KerInert_Jet_cc_subst
import Theorems.hex_cc.hex_62.Thm_Formalism_L2_KerInert_Jet_fc_of_subset
import Theorems.hex_46.hex_a4.Thm_Formalism_L2_KerInert_Jet_hur_C
import Theorems.hex_50.hex_99.Thm_Formalism_L2_KerInert_Jet_hur_X
import Theorems.hex_aa.hex_4d.Thm_Formalism_L2_KerInert_Jet_hur_mul
import Theorems.hex_b7.hex_37.Thm_Formalism_L2_KerInert_Jet_hur_neg
import Theorems.hex_4d.hex_65.Thm_Formalism_L2_KerInert_Jet_hur_of_int
import Theorems.hex_cd.hex_2d.Thm_Formalism_L2_KerInert_Jet_hur_subst
import Theorems.hex_a0.hex_10.Thm_Formalism_L2_KerInert_Jet_hur_substInv
import Theorems.hex_7b.hex_16.Thm_Formalism_L2_KerInert_Jet_hur_sum
import Theorems.hex_3d.hex_f8.Thm_Formalism_L2_KerInert_Jet_hur_zero
import Theorems.hex_c4.hex_c2.Thm_Formalism_L2_Th1_A_Q1_cc_subst
import Theorems.hex_d0.hex_4a.Thm_Formalism_L2_Th1_A_ZSer_cc_subst
import Theorems.hex_8f.hex_fe.Thm_Formalism_L2_Th1_B_Add1_cc_psubst
import Theorems.hex_1a.hex_ed.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_cc_subst
import Theorems.hex_c3.hex_7e.Thm_Formalism_L2_Th1_C_USideB_cc_subst
import Theorems.hex_bd.hex_1c.Thm_GlobalTheory_AddJet_cc_expF
import Theorems.hex_a6.hex_7a.Thm_GlobalTheory_AddJet_hur_expF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual addC thetaInZ sumE expF xOfZ)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob lgF at1)
open Formalism.L2.KerInert.Jet (Hur fc fc_of_subset hur_subst hur_mul hur_sum hur_zero hur_neg hur_C hur_X hur_of_int hur_substInv cc_subst)
open GlobalTheory GlobalTheory.KerZero
variable {l : ℕ} [Fact l.Prime]
variable {d N0 N1 : ℕ} [NeZero d]
variable {ι : Type}
namespace GlobalTheory.KerZero
theorem _root_.solution (σ : MaximalUnramifiedExtension l →+* MaximalUnramifiedExtension l) (hσ : UnrOK (MaximalUnramifiedExtension l) l σ) (om oms : ι → MaximalUnramifiedExtension l)
    (hO : ∀ r, ‖om r‖ ≤ 1 ∧ ‖oms r‖ ≤ 1) (x : Bool × ι × Fin N0 × Fin N1) :
    Hur (ball ℂ_[l]) (xOfZ (d := d) l (MaximalUnramifiedExtension l).subtype σ om oms x) ∧
      MvPowerSeries.constantCoeff (xOfZ (d := d) l (MaximalUnramifiedExtension l).subtype σ om oms x) = 0 := by
  have hl : 2 ≤ l := (Fact.out : l.Prime).two_le
  obtain ⟨t, r, a, b⟩ := x
  cases t
  · rw [xOfZ_false]
    have h := uL_spec (d := d) hσ (hO r).2 a b
    exact ⟨hur_psubst _ h.2 h.1 (hur_expF _ hl), cc_psubst h.2 (cc_expF hl)⟩
  · rw [xOfZ_true]
    have h := vL_spec (d := d) hσ (hO r).1 a b
    exact ⟨hur_psubst _ h.2 h.1 (hur_expF _ hl), cc_psubst h.2 (cc_expF hl)⟩
end GlobalTheory.KerZero
