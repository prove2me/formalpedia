-- Prove2me | solution 1 for GlobalTheory.UCls.Model.exists_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:07:45.305221+00:00
-- url     : https://prove2.me/submissions/95ac12a3-202b-4602-804c-0cf03f32942d

import Mathlib
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DefiniteBound
import Definitions.hex_00.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_OneAddZeta21PowSevenAddPowFourteenEqZero
import Definitions.hex_3b.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_SingleMemIntVec
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_31.hex_9c.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_MuCardLeTwo
import Definitions.hex_39.hex_b7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PosOfTorusNoLe
import Theorems.hex_de.hex_3e.Thm_GlobalTheory_UCls_Model_exists_half
import Theorems.hex_1b.hex_2b.Thm_Formalism_FrobeniusOrbits_HostHyp_toHypOdd
import Theorems.hex_97.hex_a0.Thm_Formalism_FrobeniusOrbits_hostMu
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_9d.hex_5d.Thm_Formalism_Q3_hostMu
import Theorems.hex_69.hex_3c.Thm_Formalism_TwoAdicCyclotomicDecomposition_HypQD_toHypOdd
import Theorems.hex_13.hex_ba.Thm_Formalism_TwoAdicCyclotomicDecomposition_layerExists
import Theorems.hex_d7.hex_f2.Thm_GlobalTheory_HostModel_unramified_of_sqrt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.Model
open NumberField Matrix GlobalTheory.AdLat ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.AR.Inst
open GlobalTheory.Up.Definite
namespace GlobalTheory.UCls.Model
theorem _root_.solution : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsCMField E),
    Unr E ∧ ∀ u : E, IsOfFinOrder u → u = 1 ∨ u = -1 := by
  have hh : Formalism.FrobeniusOrbits.HostHyp 11 7 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨L, _, _, ζ, a, b, h⟩ := Formalism.TwoAdicCyclotomicDecomposition.layerExists (0 + 2) 11 7
  have := Formalism.FrobeniusOrbits.isCMField_hostE hh.toHypOdd h
  refine ⟨Formalism.FrobeniusOrbits.hostE ζ a b, inferInstance, inferInstance, inferInstance, ?_, fun u hu => ?_⟩
  · have ha : Formalism.FrobeniusOrbits.aE ζ a b ^ 2 = -((11 : ℕ) : Formalism.FrobeniusOrbits.hostE ζ a b) := by
      apply Subtype.ext
      exact h.2.1
    have hb : Formalism.FrobeniusOrbits.bE ζ a b ^ 2 = -((7 : ℕ) : Formalism.FrobeniusOrbits.hostE ζ a b) := by
      apply Subtype.ext
      exact h.2.2.1
    obtain ⟨y₁, w₁, h1, h2⟩ := exists_half (m := 3) (by norm_num) ha
    obtain ⟨y₂, w₂, h3, h4⟩ := exists_half (m := 2) (by norm_num) hb
    exact GlobalTheory.HostModel.unramified_of_sqrt (by norm_num : Nat.Coprime 11 7) h1 h3 h2 h4
  · exact Formalism.FrobeniusOrbits.hostMu 0 11 7 hh (by norm_num) L ζ a b h u (isOfFinOrder_iff_pow_eq_one.1 hu)
end GlobalTheory.UCls.Model
