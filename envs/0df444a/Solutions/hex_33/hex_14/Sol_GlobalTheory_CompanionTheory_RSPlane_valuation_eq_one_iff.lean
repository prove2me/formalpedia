-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSPlane.valuation_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T14:18:25.745199+00:00
-- url     : https://prove2.me/submissions/d944ce62-b3d4-4fcf-9ca6-908eb253c37f

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCompSymm
import Definitions.hex_5d.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergFifthOfSecond
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_3c.hex_10.Thm_Formalism_FourierDecayAlt_P_Mx3_ord
import Theorems.hex_48.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx4_ord
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_f0.hex_22.Thm_GroundTheory_LocalField_mem_valBall_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open ValuativeRel
open scoped ValuativeRel ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSPlane
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
omit [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.RSPlane
theorem _root_.solution {x : F} (hx : x ≠ 0) : valuation F x = 1 ↔ ord x = 0 := by
  constructor
  · intro h
    have h0 : x ∈ valBall F 0 := mem_valBall_zero_iff.mpr (le_of_eq h)
    have h1 : x ∉ valBall F 1 := fun h' => (mem_valBall_one_iff.mp h').ne h
    have a := (mem_valBall_iff_le_ord hx).mp h0
    have b := mt (mem_valBall_iff_le_ord hx).mpr h1
    omega
  · intro h
    have h0 : x ∈ valBall F 0 := (mem_valBall_iff_le_ord hx).mpr h.ge
    have h1 : x ∉ valBall F 1 := fun h' => by
      have := (mem_valBall_iff_le_ord hx).mp h'
      omega
    have hle : valuation F x ≤ 1 := mem_valBall_zero_iff.mp h0
    have hnlt : ¬ valuation F x < 1 := fun h' => h1 (mem_valBall_one_iff.mpr h')
    exact le_antisymm hle (not_lt.mp hnlt)
end GlobalTheory.CompanionTheory.RSPlane
