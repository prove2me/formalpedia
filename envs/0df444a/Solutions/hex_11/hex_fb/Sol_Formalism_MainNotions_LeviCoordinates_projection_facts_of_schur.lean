-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.projection_facts_of_schur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:34:36.69126+00:00
-- url     : https://prove2.me/submissions/c1c5d043-0d5e-42c0-ac4f-22faf85b709e

import Definitions.hex_fc.hex_48.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ProjectionStatementOfFinal
import Definitions.hex_d4.hex_39.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OperatorExistsOfUnitaryContinuous
import Definitions.hex_32.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_UnitaryRepUnimodularOfFiniteVolume
import Definitions.hex_64.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfAbsoluteConvergence
import Definitions.hex_cc.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ProjectionStatementOfEnd
import Theorems.hex_ca.hex_77.Thm_Formalism_MainNotions_BridgeLemma_lowest_K_type_projector_exists
import Theorems.hex_7a.hex_97.Thm_Formalism_MainNotions_BridgeLemma_spherical_function_integrable_of_local
import Theorems.hex_e6.hex_ba.Thm_Formalism_MainNotions_LeviCoordinates_UnimodF_of_UnimodA
import Theorems.hex_12.hex_2f.Thm_Formalism_MainNotions_LeviCoordinates_cuspidal_range_of_final_facts
import Theorems.hex_ab.hex_97.Thm_Formalism_MainNotions_LeviCoordinates_integrable_one_place_of_local
import Theorems.hex_ab.hex_5f.Thm_Formalism_MainNotions_LeviCoordinates_kernel_diagonal_of_local_projector_of_abs_kernel_L2
import Theorems.hex_14.hex_22.Thm_Formalism_MainNotions_LeviCoordinates_projection_and_count_facts
import Theorems.hex_d8.hex_89.Thm_Formalism_MainNotions_LeviCoordinates_projection_count_cusp_of_trivial_idempotent
import Theorems.hex_41.hex_65.Thm_Formalism_MainNotions_LeviCoordinates_unitary_rep_of_finite_adelic_unimodular
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Set
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (D : Formalism.BasicNotions.D7) (n₀ : ℕ) (A C : ℝ) (hn₀ : 1 ≤ n₀) (hC : 46 ≤ C) (ha1 : adm1 D)
    (ha2 : adm2 D) (ha8 : adm8 D) (hdec : DiscreteSeriesDecayBound D) (hloc : LocalProjectorRealPlace D) (hS : cu_StepsEnd n₀ A C) :
    StepsB n₀ A C := by
  intro X hX t1 t2
  by_cases h1 : X.e 1 = 0
  · exact projection_count_cusp_of_trivial_idempotent X hX h1
  · obtain ⟨sU, sL, sS, sK, sA⟩ := hS X hX t1 t2
    have hUm : UnimodF X := UnimodF_of_UnimodA X sA
    have hR : RepA X := unitary_rep_of_finite_adelic_unimodular X hX hUm h1
    obtain ⟨p, c⟩ := projection_and_count_facts D ha1 X hX (spherical_function_integrable_of_local D (integrable_one_place_of_local D hloc) n₀ A X hX t1) hR hUm
    have hF : cu.FinStep X := by
      intro T hT hP
      obtain ⟨κ, -⟩ := c T hT hP
      have hfd : FiniteDimensional ℂ (X.I.eHom X.σs X.μf X.fund X.R X.Re) :=
        ha8 X.I n₀ A X.b X.lam X.g X.g₀ X.e X.H X.σ X.w X.Hs X.σs X.tens X.μf X.fund X.R X.Re hX.1 hX.2.1
      exact Module.Finite.equiv κ
    exact ⟨p, c, cuspidal_range_of_final_facts X D hdec hn₀ hC hX t1 t2 (lowest_K_type_projector_exists D ha2 X hX) hF
      ⟨sU, sL, sS, kernel_diagonal_of_local_projector_of_abs_kernel_L2 D hloc X hX t1 sA sK, sA⟩⟩
end Formalism.MainNotions.LeviCoordinates
