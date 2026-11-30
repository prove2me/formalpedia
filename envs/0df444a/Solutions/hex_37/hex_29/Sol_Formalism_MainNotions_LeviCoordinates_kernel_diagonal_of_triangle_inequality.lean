-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.kernel_diagonal_of_triangle_inequality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:24:37.617008+00:00
-- url     : https://prove2.me/submissions/c63688a0-be20-4f8f-97d9-7680ed40e0a4

import Definitions.hex_48.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfDecayThreshold
import Definitions.hex_56.hex_b4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfTriangleInequality
import Theorems.hex_67.hex_a3.Thm_Formalism_MainNotions_LeviCoordinates_ConvDecay_of
import Theorems.hex_f0.hex_5e.Thm_Formalism_MainNotions_LeviCoordinates_rrk_phi_int
import Theorems.hex_07.hex_86.Thm_Formalism_MainNotions_LeviCoordinates_rrk_h_nonneg
import Theorems.hex_ca.hex_77.Thm_Formalism_MainNotions_BridgeLemma_lowest_K_type_projector_exists
import Theorems.hex_20.hex_c3.Thm_Formalism_MainNotions_LeviCoordinates_PhiIdem_of
import Theorems.hex_79.hex_11.Thm_Formalism_MainNotions_LeviCoordinates_kernel_diagonal_of_decay_threshold
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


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
open MeasureTheory NumberField Set TopologicalSpace
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
open Formalism.HermitianLatticeCounting.S7 (decExp)
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h2 : adm2 D) (hdec : DiscreteSeriesDecayBound D) (hloc : LocalProjectorRealPlace D) (X : CData) {n₀ : ℕ}
    {A : ℝ} (hX : X.HypB n₀ A) (hn1 : 1 ≤ X.I.n) (h1 : X.GapAboveThreeHalvesPower) (h363 : X.GapAboveSquareRootThreshold 363) (hu : UnimodA X) (htri : DistTri)
    (hn : AllCount X (2 * (X.I.n : ℝ) ^ 2)) : X.KernelDiag :=
  kernel_diagonal_of_decay_threshold D hloc X hX hn1 h1 h363 hu
    (ConvDecay_of D hdec X hX h1 (lowest_K_type_projector_exists D h2 X hX) (rrk_h_nonneg X h1) htri (PhiIdem_of D hloc X hX h1)
      (rrk_phi_int D hloc X hX h1)) hn
end Formalism.MainNotions.LeviCoordinates
