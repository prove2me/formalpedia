-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisDens.H_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T17:09:30.128187+00:00
-- url     : https://prove2.me/submissions/2352d888-60a3-40da-87e0-ebf6f535c29c

import Mathlib
import Definitions.hex_99.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_EmDefs
import Definitions.hex_2a.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralLeOfMinor
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisDens
variable {X N : Type} [MeasurableSpace X] [MeasurableSpace N] {lam : Measure N} [SFinite lam]
  {k : N → X → ℂ}
namespace GlobalTheory.CompanionTheory.EisDens
theorem _root_.solution (g : N → ℂ) (hg : Integrable g lam) (hk1 : ∀ x z, ‖k x z‖ ≤ 1) (z : X) :
    ‖∫ x, g x * k x z ∂lam‖ ≤ ∫ x, ‖g x‖ ∂lam :=
  norm_integral_le_of_norm_le hg.norm (Eventually.of_forall fun x => by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hk1 x z))
end GlobalTheory.CompanionTheory.EisDens
