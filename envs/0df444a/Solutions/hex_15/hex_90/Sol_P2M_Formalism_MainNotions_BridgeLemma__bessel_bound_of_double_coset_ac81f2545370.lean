-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__bessel_bound_of_double_coset_ac81f2545370
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:13:06.503285+00:00
-- url     : https://prove2.me/submissions/1e86236b-42b7-458a-86a6-eacb61c345ba

import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_82.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselBoundFamilyOfDoubleCoset
import Theorems.hex_04.hex_d4.Thm_P2M_Formalism_MainNotions_BridgeLemma__lowUnitH_exists_07eb27e19d45

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₄
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
namespace Formalism.MainNotions.BridgeLemma₄
theorem _root_.solution (D : D7) (Ch Cg Cq : ℝ) (hDD : DoubleCosetBesselBound D Ch Cg Cq) (hE : ExtSm D Ch Cg Cq) :
    adm22 D Ch Cg Cq := by
  intro L lam0 μ ka b κ H _ _ _ σ μG νq νq' hN hσ hG hq hq'
  obtain ⟨w0, hw0⟩ := lowUnitH_exists hσ
  have h1 := hDD L lam0 μ ka b κ H σ μG νq νq' w0 hN hσ hw0 hG hq hq'
  have h2 := hE L lam0 μ ka b κ H σ μG νq νq' w0 hN hσ hw0 hG hq hq'
  exact ⟨h2.1 h1.1, h2.2 h1.2⟩
end Formalism.MainNotions.BridgeLemma₄
