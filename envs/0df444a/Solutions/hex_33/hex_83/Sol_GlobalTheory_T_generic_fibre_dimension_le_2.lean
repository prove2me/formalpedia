-- Prove2me | solution 2 for GlobalTheory.T.generic_fibre_dimension_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T19:46:12.272997+00:00
-- url     : https://prove2.me/submissions/beff6db3-6663-4544-b024-f501cb31c565

import Mathlib
import Definitions.hex_c3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibreDimensionLe
import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_bb.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqMultiDiff
import Definitions.hex_22.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibreDimensionLeStatement
import Theorems.hex_8d.hex_51.Thm_GlobalTheory_GenFibreDim_topologicalKrullDim_genericFibre_le
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.FibreProj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B Y : Scheme.{0}) [IsIntegral B] (d e : ℕ), topologicalKrullDim B = (d : ℕ) → topologicalKrullDim Y ≤ (d + e : ℕ) → ∀ (f : Y ⟶ B) [UniversallyClosed f] (G : Scheme.{0}) (j : G ⟶ Y) (s : G ⟶ Sp B.functionField), IsPullback j s f (B.fromSpecStalk (genericPoint B)) → topologicalKrullDim G ≤ (e : ℕ) := by
  first | exact @GlobalTheory.GenFibreDim.topologicalKrullDim_genericFibre_le | exact GlobalTheory.GenFibreDim.topologicalKrullDim_genericFibre_le | (intros; apply GlobalTheory.GenFibreDim.topologicalKrullDim_genericFibre_le <;> assumption)
end _root_.GlobalTheory.T
