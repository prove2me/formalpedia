-- Prove2me | solution 1 for GlobalTheory.T.degree_mono_lattice_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:07:43.515501+00:00
-- url     : https://prove2.me/submissions/44303fe0-0daf-497e-8427-0d3aa50f2ed1

import Mathlib
import Definitions.hex_09.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DegreeMonoLatticeLe
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_87.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DegreeMonoLatticeLeStatement
import Theorems.hex_7a.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_Crv_deg_le_deg_of_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (C : ACurve K) (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (L L' : C.I → AddSubgroup V), IsBun C L → IsBun C L' → (∀ i, L i ≤ L' i) → deg C L ≤ deg C L' := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Crv.deg_le_deg_of_le | exact GlobalTheory.CompanionTheory.Ar.Crv.deg_le_deg_of_le | (intros; apply GlobalTheory.CompanionTheory.Ar.Crv.deg_le_deg_of_le <;> assumption)
end _root_.GlobalTheory.T
