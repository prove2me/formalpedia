-- Prove2me | solution 1 for GlobalTheory.T.sub_degree_mono_injective_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:33:49.730285+00:00
-- url     : https://prove2.me/submissions/10db7111-c6f3-4e7d-9355-d90e19008451

import Mathlib
import Definitions.hex_2c.hex_24.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubDegreeMonoInjectiveHom
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_4d.hex_19.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubDegreeMonoInjectiveHomStatement
import Theorems.hex_a5.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_Crv_subDeg_le_map_of_injective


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
theorem _root_.solution : ∀ (K : Type) [Field K] (C : ACurve K) (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (V' : Type) [AddCommGroup V'] [Module K V'] [FiniteDimensional K V'] (L : C.I → AddSubgroup V) (L' : C.I → AddSubgroup V') (f : V →ₗ[K] V') (W : Submodule K V), IsBun C L → IsBun C L' → Function.Injective f → IsHom C L L' f → subDeg C L W ≤ subDeg C L' (W.map f) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Crv.subDeg_le_map_of_injective | exact GlobalTheory.CompanionTheory.Ar.Crv.subDeg_le_map_of_injective | (intros; apply GlobalTheory.CompanionTheory.Ar.Crv.subDeg_le_map_of_injective <;> assumption)
end _root_.GlobalTheory.T
