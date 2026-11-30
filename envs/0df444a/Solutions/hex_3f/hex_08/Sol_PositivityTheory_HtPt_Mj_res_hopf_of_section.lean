-- Prove2me | solution 1 for PositivityTheory.HtPt.Mj.res_hopf_of_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:46:17.887582+00:00
-- url     : https://prove2.me/submissions/4b1126d1-c661-45ef-9be7-082688f4cfdb

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_00.hex_09.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfInd
import Definitions.hex_a3.hex_60.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MjBase
import Theorems.hex_99.hex_7c.Thm_PositivityTheory_HtPt_Mj_res_hopf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT TensorProduct
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mj
variable {R : Type} [CommRing R]
variable {X Y Z : Type}
variable {T H : Type} [CommGroup T] [CommGroup H]
namespace PositivityTheory.HtPt.Mj
theorem _root_.solution {ι : H →* T} (hι : Function.Injective ι) {A : Subalgebra R (T → R)}
    (hA : IsHopfOrder A) (s : (H → R) →ₗ[R] (T → R)) (hs : ∀ f ∈ A, s (fun h => f (ι h)) ∈ A)
    (hs' : ∀ g h, s g (ι h) = g h) : IsHopfOrder (resOrder ι A) := by
  have := hA.projective
  refine res_hopf hι hA (Module.Projective.of_split (M := A)
    (LinearMap.codRestrict (Subalgebra.toSubmodule A) (s ∘ₗ (resOrder ι A).val.toLinearMap) ?_) (resMap ι A) ?_)
  · rintro ⟨_, f, hf, rfl⟩
    exact hs f hf
  · ext g h
    exact hs' g h
end PositivityTheory.HtPt.Mj
