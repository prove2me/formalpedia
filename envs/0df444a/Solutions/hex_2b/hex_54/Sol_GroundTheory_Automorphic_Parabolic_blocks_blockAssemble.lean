-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.blocks_blockAssemble
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:15:19.176091+00:00
-- url     : https://prove2.me/submissions/acad7112-bec5-49b0-a8ec-04ebf4b70c76

import Mathlib
import Definitions.hex_39.hex_28.Def_GroundTheory_AutomorphicForms_AdmissibleInduction
import Definitions.hex_b8.hex_1e.Def_GroundTheory_AutomorphicForms_Cartan
import Definitions.hex_67.hex_a9.Def_GroundTheory_AutomorphicForms_LeviCartan
import Theorems.hex_07.hex_63.Thm_GroundTheory_Automorphic_Parabolic_blockAssemble_apply_of_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel
variable {n : ℕ} {α : Type*} [LinearOrder α] (β : Fin n → α)
variable (R : Type*) [CommRing R]
variable {β R}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (X : ∀ a : Set.range β, Matrix (Fiber β a) (Fiber β a) R) :
    blocks β R (blockAssemble β R X) = X := by
  funext a
  ext i j
  exact blockAssemble_apply_of_eq X i.2 j.2
end GroundTheory.Automorphic.Parabolic
