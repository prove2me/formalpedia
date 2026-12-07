-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeviGen.ind_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:20:44.581213+00:00
-- url     : https://prove2.me/submissions/2063d4fc-b6c2-4794-ae4f-e60174078410

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open Formalism.UG (cT)
noncomputable section
open Matrix
open Formalism.UG (cT)
noncomputable section
open Matrix
open Formalism.UG (cT)
noncomputable section
open Matrix
open Formalism.UG (cT)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviGen
variable {A : Type} [CommRing A] {r : ℕ}
namespace GlobalTheory.CompanionTheory.LeviGen
theorem _root_.solution (I : Set (Fin r)) (i : Fin r) [Decidable (i ∈ I)] : (ind I i : A) = if i ∈ I then 1 else 0 := by
  unfold ind; rw [Set.indicator_apply]
end GlobalTheory.CompanionTheory.LeviGen
