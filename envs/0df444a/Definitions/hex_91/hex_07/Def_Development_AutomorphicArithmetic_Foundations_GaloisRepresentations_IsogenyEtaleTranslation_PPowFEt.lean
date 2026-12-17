-- Prove2me | Definitions.hex_91.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IsogenyEtaleTranslation_PPowFEt
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IsogenyEtaleTranslation_PPowFEt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:45:38.551822+00:00
-- url     : https://prove2.me/theorems/9107ebf8-5026-5640-81ed-5c54e388a769
-- title:
--   PPow FEt
-- statement:
--   Definitions and structural lemmas for PPow FEt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IsogenyEtaleTranslation/PPowFEt.lean

import Mathlib
import Definitions.hex_4f.hex_9e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IsogenyEtaleTranslation_EtCancel
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
namespace UpperTheory.Gal.FixZ
section Coord
variable {C : Type*} [Category C] {A : C} {k : ℕ} [HasProduct (fun _ : Fin k => A)]
noncomputable def coordMap (j : Fin k) (φ : A ⟶ A) :
    (∏ᶜ fun _ : Fin k => A) ⟶ ∏ᶜ fun _ : Fin k => A :=
  Pi.lift fun i => if i = j then Pi.π (fun _ : Fin k => A) j ≫ φ else Pi.π (fun _ : Fin k => A) i
end Coord
end UpperTheory.Gal.FixZ


