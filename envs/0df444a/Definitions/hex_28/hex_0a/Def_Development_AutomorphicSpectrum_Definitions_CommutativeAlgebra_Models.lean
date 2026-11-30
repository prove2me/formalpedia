-- Prove2me | Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
-- name    : Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:52:17.746083+00:00
-- url     : https://prove2.me/theorems/280a7d96-d7ba-5ce6-a315-bbb4a9f40d23
-- title:
--   Models
-- statement:
--   Definitions and structural lemmas for Models, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/Models.lean

import Mathlib
import Definitions.hex_ba.hex_7b.Def_GroundTheory_PAdicHodge_FiniteFlat
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.CompanionTheory.Ar.BT
open GroundTheory.PAdicHodge
variable {R : Type} [CommRing R] {T : Type} [CommGroup T]
noncomputable def secPt (G : FiniteFlatGroupScheme.{0, 0} R) {A : Subalgebra R (T → R)} (e : G.H ≃ₐ[R] A) (t : T) :
    G.Points R :=
  WithConv.toConv ((evalAt A t).comp e.toAlgHom)
def Models (G : FiniteFlatGroupScheme.{0, 0} R) (A : Subalgebra R (T → R)) (e : G.H ≃ₐ[R] A) : Prop :=
  ∀ s t, secPt G e (s * t) = secPt G e s * secPt G e t
end GlobalTheory.CompanionTheory.Ar.BT


