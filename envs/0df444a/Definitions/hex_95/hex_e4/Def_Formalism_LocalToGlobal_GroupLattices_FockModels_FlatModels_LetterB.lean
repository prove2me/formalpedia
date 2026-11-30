-- Prove2me | Definitions.hex_95.hex_e4.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LetterB
-- name    : Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LetterB
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T08:56:35.112213+00:00
-- url     : https://prove2.me/theorems/95e4b735-e2c6-42c7-9c4d-9f7254719ebc
-- title:
--   Letter B
-- statement:
--   Definitions and structural lemmas for Letter B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/LetterB.lean

import Definitions.hex_73.hex_90.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_Letter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
def Hd (R : Type) [CommRing R] (k d : ℕ) : Submodule R (MvPolynomial (Fin k) R) :=
  restrictSupport R {μ | ∑ c, μ c = d}
def nuL (m d : ℕ) (vec : Bool) : Fin (m + 1) → ℕ :=
  fun t => if vec then (if t = 0 then d else 0) else (if t = Fin.last m then 0 else d)
def s0 (m : ℕ) (vec : Bool) : ℕ := if vec then 1 else m
end Formalism.L2.G.Model


