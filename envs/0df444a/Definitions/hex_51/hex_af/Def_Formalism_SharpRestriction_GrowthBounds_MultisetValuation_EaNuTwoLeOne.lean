-- Prove2me | Definitions.hex_51.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaNuTwoLeOne
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaNuTwoLeOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T08:01:19.561628+00:00
-- url     : https://prove2.me/theorems/51afbaa6-fe78-4736-9e5c-a89242ec260a
-- title:
--   Ea Nu Two Le One
-- statement:
--   Definitions and structural lemmas for Ea Nu Two Le One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaNuTwoLeOne.lean

import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
section Shape
variable {n' k1 : ℕ} {p t m c r : ℕ} {TT : Finset (Fin n')} {a b : Fin n' → ℤ}
  {lam0 : Fin n' → Fin (k1 + 1) → ℤ} {w : ℕ → Fin n' → ℤ}
def ea_colH (t : ℕ) (lam0 : Fin n' → Fin (k1 + 1) → ℤ) (w : ℕ → Fin n' → ℤ) (J : ℕ) (s : Fin n') (c : ℕ) : ℕ :=
  ((Icc 1 (NN k1 t J)).filter fun i => (c : ℤ) < nu t lam0 w J s i).card
end Shape
end Formalism.MainNotions.FormalGroupSystem.Pf


