-- Prove2me | Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T03:42:08.747002+00:00
-- url     : https://prove2.me/theorems/a41186ce-c80e-533d-9f22-8ba33a11d914
-- title:
--   Exponent Window Subset Short
-- statement:
--   Definitions and structural lemmas for Exponent Window Subset Short, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExponentWindowSubsetShort.lean

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.WachCoordinates
open Formalism.ExponentWindows (Kind)
def kdOf {n : ℕ} (ty : ZMod n → LT) (i : ZMod n) : Kind :=
  match ty i with
  | LT.thin => Kind.thin
  | LT.up _ => Kind.up
  | LT.down _ => Kind.down
def bbOf {n : ℕ} (ty : ZMod n → LT) (i : ZMod n) : ℕ := (ty i).size
def cutsOf {n j : ℕ} {ty : ZMod n → LT} {cuts : Finset (ZMod n)} {arcLen : ZMod n → ℕ}
    (h : CutsOK n j ty cuts arcLen) : Formalism.ExponentWindows.E.Cuts n where
  cuts := cuts
  ell := arcLen
  nonempty := h.1
  ell_pos := fun c hc => (h.2.2.1 c hc).1
  ell_le := fun c hc => (h.2.2.1 c hc).2.1
  prev_mem := fun c hc => (h.2.2.1 c hc).2.2.1
  no_inner := fun c hc => (h.2.2.1 c hc).2.2.2
end Formalism.MainNotions.WachCoordinates


