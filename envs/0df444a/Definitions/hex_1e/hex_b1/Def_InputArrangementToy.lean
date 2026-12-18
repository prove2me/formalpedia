-- Prove2me | Definitions.hex_1e.hex_b1.Def_InputArrangementToy
-- name    : InputArrangementToy
-- status  : Definition
-- author  : @zangetsu
-- created : 2026-12-18T01:30:57.229428+00:00
-- url     : https://prove2.me/theorems/1eb1fcb8-31e3-521c-a155-2b55a33c83ff
-- title:
--   Arrangements and the minimum viable structure
-- statement:
--   Target arrangements carrying the input as a real object: honest masks, the checkable-witness predicate, cost, and the violating arrangement. The five minimum-viable-structure conditions (real input, checkable YES witness, no class-internal NO witness, tight attained optimum, real violator outside the class) are theorems over this layer.
-- source:
--   PvNP-Lean (LeanReceipts project), lean/InputArrangementToy.lean whole file, https://github.com/IsaiahN/PvNP-Lean/blob/cc093e1acdc0346a92866878f49a9414ba345157/lean/InputArrangementToy.lean; programme record Run 1557; summary paper v11, doi:10.5281/zenodo.25345243

-- Generated from InputArrangementToy.lean by skeleton subtraction: Node and Inline theorem spans
-- deleted; Def-material and def-embedded declarations kept verbatim (namespace kept).
-- Project imports rewritten to Def bundles; Mathlib imports are the union over the closure.
import Mathlib.Tactic
import Definitions.hex_69.hex_c5.Def_UniversalToy
import Definitions.hex_d1.hex_42.Def_ExtrapolationToy
import Definitions.hex_64.hex_9f.Def_ComposedInstrumentToy

/-!
# InputArrangementToy — the input as a REAL arrangement; the minimum viable structure

ROOM AK follow-up (the user's "turn the artifact into Lean" request, refined through
three turns: "the existence of the input as a real thing, as a real arrangement of
the combined required filters"; and "find the minimum viable structure").

This file does NOT prove the general-grade atom and makes NO P vs NP claim. It:

  1. NAMES THE MINIMUM VIABLE STRUCTURE (Fig 13) — the smallest list of conditions
     under which "YES carries a checkable witness; NO carries nothing inside the
     class" is a REAL arrangement, not a counting artifact. Five conditions MV1-MV5.
  2. INSTANTIATES it with the banked finite model — ExtrapolationToy's toyTarget,
     the four affine machines, and ComposedInstrumentToy's eight honest masks.
  3. PROVES the arrangement is real: the YES witness is exhibited and checked; the
     NO side has no class-internal witness; the violating arrangement lies OUTSIDE
     the universally-certified class.
  4. STATES the collision test as a constraint on ORIGIN, not EXISTENCE (Room AK):
     the substrate forbids where the witness comes from, not that it exists.

FALSIFICATION DISCIPLINE (the user's point): a general-grade atom restricted to a
FAITHFUL finite sub-model must still work, so failure at this minimum, on a model
that carries the proven input-side asymmetry, legitimately excludes the candidate
(modus tollens). Success here certifies only the SHAPE at finite grade — never the
general atom (Fig 9 :60: the witness is the selection, the filter is not).

GRADE: TOY / finite model only. The general lift stays R3 / OWED. No lower bound
against any circuit class is attempted or banked. The kernel is the arbiter.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000
set_option linter.defProp false

namespace InputArrangementToy

open UniversalToy
open ExtrapolationToy
open ComposedInstrumentToy

/-! ### 0. The concrete model (banked pieces, carried forward unchanged) -/

/-- The domain: the 7 points of ExtrapolationToy. -/
abbrev Domain := Fin 7

/-- The input: the banked target function. -/
abbrev Target := Domain → Bool















/-! ### 1. MINIMUM VIABLE STRUCTURE — MV1..MV5, each proved on the concrete model -/











/-- **MV5 — the violating arrangement is REAL and outside the certified class.**
    The x=6-only subsample is a concrete object, violates Q, and is not one of the
    eight honest masks — this is the "constraint on origin, not existence" cut. -/
def noArrangement : Target := witnessS





/-! ### 2. The non-producing verifier (carried) -/





/-! ### 3. CAPSTONE — the minimum viable structure is satisfied by one arrangement -/





/-! ### THE AXIOM AUDIT -/



end InputArrangementToy


