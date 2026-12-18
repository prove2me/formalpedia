-- Prove2me | Definitions.hex_64.hex_9f.Def_ComposedInstrumentToy
-- name    : ComposedInstrumentToy
-- status  : Definition
-- author  : @zangetsu
-- created : 2026-12-18T01:22:47.858425+00:00
-- url     : https://prove2.me/theorems/649ff46f-c28b-5af9-ab27-3da79fecc0f8
-- title:
--   Subsample masks and the learner property
-- statement:
--   The eight honest subsample masks over the finite domain, the property $Q$ (the learner achieves the class optimum on a subsample), the exhibited violating subsample, and the non-producing verifier interface. Toy-grade definitions for the composed instrument receipt.
-- source:
--   PvNP-Lean (LeanReceipts project), lean/ComposedInstrumentToy.lean whole file, https://github.com/IsaiahN/PvNP-Lean/blob/cc093e1acdc0346a92866878f49a9414ba345157/lean/ComposedInstrumentToy.lean; programme record Run 1553; summary paper v11, doi:10.5281/zenodo.25345243

-- Generated from ComposedInstrumentToy.lean by skeleton subtraction: Node and Inline theorem spans
-- deleted; Def-material and def-embedded declarations kept verbatim (namespace kept).
-- Project imports rewritten to Def bundles; Mathlib imports are the union over the closure.
import Mathlib.Tactic
import Definitions.hex_69.hex_c5.Def_UniversalToy
import Definitions.hex_d1.hex_42.Def_ExtrapolationToy

/-!
# ComposedInstrumentToy — the mint-leg's kernel receipt: a COMPOSED toy instrument

ROOM AH (the mint-leg's receipt). This file composes THREE banked shapes into
ONE finite-model instrument, carrying each member's axiom grade forward (never
averaged, Fig 13 :36-39):

  1. UNIVERSAL PROPERTY OVER A FINITE CLASS — UniversalToy's uniform forall-lambda
     over the 8 oracles of the Flattening toy. The banked object
     `UniversalToy.universalProof : ∀ O : Q3 → Bool, Fall O` is carried forward
     unchanged, and its 8 oracles are reused to index an 8-element class of
     sample masks (the objects of Q).
  2. NON-PRODUCING VERIFIER — the checker that validates a supplied proof object
     but has NO operation that authors one (UniversalToy's verifier seat).
  3. CONCRETE VIOLATING WITNESS — ExtrapolationToy's generalization gap at the
     specific point: at the x = 6-only subsample the learner's true error is 4,
     strictly above the class optimum 2.

CONCRETELY, the four required deliverables:
  - a property `Q` over a finite class of objects (here: subsample masks):
    `Q S := trueErr toyTarget (uniLearner toyTarget S) ≤ 2` — "the universal
    learner achieves the class optimum";
  - a UNIVERSAL proof of Q for every member of the class
    (`qUniversal : ∀ i : Fin 8, Q (honestMask i)`), by ONE `decide` on the
    forall statement (Run 1478 / ExtrapolationToy lesson);
  - a FIXED object `witnessS` (subsample on x = 6 only) whose behavior VIOLATES
    Q (`qViolated : ¬ Q witnessS`), checked concretely by `decide` and matched to
    the banked `ExtrapolationToy.partial_slack_real`;
  - a VERIFIER that checks the violation WITHOUT producing the universal proof:
    `verifierCheckUniversal` only APPLIES a supplied object (no constructor),
    and `verifierCheckViolation` checks the witness by direct computation.

THE COMPOSITION (one instrument, three inherited seats):
  `composedInstrument` packages the universal universal (slot (ii) shape), the
  violation (slot (iii) shape) and the non-producing verifier (slot (viii)
  shape) into one theorem, with the witness proved OUTSIDE the finite class.

GRADE: TOY / finite model only. This certifies the SHAPE of the mint-leg at the
toy grade. It is NOT the general-grade slot (ii) universal proof (R3 stays
OWED), NOT a P = NP / P != NP claim, and NOT a circuit lower bound. The kernel
is the arbiter.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000
set_option linter.defProp false

namespace ComposedInstrumentToy

open UniversalToy
open ExtrapolationToy

/-! ### 0. The banked pieces, carried forward unchanged -/



/-- The 8 oracles, enumerated at the constructive index type `Fin 8`; this is
the exact class UniversalToy quantified over, now usable as a finite index. -/
def oracleVec : Fin 8 → (Q3 → Bool) :=
  ![O000, O001, O010, O011, O100, O101, O110, O111]

/-- The finite class of OBJECTS: subsample masks over the domain `Fin 7`, one
per oracle. Position 0 is always revealed; positions 1, 2, 4 carry the oracle's
three bits; positions 3, 5, 6 are always revealed. Every such mask reveals
points 0 and 6, which forces the learner to a genuinely optimal machine. -/
def honestMask (i : Fin 8) : Fin 7 → Bool :=
  let O := oracleVec i
  ![true, O 1, O 2, true, O 0, true, true]

/-! ### 1. The property Q over the finite class of objects -/

/-- **THE PROPERTY Q.** A property of a subsample mask: the universal learner,
using that mask, achieves the class optimum (true error ≤ 2) on `toyTarget`.
Q is stated WITHOUT naming the finite class or the enumeration — the
"statable without naming the class" slot of SHAPE(Q, f). -/
@[reducible] def Q (S : Fin 7 → Bool) : Prop :=
  trueErr toyTarget (uniLearner toyTarget S) ≤ 2

/-! ### 2. THE UNIVERSAL PROOF: Q for every member of the finite class -/



/-! ### 3. THE FIXED VIOLATING OBJECT -/

/-- **THE VIOLATING WITNESS.** ExtrapolationToy's x = 6-only subsample — a
fixed object. Its behavior violates Q: the learner picks machine 0 with true
error 4 > 2. This is the concrete generalization gap at a specific point. -/
def violatingObject : Fin 7 → Bool := witnessS







/-! ### 4. THE NON-PRODUCING VERIFIER -/







/-! ### 5. THE COMPOSED INSTRUMENT (capstone) -/





/-! ### THE AXIOM AUDIT (every new declaration audited at the file's bottom) -/



end ComposedInstrumentToy


