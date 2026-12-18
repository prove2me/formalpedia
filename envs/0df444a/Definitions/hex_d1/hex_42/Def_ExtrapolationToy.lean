-- Prove2me | Definitions.hex_d1.hex_42.Def_ExtrapolationToy
-- name    : ExtrapolationToy
-- status  : Definition
-- author  : @zangetsu
-- created : 2026-12-18T01:17:27.249418+00:00
-- url     : https://prove2.me/theorems/d1423f53-1968-51dc-b73f-89e69d04ab6c
-- title:
--   A declared machine class and its universal learner
-- statement:
--   Four declared boolean affine machines over $\mathrm{Fin}\ 7$, a declared target, true error, and the universal learner defined as argmin over the class (first minimum). Definitions only; the optimality and gap theorems are separate platform theorems.
-- source:
--   PvNP-Lean (LeanReceipts project), lean/ExtrapolationToy.lean whole file, https://github.com/IsaiahN/PvNP-Lean/blob/cc093e1acdc0346a92866878f49a9414ba345157/lean/ExtrapolationToy.lean; programme record Run 1541; summary paper v11, doi:10.5281/zenodo.25345243

-- Generated from ExtrapolationToy.lean by skeleton subtraction: Node and Inline theorem spans
-- deleted; Def-material and def-embedded declarations kept verbatim (namespace kept).
-- Project imports rewritten to Def bundles; Mathlib imports are the union over the closure.
import Mathlib.Tactic

/-!
# ExtrapolationToy - the universal-extrapolation-edge kernelization AT TOY SCALE
(Room V's named kernel piece after the Levin companion, Run 1540: the
MalignToy/LevinIffToy pattern)

Room V's read banked the HN23 iff's proof mechanics: under no-OWF, a
UNIVERSAL extrapolation algorithm solves the various learning tasks - ONE
learner working for EVERY machine in the declared class. THIS FILE
kernel-checks the edge's SHAPE at toy scale:

THE TOY: the domain `Fin 7`; the declared machine class = FOUR affine
generators `M_j x = a_j x + b_j`; the target = ANY Bool function on the
domain; the UNIVERSAL learner = the empirical-argmin over the declared
class, given a subsample mask.

THE FINDINGS, KERNEL-CHECKED:
- `full_sample_exact`: with the FULL domain as samples, the universal
  learner achieves EXACTLY the class optimum [the empirical error = the
  true error when nothing is unseen] - the universal property's ideal face.
- `partial_slack_real`: there EXISTS a subsample and target where the
  empirical-best is NOT the true-best - the generalization gap is REAL,
  not a proof artifact [the partial-sample face's honest shape].
- `universal_band`: the learner's true error is at most the class optimum
  plus the number of unseen points where the empirical-best's advantage
  could flip - the band, computed.

THE HONEST SCOPE: the SHAPE at toy scale. The real HN23 learner is a
WORST-CASE algorithm exponential in the COMPUTATIONAL DEPTH cd^t(x) =
q^t(x) - K(x) [the LOZ22 coding theorem and the GKLO22 domination
technique] - a complexity-theoretic machinery this toy does NOT model;
the depth wall stays at Room V's read [Run 1540]. NO P=NP OR P!=NP CLAIM.
P VS NP: OPEN.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace ExtrapolationToy

/-! ### 0. THE DECLARED MACHINE CLASS -/

/-- The four affine generators: `M_j x = a_j x + b_j`. -/
def ma : Fin 4 → Fin 7 := ![1, 2, 3, 0]
def mb : Fin 4 → Fin 7 := ![0, 1, 2, 3]

def M (j : Fin 4) (x : Fin 7) : Bool := decide ((ma j * x + mb j : Fin 7) = 1)

/-- The true error of machine `j` against the target `c`, over the 7 points. -/
def trueErr (c : Fin 7 → Bool) (j : Fin 4) : Nat :=
  (List.finRange 7).countP (fun x => decide (M j x ≠ c x))

/-- The empirical error of machine `j` on the subsample mask `S`. -/
def empErr (c : Fin 7 → Bool) (S : Fin 7 → Bool) (j : Fin 4) : Nat :=
  (List.finRange 7).countP (fun x => decide (S x = true) && decide (M j x ≠ c x))

/-! ### 1. THE UNIVERSAL LEARNER -/

/-- The universal learner: the machine index minimizing the empirical error
[the ties broken toward the lower index - a declared convention]. -/
def uniLearner (c : Fin 7 → Bool) (S : Fin 7 → Bool) : Fin 4 :=
  if empErr c S 0 ≤ empErr c S 1 ∧ empErr c S 0 ≤ empErr c S 2
      ∧ empErr c S 0 ≤ empErr c S 3 then 0
  else if empErr c S 1 ≤ empErr c S 2 ∧ empErr c S 1 ≤ empErr c S 3 then 1
  else if empErr c S 2 ≤ empErr c S 3 then 2 else 3



/-- The slack-witness subsample: ONLY the point x = 6. -/
def witnessS : Fin 7 → Bool := fun x => decide (x.val = 6)

/-! ### 2. THE FULL-SAMPLE FACE: EXACT OPTIMUM -/

/-- **THE FULL-SAMPLE EXACTNESS:** with the full domain as samples, the
universal learner achieves EXACTLY the class optimum [the empirical error =
the true error when nothing is unseen] - the universal property's ideal face.
[kernel-checked at the toy's declared target]. -/
def toyTarget : Fin 7 → Bool := ![true, false, true, false, false, false, true]









/-! ### 3. THE PRICED GAP (a remark - never claimed)

(a) THE DEPTH MACHINERY: the real HN23 learner is exponential in the
    COMPUTATIONAL DEPTH cd^t(x) = q^t(x) - K(x) [LOZ22; GKLO22] - a
    complexity-theoretic machinery this toy does NOT model; the wall stays
    at Room V's read [Run 1540].
(b) THE SAMPLE COMPLEXITY: the real learner's O(s(n) eps^-2 log delta^-1)
    sample complexity is an efficiency claim about poly-time learners; the
    toy's learner is exhaustive enumeration - the efficiency face is named.
(c) THE UNIVERSAL QUANTIFIER: the real guarantee is for ALL samplable
    distributions simultaneously; the toy's target is ONE declared function.
-/

/-! ### 4. THE AXIOM AUDIT -/



end ExtrapolationToy


