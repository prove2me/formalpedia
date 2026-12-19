-- Prove2me | Definitions.hex_80.hex_38.Def_LinearSAT_Search
-- name    : LinearSAT_Search
-- status  : Definition
-- author  : @kaoru123XD
-- created : 2026-12-19T01:01:33.529968+00:00
-- url     : https://prove2.me/theorems/8038d123-8122-50ac-b74d-37d31749805f
-- title:
--   Formula syntax, consistent certificates and variable polarities
-- statement:
--   A bit string is well formed if it equals the entire prefix encoding $E(f)$ of a formula. Form the pair $P(x,y)=1^{|x|}0xy$. Let $Y(f,v)$ list the assigned values at all variable leaves in left-to-right order, retaining repeats and skipping constants. The certificate language is
--
--   $$
--   \mathrm{Check}=\{P(E(f),Y(f,v))\mid f(v)=1\}.
--   $$
--
--   A variable is positive at an occurrence with an even number of negations above it and negative at an occurrence with an odd number. Let $P_f,N_f$ collect the respective indices. The mixed set is $U(f)=P_f\cap N_f$. The preferred assignment agrees with $v$ on $U(f)$, sets positive-only names to true and sets every other name to false.
--
--   These definitions distinguish checking one supplied sequence of bits from deciding whether any consistent sequence exists. They also give a search parameter on every formula.
-- source:
--   Mission-specific pairing, certificate order and occurrence convention. TCS500 Atlas, Group A, Computation.lean, AtlasA.pack, pair, codeNat, Class, P, NP, FP, Reduction and CompleteNP. https://prove2.me/theorems/59d04fc9-8a36-5937-a660-4117fc7edd1d J. Avigad, M. J. H. Heule and W. Nawrocki, Logic and Mechanized Reasoning, CMU course notes, ch. 6. https://avigad.github.io/lamr/decision_procedures_for_propositional_logic.html#unit-propagation-and-the-pure-literal-rule (§6.2). This formulation lifts the pure literal rule to arbitrary formulas by negation parity.

import Definitions.hex_c3.hex_49.Def_LinearSAT_Core

namespace LinearSAT
open AtlasA AtlasA.RAM

def WellFormed : Lang := fun x =>
  ∃ f : BF, f.enc = x

def Check : Lang := fun z =>
  ∃ (f : BF) (v : Nat → Bool), pair f.enc (f.vars.map v) = z ∧ f.val v = true

def namesWithSign : BF → Bool → Finset Nat
  | .var i, sign => if sign then {i} else ∅
  | .const _, _ => ∅
  | .neg f, sign => namesWithSign f (!sign)
  | .both f g, sign | .either f g, sign => namesWithSign f sign ∪ namesWithSign g sign

def mixed (f : BF) : Finset Nat :=
  namesWithSign f true ∩ namesWithSign f false

def preferred (f : BF) (v : Nat → Bool) (i : Nat) : Bool :=
  if i ∈ mixed f then v i else decide (i ∈ namesWithSign f true)

end LinearSAT


