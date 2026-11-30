-- Prove2me | solution 1 for Scotts.Cohen.ProductHereditaryCategoryObstruction.arithmetic_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-30T05:10:58.628556+00:00
-- url     : https://prove2.me/submissions/85389dbd-e2a8-4547-baf4-71399431e945

import Definitions.hex_a3.hex_ac.Def_definable_saturated_scotts_51

/-!
Ported from Elliot Glazer's Apache-2.0 formalization `definable-saturated`
(commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`) and `erdos501` / `Flypitch4`
(Jesse Han and Floris van Doorn, Lean 4 port by Ian Klatzco, Apache-2.0).
-/

set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
open bSet Lattice Scotts.Forcing BooleanArithmeticTruth ElementaryMapExtraction
open scoped Flypitch

set_option backward.isDefEq.respectTransparency false

theorem solution {I : Type} [Uncountable I] :
    Scotts.Cohen.ProductScottReduction.ArithmeticObstruction I := by
  classical
  intro C f Γ hC _hvalid hsat hf
  obtain ⟨F, hFH, hF, hnull, hcodes⟩ :=
    Scotts.Cohen.ProductHereditaryRealCoding.exists_conull_coding C hC hf hsat
  obtain ⟨A, hAH, hA⟩ :=
    Scotts.Cohen.ProductHereditaryPositionSet.exists_hereditary_position_set C hC hf
  choose c hcH hc hlocal using fun agree n =>
    Scotts.Cohen.ProductHereditaryLocalPrefixBounds.exists_local_prefix_bounds
      C hC hf hsat F A hFH hAH hA hcodes hnull agree n
  exact Scotts.Cohen.ProductHereditaryPrefixCover.obstruction_of_local_bounds
    C hC F hFH c hcH hf hsat hF hc hlocal
