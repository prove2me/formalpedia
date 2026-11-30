-- Prove2me | Definitions.hex_ac.hex_b6.Def_PricingWithTips3DM_d15c8b07cc17e00da1953b67
-- name    : PricingWithTips3DM_d15c8b07cc17e00da1953b67
-- status  : Definition
-- author  : @qmaai2907271020
-- created : 2026-10-22T20:38:11.423286+00:00
-- url     : https://prove2.me/theorems/acb60318-fdbc-4ba5-8fa1-b4136a6a44d7
-- title:
--   PricingWithTips 3DM dependency: CLRSLean.Chapter_34.Section_34_5_NP_Complete_Problems.VertexCover.ComplementMachine.NonedgeFilter.Selector.Runtime
-- statement:
--   A private, kernel-checked dependency module used by the formal NP-hardness proof for three-dimensional matching and Theorems 4.1 and 4.2 of arXiv:2507.10872.
-- source:
--   https://github.com/tanktechnology/CLRS-Lean

import Definitions.hex_51.hex_ea.Def_PricingWithTips3DM_048074518e2d97cbf6f67793
import Definitions.hex_e3.hex_3e.Def_PricingWithTips3DM_b8c03f33e84411dcd1343113
import Definitions.hex_23.hex_d5.Def_PricingWithTips3DM_4901b5edb9039a7b71dab674
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false

/-!
# VERTEX-COVER complement machine: selector runtime
-/

noncomputable section

open Computability StateTransition

namespace CLRS.Chapter34.Turing.VertexCover.ComplementMachine.NonedgeFilter.Selector

open PolyBuilder
open _root_.Turing

private theorem selectSteps_le (bit : Bool) (edge : Nat × Nat) :
    selectSteps bit edge ≤ 1 + 2 * (encodeCliqueEdge edge).length := by
  cases bit <;> simp [selectSteps]

private theorem iterationsSteps_le (edges : List (Nat × Nat))
    (bits : List Bool) (hlength : edges.length = bits.length) :
    iterationsSteps edges bits ≤
      2 * (edges.flatMap encodeCliqueEdge).length +
        2 * bits.length + 2 := by
  induction edges generalizing bits with
  | nil =>
      cases bits with
      | nil => simp [iterationsSteps]
      | cons bit bits => simp at hlength
  | cons edge edges ih =>
      cases bits with
      | nil => simp at hlength
      | cons bit bits =>
          have htail : edges.length = bits.length := by
            simpa using hlength
          have hselect := selectSteps_le bit edge
          have hrest := ih bits htail
          simp only [iterationsSteps, List.flatMap_cons, List.length_append,
            List.length_cons]
          omega

/-- The exact selector execution is bounded by a fixed linear polynomial in
the paired input length. -/
theorem selectorSteps_le (edges : List (Nat × Nat)) (bits : List Bool)
    (hlength : edges.length = bits.length) :
    selectorSteps edges bits ≤ 4 * (inputEncoding (edges, bits)).length + 4 := by
  have hiterations := iterationsSteps_le edges bits hlength
  simp only [selectorSteps]
  have hinput : (inputEncoding (edges, bits)).length =
      (edges.flatMap encodeCliqueEdge).length + bits.length + 1 := by
    simp [inputEncoding, pairEncoding, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm]
  rw [hinput]
  omega

/-- Domain of the reusable selector: one answer for every candidate. -/
def AlignedInput :=
  { pair : List (Nat × Nat) × List Bool // pair.1.length = pair.2.length }

def alignedInputEncoding (input : AlignedInput) :
    List (Option CliqueSym) :=
  inputEncoding input.1

def alignedSelectedEdges (input : AlignedInput) : List (Nat × Nat) :=
  selectedEdges input.1.1 input.1.2

def alignedSelectedStream (input : AlignedInput) : List CliqueSym :=
  selectedStream input.1.1 input.1.2

def alignedSelectedReverseStream (input : AlignedInput) : List CliqueSym :=
  selectedReverseStream input.1.1 input.1.2

def outputs_in_time (input : AlignedInput) :
    TM2OutputsInTime (compile program) (alignedInputEncoding input)
      (some (alignedSelectedReverseStream input))
      (4 * (alignedInputEncoding input).length + 4) := by
  rcases input with ⟨⟨edges, bits⟩, hlength⟩
  have builderRun := run edges bits hlength
  have compiledRun := compile_evalsToInTime program builderRun
  change EvalsToInTime (compile program).step
      (initList (compile program) (inputEncoding (edges, bits)))
      (some (haltList (compile program) (selectedReverseStream edges bits)))
      (4 * (inputEncoding (edges, bits)).length + 4)
  refine ⟨⟨compiledRun.steps, ?_⟩, compiledRun.steps_le_m.trans
    (selectorSteps_le edges bits hlength)⟩
  convert compiledRun.evals_in_steps using 1
  all_goals simp only [encodeCfg_initialCfg, encodeCfg_haltCfg]

noncomputable def revComputableInPolyTime :
    TM2ComputableInPolyTime alignedInputEncoding id
      alignedSelectedReverseStream where
  tm := compile program
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 4 * Polynomial.X + 4
  outputsFun := fun input => by
    have output := outputs_in_time input
    convert output using 1 <;>
      simp [Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_ofNat]
    all_goals
      change List.map id _ = _
      exact List.map_id _

/-- A fixed polynomial-time TM2 emits the selected records in forward order. -/
noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime alignedInputEncoding id alignedSelectedStream := by
  let composed := TM2Comp.TM2ComputableInPolyTime.comp_scratch
    revComputableInPolyTime (reverse_computableInPolyTime (Γ := CliqueSym))
  let machine := Classical.choice composed
  exact
    { tm := machine.tm
      inputAlphabet := machine.inputAlphabet
      outputAlphabet := machine.outputAlphabet
      time := machine.time
      outputsFun := fun input => by
        have output := machine.outputsFun input
        simpa [Function.comp_def, alignedSelectedReverseStream,
          alignedSelectedStream, selectedReverseStream] using output }

end CLRS.Chapter34.Turing.VertexCover.ComplementMachine.NonedgeFilter.Selector


