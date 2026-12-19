-- Prove2me | Definitions.hex_e6.hex_30.Def_CVQC_FourState_006f45d844
-- name    : CVQC_FourState_006f45d844
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T18:44:35.634491+00:00
-- url     : https://prove2.me/theorems/e6300c45-4ac1-544b-9034-fffe3cc5bb8b
-- title:
--   Four Gadget Compact
-- statement:
--   - **Four Gadget Compact.** All original selected leaves live in the computation interval, including selected columns from copies whose earlier vertices were measured.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolFourGadgetCompact](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourGadgetCompact.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourGadgetCompact.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_54.hex_54.Def_CVQC_FourState_435dd06f91
import Definitions.hex_05.hex_e0.Def_CVQC_Protocol_d53fdb115b
import Definitions.hex_37.hex_b0.Def_CVQC_QuantumCircuits_77b0325815



set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeRoundSerializer NativeEvalProgram Steane
open Distillation

noncomputable section

/-- All original selected leaves live in the computation interval,
including selected columns from copies whose earlier vertices were measured. -/
theorem PreparationLeafPlacement.wire_active {kind : PreparationTreeKind} {v base ambient sourceRounds : ℕ}
    {plans : List MBQCCopyPlan} (L : PreparationLeafPlacement kind v base ambient sourceRounds plans)
    (i : Fin L.selected.length) (r : Fin (kind.resourceRows v)) :
    base ≤ (L.wire i r).val ∧ (L.wire i r).val < base+mbqcPlanVertices plans := by
  let p := (mbqcVerifierCopies 0 0 sourceRounds plans)[L.copyIndex i]
  have hFit := (L.fits L.selected[i] (List.getElem_mem i.isLt)).choose_spec
  have hLocal := preparationResourceWire_interval kind v base p hFit.1 hFit.2 r
  have hBound := (mbqcVerifierCopies_bounded sourceRounds plans p (List.getElem_mem (L.copyIndex i).isLt)).1
  change base+p.layout.firstVertex ≤ (L.wire i r).val ∧
    (L.wire i r).val < base+p.layout.firstVertex+p.layout.columns*p.layout.rows at hLocal
  omega

/-- Restrict an existing placement to its allocated interval. -/
def compactWireInterval {α : Type} {base n m : ℕ} (_fit : base+n ≤ m) (p : α ↪ Fin m)
    (hRange : ∀ a, base ≤ (p a).val ∧ (p a).val < base+n) : α ↪ Fin n where
  toFun a := ⟨(p a).val-base,by have h := hRange a; omega⟩
  inj' a b h := by
    apply p.injective
    apply Fin.ext
    have hEq := congrArg Fin.val h
    change (p a).val-base = (p b).val-base at hEq
    have ha := (hRange a).1
    have hb := (hRange b).1
    omega

theorem compactWireInterval_trans {α : Type} {base n m : ℕ} (fit : base+n ≤ m) (p : α ↪ Fin m)
    (hRange : ∀ a, base ≤ (p a).val ∧ (p a).val < base+n) :
    (compactWireInterval fit p hRange).trans (wireOffset base fit) = p := by
  apply Function.Embedding.ext
  intro a
  apply Fin.ext
  change base+((p a).val-base) = (p a).val
  have h := (hRange a).1
  omega

private theorem embedCircuit_comp {a b c : ℕ} (p : Fin a ↪ Fin b) (e : Fin b ↪ Fin c) (u : Layered a) :
    embedCircuit e (embedCircuit p u) = embedCircuit (p.trans e) u := by
  simp only [embedCircuit,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro layer _
  apply List.map_congr_left
  intro instr _
  cases instr <;> rfl

private theorem embedTemplateCircuits {n m : ℕ} (e : Fin n ↪ Fin m) (jobs : List (CircuitTemplate n)) :
    embedCircuit e (singletonLayers (jobs.map CircuitTemplate.instantiated).flatten) =
      singletonLayers (jobs.map (fun j => embedCircuit (j.wires.trans e) j.source)).flatten := by
  have hFlat (circs : List (Layered n)) :
      circs.flatten.flatten.map (Steane.embedInstr e) = (circs.map (embedCircuit e)).flatten.flatten := by
    simp only [List.map_flatten]
    rfl
  calc
    _ = (((jobs.map CircuitTemplate.instantiated).flatten.flatten.map (Steane.embedInstr e)).map fun i => [i]) := by
      simp only [embedCircuit,singletonLayers,List.map_map,Function.comp_def,List.map_cons,List.map_nil]
    _ = _ := by
      rw [hFlat]
      simp only [singletonLayers,List.map_map,Function.comp_def,CircuitTemplate.instantiated,embedCircuit_comp]

private theorem distillationEval_embed {depth width n m : ℕ} (e : Fin n ↪ Fin m) (node : FourTreeNode depth)
    (pattern : Fin width → Bool) (leaves : Fin (4^depth) × Fin width ↪ Fin n) :
    node.evalCircuit pattern (leaves.trans e) = fullEval (embedCircuit e (node.evalCircuit pattern leaves).circ)
      ((node.evalCircuit pattern leaves).outW.map e) := by
  change EvalCircuit.mk m (nativeDistillationRound pattern (node.placement (leaves.trans e))).circ
    (nativeDistillationRound pattern (node.placement (leaves.trans e))).outW = _
  have hNode : node.placement (leaves.trans e) = (node.placement leaves).trans e := rfl
  rw [hNode]
  let place := node.placement leaves
  change EvalCircuit.mk m (nativeDistillationRound pattern (place.trans e)).circ
    (nativeDistillationRound pattern (place.trans e)).outW = _
  congr 1
  · change singletonLayers (((nativeDistillationJobs pattern (place.trans e)).map CircuitTemplate.instantiated).flatten) =
      embedCircuit e (singletonLayers ((nativeDistillationJobs pattern place).map CircuitTemplate.instantiated).flatten)
    rw [embedTemplateCircuits]
    simp only [nativeDistillationJobs,List.map_append,List.map_ofFn,Function.comp_def,CircuitTemplate.instantiated]
    rfl
  · change List.ofFn (fourCopyReadout (place.trans e)) = (List.ofFn (fourCopyReadout place)).map e
    rw [List.map_ofFn]
    rfl

/-- The original four-ary node on the original selected copies acts on
the allocated active computation interval. -/
theorem fourGadgetNodeEval_compact {kind : PreparationTreeKind} {v depth base ambient sourceRounds : ℕ}
    {plans : List MBQCCopyPlan} (L : PreparationLeafPlacement kind v base ambient sourceRounds plans)
    (fit : base+mbqcPlanVertices plans ≤ ambient) (hLeaves : L.selected.length = 4^depth) (node : FourTreeNode depth)
    (pattern : Fin (kind.resourceRows v) → Bool) :
    ∃ small : Fin (4^depth) × Fin (kind.resourceRows v) ↪ Fin (mbqcPlanVertices plans),
      let E := node.evalCircuit pattern small
      node.evalCircuit pattern (L.fourPlacement hLeaves) = fullEval (embedCircuit (wireOffset base fit) E.circ)
        (E.outW.map (wireOffset base fit)) := by
  let p := L.fourPlacement hLeaves
  have hp (a : Fin (4^depth) × Fin (kind.resourceRows v)) :
      base ≤ (p a).val ∧ (p a).val < base+mbqcPlanVertices plans := L.wire_active _ _
  let small := compactWireInterval fit p hp
  refine ⟨small,?_⟩
  exact (congrArg (node.evalCircuit pattern) (compactWireInterval_trans fit p hp).symm).trans
    (distillationEval_embed (wireOffset base fit) node pattern small)

/-- The CNOT gadget decoration uses the same active chart as the selected
first leaf and its original zero-length unpadded readout. -/
theorem gadgetTerminalEval_compact {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
    (L : PreparationLeafPlacement .cnotPair v base ambient sourceRounds plans)
    (fit : base+mbqcPlanVertices plans ≤ ambient) (hFirst : 0 < L.selected.length) :
    ∃ small : Fin (PreparationTreeKind.cnotPair.resourceRows v) ↪ Fin (mbqcPlanVertices plans),
      let E := gadgetTerminalEval v small
      gadgetTerminalEval v (gadgetTerminalFirstLeaf L hFirst) = fullEval (embedCircuit (wireOffset base fit) E.circ)
        (E.outW.map (wireOffset base fit)) := by
  let p := gadgetTerminalFirstLeaf L hFirst
  have hp (a : Fin (PreparationTreeKind.cnotPair.resourceRows v)) :
      base ≤ (p a).val ∧ (p a).val < base+mbqcPlanVertices plans := L.wire_active _ _
  let small := compactWireInterval fit p hp
  refine ⟨small,?_⟩
  change gadgetTerminalEval v p = fullEval (embedCircuit (wireOffset base fit) (gadgetTerminalCircuit v small)) []
  trans gadgetTerminalEval v (small.trans (wireOffset base fit))
  · exact congrArg (gadgetTerminalEval v) (compactWireInterval_trans fit p hp).symm
  change EvalCircuit.mk ambient (gadgetTerminalCircuit v (small.trans (wireOffset base fit))) [] =
    EvalCircuit.mk ambient (embedCircuit (wireOffset base fit) (gadgetTerminalCircuit v small)) []
  rw [gadgetTerminalCircuit_embed]

/-- The compiler emits the same literal four-ary commands, with the
compact circuit carried as part of each accepted command witness. -/
theorem fourDistillationRosterCircuit_compact_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    FourRosterCommandSpec f ∧
    ∀ (v depth bits base ambient sourceRounds gates reports round : ℕ)
      (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
      (_hLen : jobs.length = tapes.length)
      (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
      (_hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)).map
        MBQCVerifierCopy.terminalRounds).sum ≤ keys.length),
      round < (fourPreparationJobIndices jobs).length*distillationRounds depth →
      (∀ k ∈ jobs,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports) →
      let copies := mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)
      let reveals := preparationRosterRevealRows v depth bits π jobs tapes
      let roster := preparationSelectedRosterBank v base jobs reveals copies keys
      ∃ cmd : SharedEvalCommand ambient gates, cmd.circuit.outW.length ≤ reports ∧
        f (tup [preparationJobsCode jobs,unary (4^depth),unary round,unary (7^v),unary ambient,
          unary gates,unary reports,tup roster]) =
            NativeProgramEncoding.evalProgram ambient gates reports cmd.circuit cmd.dataFits ∧
        cmd.PlacedOn (wireOffset base hData) := by
  obtain ⟨f,hf,h⟩ := fourDistillationRosterCommand_polytime
  refine ⟨f,hf,h,?_⟩
  intro v depth bits base ambient sourceRounds gates reports round π jobs tapes keys hLen hData hKeys hRange hCap copies reveals roster
  let a := fourDistillationRoundAddress jobs depth round
  obtain ⟨hJob,hKind,hNode⟩ := fourDistillationRoundAddress_valid jobs depth round hRange
  let j : Fin jobs.length := ⟨a.1,hJob⟩
  let i : Fin (fourTreeNodeOrder depth).length := ⟨a.2,hNode⟩
  let k := jobs[j]
  let L := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys j
  have hk : k ≠ .ccz := by
    change jobs.getD a.1 .ccz ≠ .ccz at hKind
    rw [List.getD_eq_getElem _ _ j.isLt] at hKind
    exact hKind
  have hLeaves : L.selected.length = 4^depth :=
    (preparationRosterLeafPlacement_count v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys j).trans
      (k.realCopies_of_four depth hk)
  obtain ⟨hg,hr⟩ := hCap k (List.getElem_mem j.isLt)
  let node := (fourTreeNodeOrder depth)[i]
  let pattern := k.distillationOrientation v
  let large := node.evalCircuit pattern (L.fourPlacement hLeaves)
  have hLarge := nativeDistillationRound_bounds pattern (node.placement (L.fourPlacement hLeaves))
  let cmd : SharedEvalCommand ambient gates := ⟨large,le_rfl,hLarge.1.trans hg⟩
  obtain ⟨small,hSmall⟩ := fourGadgetNodeEval_compact L hData hLeaves node pattern
  have hSmallGates := (nativeDistillationRound_bounds pattern (node.placement small)).1.trans hg
  have hPlaced : cmd.PlacedOn (wireOffset base hData) := ⟨⟨node.evalCircuit pattern small,le_rfl,hSmallGates⟩,hSmall⟩
  have hAt := h v depth bits base ambient sourceRounds gates reports round π jobs tapes keys hLen hData hKeys j i hRange rfl hg hr
  exact ⟨cmd,hLarge.2.le.trans hr,hAt,hPlaced⟩

end

end QSampVerif


