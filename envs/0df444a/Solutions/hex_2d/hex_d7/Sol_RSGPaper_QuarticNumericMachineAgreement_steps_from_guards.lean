-- Prove2me | solution 1 for RSGPaper.QuarticNumericMachineAgreement.steps_from_guards
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T18:02:51.79178+00:00
-- url     : https://prove2.me/submissions/73b3ac13-5acd-4a6c-822e-3d054b595394

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Theorems.hex_58.hex_56.Thm_RSGPaper_QuarticNumericStepScheduleExact_scheduled
import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Definitions.hex_ca.hex_2d.Def_rsg_paper_vig_strip
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.List.NodupEquivFin
import Mathlib
import Definitions.hex_96.hex_67.Def_QuantumMaxCutEnergyEstimationModel
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Logic.Function.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Tactic.LinearCombination
import Definitions.hex_23.hex_69.Def_rsg_paper_eig_bipartite_lift
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Subgroup.Map

section

set_option autoImplicit false

namespace RSGRecognition.FormulaEncoding

def literalWord (literal : Literal) : Word :=
  literal.2 :: frame literal.1.bits

theorem formulaWord_cons (clause : Clause) (rest : Formula) :
    formulaWord (clause :: rest) =
      literalWord (clause 0) ++ literalWord (clause 1) ++
        literalWord (clause 2) ++ formulaWord rest := by
  simp [formulaWord, literalWord, List.ofFn_succ, List.append_assoc]

end RSGRecognition.FormulaEncoding

end

section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace RSGPaper.VIGSATParser

open RSGRecognition
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Polynomial

def toClause (t : Triple) : Clause := ![t.1, t.2.1, t.2.2]
def toFormula (cs : Clauses) : Formula := cs.map toClause

@[simp] theorem toClause_fromClause (c : Clause) : toClause (fromClause c) = c := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem toFormula_fromFormula (F : Formula) : toFormula (fromFormula F) = F := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    change toClause (fromClause c) :: toFormula (fromFormula cs) = c :: cs
    rw [toClause_fromClause, ih]

theorem renderLiteral_eq (l : Literal) :
    renderLiteral l = RSGRecognition.FormulaEncoding.literalWord l := by
  simp [renderLiteral, RSGRecognition.FormulaEncoding.literalWord, RSGRecognition.frame]

theorem renderFormula_eq (cs : Clauses) : renderFormula cs = formulaWord (toFormula cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change renderClause c ++ renderFormula cs = formulaWord (toClause c :: toFormula cs)
    rw [ih, RSGRecognition.FormulaEncoding.formulaWord_cons]
    simp only [renderClause, renderLiteral_eq, List.append_assoc]
    rfl

private theorem readLiteral_append (l : Literal) (tail : RSGRecognition.Word) :
    readLiteral (renderLiteral l ++ tail) = (l, tail) := by
  rcases l with ⟨n, sign⟩
  have numberFrame : (n.bits.map (fun _ => true) ++ false :: n.bits) =
      QuantumMaxCutEnergy.encodeNumber n := by
    simp [QuantumMaxCutEnergy.encodeNumber, QMCNumericRuntime.encodeNat_eq_bits]
  change readLiteral (sign :: ((n.bits.map (fun _ => true) ++ false :: n.bits) ++ tail)) = _
  rw [numberFrame]
  simp [readLiteral, QMCNumericRuntime.readNat_append]

private theorem readClause_append (c : Triple) (tail : RSGRecognition.Word) :
    readClause (renderClause c ++ tail) = (c, tail) := by
  rcases c with ⟨a, b, c⟩
  simp [readClause, renderClause, List.append_assoc, readLiteral_append]

private theorem fold_empty (fuel : RSGRecognition.Word) (cs : Clauses) :
    fuel.foldl step ([], cs) = ([], cs) := by
  induction fuel with
  | nil => rfl
  | cons b fuel ih => simpa only [List.foldl_cons, step, List.isEmpty_nil, if_true] using ih

private theorem fold_render (cs : Clauses) (fuel : RSGRecognition.Word) (acc : Clauses)
    (enough : cs.length ≤ fuel.length) :
    fuel.foldl step (renderFormula cs, acc) = ([], cs.reverse ++ acc) := by
  induction cs generalizing fuel acc with
  | nil => simpa [renderFormula] using fold_empty fuel acc
  | cons c cs ih =>
    cases fuel with
    | nil => simp at enough
    | cons b fuel =>
      have rest : cs.length ≤ fuel.length := by simpa using enough
      have next : renderFormula (c :: cs) = renderClause c ++ renderFormula cs := rfl
      have nonempty : (renderFormula (c :: cs)).isEmpty = false := by
        simp [next, renderClause, renderLiteral]
      change fuel.foldl step (step (renderFormula (c :: cs), acc) b) = _
      rw [show step (renderFormula (c :: cs), acc) b = (renderFormula cs, c :: acc) by
        unfold step
        change (if (renderFormula (c :: cs)).isEmpty then _ else _) = _
        rw [nonempty]
        simp [next, readClause_append]]
      rw [ih fuel (c :: acc) rest]
      simp [List.reverse_cons, List.append_assoc]

private theorem length_render (cs : Clauses) : cs.length ≤ (renderFormula cs).length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change cs.length + 1 ≤ (renderClause c ++ renderFormula cs).length
    rw [List.length_append]
    have nonempty : 1 ≤ (renderClause c).length := by
      simp [renderClause, renderLiteral]
    omega

@[simp] theorem parse_render (cs : Clauses) : parse (renderFormula cs) = cs := by
  simp [parse, fold_render cs _ [] (length_render cs)]

/-! The computation certificate for the parser and validity check. -/

section Runtime

open QMCNumericRuntime

end Runtime
end RSGPaper.VIGSATParser

end

section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace RSGPaper.VIGNumericVertices

open RSGRecognition
open RSGPaper.VIGSATParser
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Computability

end RSGPaper.VIGNumericVertices

end

section

set_option autoImplicit false

namespace RSGPaper.EIGNumericRuntime

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime
open RSGPaper.VIGSATParser (bits_poly)

theorem finRange_vals (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i left right
    simp

theorem scaleTwo_length (p : ℕ) (fuel : List Bool) : (scaleTwo p fuel).length = 2 ^ p * fuel.length := by
  induction p with
  | zero => simp [scaleTwo]
  | succ p ih => simp only [scaleTwo, List.length_append, ih, pow_succ]; ring

end RSGPaper.EIGNumericRuntime

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticSATWidth

open RSGRecognition
open QuarticOccurrences
open QuarticChannelLayout

theorem least (φ : Formula) (d : ℕ) (wide : 3 ≤ d) (room : 3*φ.length ≤ d^4) : side φ ≤ d :=
  Nat.find_min' (side_exists φ) ⟨wide,room⟩

theorem before (φ : Formula) {d : ℕ} (small : d < side φ) : ¬(3 ≤ d ∧ 3*φ.length ≤ d^4) :=
  Nat.find_min (side_exists φ) small

end RSGPaper.QuarticSATWidth

end

section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace RSGPaper.QuarticPaddingInput

open RSGRecognition
open QuarticSATWidth
open QuarticPaddingMachine
open VIGSATParser
open EIGNumericRuntime
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_take_poly)

theorem search_length (cs : Clauses) : (searchFuel cs).length = 4*(cs.length+1) := by
  simp [searchFuel,scaleTwo_length]

theorem side_bound (cs : Clauses) : side (toFormula cs) < (searchFuel cs).length := by
  let m := cs.length
  let d := 3*m+3
  have length : (toFormula cs).length = m := by simp [toFormula,m]
  have power : 3*(toFormula cs).length ≤ d^4 := by
    rw [length]
    calc
      _ ≤ d := by unfold d; omega
      _ = d^1 := (pow_one d).symm
      _ ≤ d^4 := Nat.pow_le_pow_right (by unfold d; omega) (by decide)
  have choose_le := least (toFormula cs) d (by unfold d; omega) power
  rw [search_length]
  unfold d m at choose_le
  omega

theorem chosen_correct (cs : Clauses) : chosen cs = side (toFormula cs) := by
  unfold chosen
  apply (List.findIdx_eq (by simpa using side_bound cs)).mpr
  have length : (toFormula cs).length = cs.length := by simp [toFormula]
  constructor
  · simp only [List.getElem_range,accepts,Bool.and_eq_true,decide_eq_true_eq]
    simpa only [length] using enough (toFormula cs)
  · intro j less
    have below := before (toFormula cs) less
    simp only [List.getElem_range,accepts,Bool.and_eq_false_imp,decide_eq_true_eq,decide_eq_false_iff_not]
    rw [length] at below
    exact fun h₁ h₂ => below ⟨h₁,h₂⟩

theorem tokens_length (cs : Clauses) : (tokens cs).length = 2^20*(side (toFormula cs)+1) := by
  simp only [tokens,scaleTwo_length,List.length_cons,List.length_take,chosen_correct]
  rw [Nat.min_eq_left (side_bound cs).le]

theorem formula_tokens (φ : Formula) : (tokens (parse (formulaWord φ))).length = 2^20*(side φ+1) := by
  rw [tokens_length]
  have rendering : renderFormula (fromFormula φ) = formulaWord φ := by simp [renderFormula_eq]
  rw [← rendering,parse_render,toFormula_fromFormula]

end RSGPaper.QuarticPaddingInput

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace RSGPaper.QuarticPaddingPipeline

open RSGRecognition
open QuarticPaddingMachine
open QuarticPaddingInput
open QuarticSATWidth
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

theorem normalized_of_formula (φ : Formula) : SATNormalize.normalize (formulaWord φ) = formulaWord φ := by
  have rendering : VIGSATParser.renderFormula (VIGSATParser.fromFormula φ) = formulaWord φ :=
    (VIGSATParser.renderFormula_eq _).trans (congrArg formulaWord (VIGSATParser.toFormula_fromFormula φ))
  rw [← rendering]
  simp [SATNormalize.normalize,VIGSATParser.canonical]

theorem count_of_formula (φ : Formula) : (count (formulaWord φ)).length = 2^20*(side φ+1) := by
  unfold count
  rw [normalized_of_formula]
  exact formula_tokens φ

attribute [local irreducible] formulaSize threeSATSize

end RSGPaper.QuarticPaddingPipeline

end

section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace RSGPaper.QuarticCompilerSizes

open RSGRecognition
open EIGNumericRuntime
open QuarticSATWidth
open QuarticPaddingPipeline
open QuarticChannelLayout
open QuarticGraphSize
open QuarticCanonicalProfiles
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_take_poly)

def extent (side : ℕ) : ℕ := 2^20*(side+1)

theorem pad_length (φ : Formula) : (padded (formulaWord φ)).2.length = 2^extent (side φ) := by
  simp [padded,QuarticPaddingMachine.result,count_of_formula,extent]

end RSGPaper.QuarticCompilerSizes

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticEffectiveColoring

open RSGRecognition
open QuarticOccurrences

theorem occurrences_nodup (φ : Formula) : (occurrences φ).Nodup :=
  List.nodup_ofFn.mpr finProdFinEquiv.symm.injective

section Greedy

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {q : ℕ} (positive : 0 < q)

end Greedy

end RSGPaper.QuarticEffectiveColoring

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticNumericField

open RSGRecognition
open EIGNumericRuntime
open EIGRawCoefficients
open OAI.MetricKMedian.Binary.Automatic
open VIGSATParser (list_all_poly)
open QMCNumericRuntime (parser_take_poly)

theorem index_map {A : Type} (n : ℕ) (f : ℕ → A) :
    (List.range n).map f = List.ofFn fun i : Fin n => f i.val := by
  rw [← finRange_vals,List.map_map]
  simp only [List.finRange,List.map_ofFn,Function.comp_def]

attribute [local irreducible] product monic

end RSGPaper.QuarticNumericField

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticSATEncoding

open RSGRecognition
open QuarticOccurrences
open QuarticSATWidth
open QuarticSATClauses
open QuarticGraphSteps (Channel Bit)
open QuarticChannelLayout (Slot)
open QuarticGuardTable (Clause)
open QuarticCanonicalWitness (NonemptyClauses)
open QuarticSufficiency (Satisfies)
open QuarticUncoloredChart (boolBit)

variable {φ : Formula}

end RSGPaper.QuarticSATEncoding

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticNumericSAT

open RSGRecognition
open EIGNumericRuntime
open VIGSATParser
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_reverse_poly)

theorem addresses_eq (cs : Clauses) : addresses cs = List.range (3*cs.length) := by
  simp only [addresses,List.length_append]
  congr 1
  omega

end RSGPaper.QuarticNumericSAT

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace RSGPaper.QuarticNumericSATCorrect

open RSGRecognition
open VIGSATParser
open QuarticNumericSAT
open QuarticOccurrences
open QuarticEffectiveColoring

theorem numerical_literal (cs : Clauses) (p : Occurrence (toFormula cs)) :
    QuarticNumericSAT.literal cs (address p) = QuarticOccurrences.literal p := by
  rcases p with ⟨row,col⟩
  have inside : row.val < cs.length := by simpa [toFormula] using row.isLt
  have code : address (φ := toFormula cs) (row,col) = 3*row.val+col.val := rfl
  have div : (3*row.val+col.val)/3 = row.val := by have := col.isLt; omega
  have rem : (3*row.val+col.val)%3 = col.val := by have := col.isLt; omega
  rw [QuarticNumericSAT.literal,code,div,rem]
  unfold QuarticOccurrences.literal
  have cell : (toFormula cs).get row = toClause (cs[row.val]'inside) := by
    change (cs.map toClause)[row.val]'_ = _
    rw [List.getElem_map]
  rw [cell]
  fin_cases col <;> simp [toClause,inside]

theorem address_of_index (φ : Formula) (p : Occurrence φ) :
    (finProdFinEquiv p : Fin (φ.length*3)).val = address p := by
  change p.2.val+3*p.1.val = 3*p.1.val+p.2.val
  omega

theorem address_order (cs : Clauses) :
    (occurrences (toFormula cs)).map address = addresses cs := by
  unfold occurrences
  rw [List.map_ofFn,addresses_eq,← EIGNumericRuntime.finRange_vals, List.finRange,List.map_ofFn]
  have len : (toFormula cs).length*3 = 3*cs.length := by simp [toFormula,Nat.mul_comm]
  apply List.ext_getElem
  · simp [len]
  · intro i h₁ h₂
    simp only [List.getElem_ofFn,Function.comp_def]
    rw [← address_of_index,Equiv.apply_symm_apply]

theorem linked_reads (cs : Clauses) (p q : Occurrence (toFormula cs)) :
    linked cs (address p) (address q) = linkedBit p q := by
  unfold linked linkedBit
  rw [← address_order]
  simp only [List.all_map,Function.comp_def,numerical_literal]

theorem conflict_reads (cs : Clauses) (p q : Occurrence (toFormula cs)) :
    QuarticNumericSAT.conflict cs (address p) (address q) = true ↔
      (QuarticOccurrences.conflict (toFormula cs)).Adj p q := by
  have divide (p : Occurrence (toFormula cs)) : address p/3 = p.1.val := by
    unfold address
    have := p.2.isLt
    omega
  have not_same : ¬ address p = address q ↔ p ≠ q :=
    not_congr (address_injective _).eq_iff
  unfold QuarticNumericSAT.conflict
  rw [divide p,divide q,linked_reads,linked_reads]
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    decide_eq_false_iff_not,not_same,Fin.val_inj,linkedBit_true,QuarticOccurrences.conflict]

theorem links_read (cs : Clauses) :
    edges cs = (links (toFormula cs)).map (fun p => (address p.1,address p.2)) := by
  unfold edges links
  rw [← address_order,List.map_flatMap,List.flatMap_map]
  apply List.flatMap_congr
  intro p _
  rw [List.filter_map,List.map_map,List.map_map]
  simp only [Function.comp_def,linked_reads]

private def orderedPaint (cs : Clauses) (l : List (Occurrence (toFormula cs))) : Occurrence (toFormula cs) → Fin 5 :=
  letI := conflictDecidable (toFormula cs)
  QuarticEffectiveColoring.paint (QuarticOccurrences.conflict (toFormula cs)) (by decide : 0 < 5) l

private def encodedPaint (cs : Clauses) (l : List (Occurrence (toFormula cs))) : Paint :=
  l.map (fun p => (address p,(orderedPaint cs l p).val))

private theorem available_read (cs : Clauses) (l : List (Occurrence (toFormula cs)))
    (p : Occurrence (toFormula cs)) (c : Fin 5) :
    letI := conflictDecidable (toFormula cs)
    available cs (address p) (encodedPaint cs l) c.val =
      !(used (QuarticOccurrences.conflict (toFormula cs)) p l (orderedPaint cs l)).contains c := by
  letI := conflictDecidable (toFormula cs)
  let G := QuarticOccurrences.conflict (toFormula cs)
  let f := orderedPaint cs l
  change available cs (address p) (encodedPaint cs l) c.val = !(used G p l f).contains c
  apply Bool.eq_iff_iff.mpr
  change available cs (address p) (encodedPaint cs l) c.val = true ↔ (!(used G p l f).contains c) = true
  unfold available encodedPaint used
  simp only [List.all_map,Function.comp_def,List.all_eq_true,Bool.not_eq_true',
    Bool.and_eq_false_imp,decide_eq_true_eq,decide_eq_false_iff_not,conflict_reads,Fin.val_inj]
  constructor
  · intro valid
    apply Bool.eq_false_of_not_eq_true
    intro seen
    have member := List.contains_iff_mem.mp seen
    obtain ⟨q,listed,eq⟩ := List.mem_map.mp member
    have both := List.mem_filter.mp listed
    exact valid q both.1 (of_decide_eq_true both.2) eq
  · intro excluded q listed edge equal
    have present : c ∈ (l.filter (fun q => decide (G.Adj p q))).map f :=
      List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨listed,decide_eq_true edge⟩,equal⟩
    have yes := List.contains_iff_mem.mpr present
    rw [excluded] at yes
    contradiction

private theorem findIdx_as_value (n : ℕ) (test : ℕ → Bool) :
    let idx := (List.range n).findIdx test
    (if idx < n then idx else 0) = ((List.range n).find? test).getD 0 := by
  dsimp only
  let idx := (List.range n).findIdx test
  change (if idx < n then idx else 0) = _
  rw [List.find?_eq_getElem?_findIdx]
  by_cases lt : idx < n
  · rw [if_pos lt,List.getElem?_range lt]
    rfl
  · rw [if_neg lt,List.getElem?_eq_none (by simpa using Nat.le_of_not_gt lt)]
    rfl

private theorem choice_read (cs : Clauses) (l : List (Occurrence (toFormula cs)))
    (p : Occurrence (toFormula cs)) :
    letI := conflictDecidable (toFormula cs)
    choice cs (address p) (encodedPaint cs l) =
      (pick (by decide : 0 < 5) (used (QuarticOccurrences.conflict (toFormula cs)) p l (orderedPaint cs l))).val := by
  letI := conflictDecidable (toFormula cs)
  let palette := used (QuarticOccurrences.conflict (toFormula cs)) p l (orderedPaint cs l)
  change choice cs (address p) (encodedPaint cs l) = (pick (by decide : 0 < 5) palette).val
  unfold choice
  rw [findIdx_as_value,← EIGNumericRuntime.finRange_vals,List.find?_map]
  simp only [Function.comp_def,available_read cs l p]
  unfold pick
  cases (List.finRange 5).find? (fun c => !(palette.contains c)) <;> rfl

private theorem addColor_read (cs : Clauses) (p : Occurrence (toFormula cs))
    (l : List (Occurrence (toFormula cs))) (fresh : p ∉ l) :
    addColor (encodedPaint cs l) (cs,address p) = encodedPaint cs (p::l) := by
  letI := conflictDecidable (toFormula cs)
  change (address p,choice cs (address p) (encodedPaint cs l)) :: encodedPaint cs l =
    (address p,(orderedPaint cs (p::l) p).val) ::
      l.map (fun q => (address q,(orderedPaint cs (p::l) q).val))
  rw [choice_read]
  congr 1
  · apply congrArg (fun c : Fin 5 => (address p,c.val))
    symm
    exact Function.update_self _ _ _
  · unfold encodedPaint
    apply List.map_congr_left
    intro v inside
    have diff : v ≠ p := fun eq => fresh (eq ▸ inside)
    apply congrArg (fun c : Fin 5 => (address v,c.val))
    symm
    exact Function.update_of_ne diff _ _

private theorem fold_read (cs : Clauses) (l : List (Occurrence (toFormula cs))) (distinct : l.Nodup) :
    (l.reverse.map (fun p => (cs,address p))).foldl addColor [] = encodedPaint cs l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp distinct
    rw [List.reverse_cons,List.map_append,List.foldl_append,ih rest]
    exact addColor_read cs p l fresh

theorem paint_read (cs : Clauses) : QuarticNumericSAT.paint cs = encodedPaint cs (occurrences (toFormula cs)) := by
  unfold QuarticNumericSAT.paint colorPlan
  rw [← address_order,← List.map_reverse,List.map_map]
  exact fold_read cs _ (occurrences_nodup _)

theorem color_read (cs : Clauses) (p : Occurrence (toFormula cs)) :
    colorAt (QuarticNumericSAT.paint cs) (address p) = (occurrenceColor (toFormula cs) p).val := by
  rw [paint_read]
  unfold colorAt encodedPaint
  let l := occurrences (toFormula cs)
  let f := orderedPaint cs l
  change ((((l.map fun q => (address q,(f q).val)).filter fun q => decide (q.1=address p)).head?.getD (0,0)).2) =
    (f p).val
  have candidate : (address p,(f p).val) ∈ (l.map fun q => (address q,(f q).val)).filter
      (fun q => decide (q.1=address p)) :=
    List.mem_filter.mpr ⟨List.mem_map_of_mem (mem_occurrences p),by simp⟩
  generalize selected : (l.map fun q => (address q,(f q).val)).filter (fun q => decide (q.1=address p)) = out at *
  cases out with
  | nil => simp at candidate
  | cons head tail =>
    have member : head ∈ (l.map fun q => (address q,(f q).val)).filter (fun q => decide (q.1=address p)) := by
      rw [selected]
      exact List.mem_cons_self
    obtain ⟨original,read⟩ := List.mem_filter.mp member
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp original
    have eq : q = p := (address_injective _) (of_decide_eq_true read)
    subst q
    rfl

private def encodeLiteral (φ : Formula) (l : QuarticSATClauses.ExpandedLiteral φ) : RawGuardLiteral :=
  ((QuarticSATClauses.color φ l.1).val,address l.1,l.2)

private theorem code_literal (cs : Clauses) (p : Occurrence (toFormula cs)) (bit : Bool) :
    codedLiteral (QuarticNumericSAT.paint cs) (address p) bit = encodeLiteral (toFormula cs) (p,bit) := by
  unfold codedLiteral encodeLiteral
  rw [color_read]
  rfl

theorem clauses_read (cs : Clauses) :
    QuarticNumericSAT.clauses cs =
      (QuarticSATClauses.allClauses (toFormula cs)).map (List.map (encodeLiteral (toFormula cs))) := by
  let φ := toFormula cs
  have count : φ.length = cs.length := by simp [φ,toFormula]
  have base (i : Fin φ.length) :
      originalClause cs (QuarticNumericSAT.paint cs) i.val =
        (QuarticSATClauses.original φ i).map (encodeLiteral φ) := by
    unfold originalClause QuarticSATClauses.original
    rw [QuarticNumericField.index_map,List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    change codedLiteral (QuarticNumericSAT.paint cs) (address (φ := φ) (i,j))
      (!(QuarticNumericSAT.literal cs (address (φ := φ) (i,j))).2) = _
    rw [numerical_literal cs (i,j),code_literal]
    rfl
  unfold QuarticNumericSAT.clauses QuarticSATClauses.allClauses
  dsimp only
  rw [List.map_append]
  congr 1
  · rw [← count,QuarticNumericField.index_map,List.map_ofFn]
    exact congrArg List.ofFn (funext base)
  · rw [links_read,List.flatMap_map,List.map_flatMap]
    apply List.flatMap_congr
    intro p _
    rcases p with ⟨u,v⟩
    simp only [Function.comp_def,equalityClauses,QuarticSATClauses.equalize,List.map_cons,List.map_nil,code_literal]

theorem decode_clause (φ : Formula) (l : QuarticSATClauses.ExpandedClause φ) :
    decode (QuarticSATWidth.side φ) (l.map (encodeLiteral φ)) = QuarticSATEncoding.guardClause φ l := by
  funext j
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have small := (QuarticSATWidth.occurrence_bound x.1).trans_le (QuarticSATWidth.enough φ).2
    change decode _ _ j = QuarticSATEncoding.lookup φ j xs at ih
    unfold QuarticSATEncoding.guardClause QuarticSATEncoding.lookup
    by_cases same : QuarticSATClauses.color φ x.1 = j
    · have code := congrArg Fin.val same
      simp [decode,encodeLiteral,same,small,QuarticSATWidth.slots]
      rfl
    · have code : (QuarticSATClauses.color φ x.1).val ≠ j.val := fun eq => same (Fin.ext eq)
      simp only [decode,List.map_cons,List.find?_cons,encodeLiteral,code,decide_false,if_false]
      rw [if_neg same]
      exact ih

theorem typed_clauses (cs : Clauses) :
    (QuarticNumericSAT.clauses cs).map (decode (QuarticSATWidth.side (toFormula cs))) =
      QuarticSATEncoding.clauses (toFormula cs) := by
  rw [clauses_read,List.map_map]
  simp only [QuarticSATEncoding.clauses,Function.comp_def,decode_clause]

end RSGPaper.QuarticNumericSATCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticNumericClauseInput

open QuarticNumericSAT
open QuarticNumericSATCorrect
open QuarticNumericGuards
open QuarticNumericDirections
open QuarticChannelLayout
open QuarticFiniteIndex
open ChartNumericInput
open QuarticGraphSteps
open RSGRecognition

theorem valid_raw_clauses (cs : VIGSATParser.Clauses) (c : RawGuardClause) (hc : c ∈ clauses cs) :
    ValidClause (QuarticSATWidth.side (VIGSATParser.toFormula cs)) c := by
  rw [clauses_read] at hc
  obtain ⟨typed,_,rfl⟩ := List.mem_map.mp hc
  intro raw present
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp present
  exact lt_of_lt_of_le (QuarticSATWidth.occurrence_bound l.1) (QuarticSATWidth.enough _).2

end RSGPaper.QuarticNumericClauseInput

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

namespace RSGPaper.QuarticNumericCompileInput

open RSGRecognition
open QuarticNumericCompile
open QuarticCompilerSizes
open QuarticPaddingPipeline
open QuarticPaddingMachine
open QuarticSATEncoding
open QuarticGraphReduction
open QuarticGraphSize
open QuarticEffectiveExport
open QuarticCanonicalProfiles
open VIGSATParser

theorem source (phi : Formula) : (padded (formulaWord phi)).1 = formulaWord phi := rfl

theorem parses (phi : Formula) : parsed (padded (formulaWord phi)) = fromFormula phi := by
  have rendering : renderFormula (fromFormula phi) = formulaWord phi :=
    (renderFormula_eq _).trans (congrArg formulaWord (toFormula_fromFormula phi))
  rw [parsed,source,← rendering,parse_render]

theorem side_exact (phi : Formula) :
    QuarticNumericCompile.side (padded (formulaWord phi)) = QuarticSATWidth.side phi := by
  rw [QuarticNumericCompile.side,parses,QuarticPaddingInput.chosen_correct,toFormula_fromFormula]

end RSGPaper.QuarticNumericCompileInput

end

section

set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace RSGPaper.QuarticNumericMachineAgreement

open RSGRecognition
open QuarticCompilerSizes
open QuarticPaddingPipeline
open QuarticCanonicalProfiles
open QuarticNumericCompileInput
open QuarticNumericCompileExact
open QuarticNumericStepScheduleExact
open QuarticNumericDirections
open QuarticNumericDirectionsCorrect
open QuarticNumericNativeCorrect
open QuarticNumericStepPositions
open QuarticNumericLocalForms
open QuarticNumericGlobalForms
open QuarticNumericClauseInput
open QuarticNumericSATCorrect
open QuarticChannelLayout
open QuarticPaddingPipeline
open QuarticSATWidth

theorem width_fuel (φ : Formula) : (rawFuel φ).length = 2^extent (side φ) :=
  pad_length φ

theorem size_bound (φ : Formula) : 0 < side φ :=
  (show 0 < 3 from by decide).trans_le (enough φ).1

attribute [local irreducible] QuarticSATWidth.side QuarticPaddingPipeline.padded
  RSGRecognition.formulaWord VIGSATParser.fromFormula

theorem raw_valid (φ : Formula) (c : QuarticNumericSAT.RawGuardClause) (h : c ∈ raw φ) :
    ValidClause (side φ) c := by
  have check := valid_raw_clauses (VIGSATParser.fromFormula φ) c h
  have shape := congrArg (fun f => ValidClause (side f) c) (VIGSATParser.toFormula_fromFormula φ)
  exact shape.mp check

theorem raw_read (φ : Formula) :
    (raw φ).map (QuarticNumericSATCorrect.decode (side φ)) = QuarticSATEncoding.clauses φ := by
  let P (f : Formula) := (raw φ).map (QuarticNumericSATCorrect.decode (side f)) = QuarticSATEncoding.clauses f
  have source : P (VIGSATParser.toFormula (VIGSATParser.fromFormula φ)) :=
    typed_clauses (VIGSATParser.fromFormula φ)
  exact (congrArg P (VIGSATParser.toFormula_fromFormula φ)).mp source

private theorem exp_room (φ : Formula) {k : ℕ} (h : k ≤ extent (side φ)) :
    2^k ≤ (rawFuel φ).length :=
  (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h).trans (width_fuel φ).ge

private theorem width_room (φ : Formula) {k : ℕ} (h : k ≤ extent (side φ)) :
    k ≤ (rawFuel φ).length :=
  h.trans (Nat.lt_two_pow_self.le.trans (width_fuel φ).ge)

theorem field_room (φ : Formula) : FieldRoom (rawFuel φ) (side φ) :=
  exp_room φ (by
    simp only [fieldSize,QuarticNumericData.coreWidth,dataWidth,extent]
    omega)

theorem native_budget (φ : Formula) : 2^posWidth (side φ) ≤ (rawFuel φ).length :=
  exp_room φ (by
    simp only [posWidth,positionWidth,firstWidth,nativeWidth,fieldWidth,dataWidth,extent]
    omega)

theorem position_budget (φ : Formula) : PositionFits (config (rawFuel φ) (side φ)) :=
  width_room φ (by
    change 14*posWidth (side φ)+2 ≤ extent (side φ)
    simp only [posWidth,positionWidth,firstWidth,nativeWidth,fieldWidth,dataWidth,extent]
    omega)

theorem label_budget (φ : Formula) : LabelSpaceFits (config (rawFuel φ) (side φ)) :=
  width_room φ (by
    change 14*labWidth (side φ)+2 ≤ extent (side φ)
    simp only [labWidth,labelWidth,positionWidth,firstWidth,nativeWidth,fieldWidth,dataWidth,extent]
    omega)

theorem local_budget (φ : Formula) : LabFits (config (rawFuel φ) (side φ)) :=
  width_room φ (by
    change labWidth (side φ) ≤ extent (side φ)
    simp only [labWidth,labelWidth,positionWidth,firstWidth,nativeWidth,fieldWidth,dataWidth,extent]
    omega)

end RSGPaper.QuarticNumericMachineAgreement

end

section

set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace RSGPaper.QuarticNumericMachineAgreement

open RSGRecognition
open QuarticCompilerSizes
open QuarticPaddingPipeline
open QuarticCanonicalProfiles
open QuarticNumericCompileInput
open QuarticNumericCompileExact
open QuarticNumericStepScheduleExact
open QuarticNumericDirections
open QuarticNumericDirectionsCorrect
open QuarticNumericNativeCorrect
open QuarticNumericStepPositions
open QuarticNumericLocalForms
open QuarticNumericGlobalForms
open QuarticNumericClauseInput
open QuarticNumericSATCorrect
open QuarticChannelLayout
open QuarticPaddingPipeline
open QuarticSATWidth

attribute [local irreducible] QuarticSATWidth.side QuarticPaddingPipeline.padded
  RSGRecognition.formulaWord QuarticNumericModel.prepared QuarticEffectiveGraph.operations
  VIGSATParser.fromFormula

private theorem plan_at (input : QuarticPaddingMachine.Accumulator) (s : ℕ) (cs : VIGSATParser.Clauses)
    (side_eq : QuarticNumericCompile.side input=s) (source_eq : QuarticNumericCompile.parsed input=cs) :
    QuarticNumericCompile.plan input =
      ((config input.2 s,QuarticNumericModel.prepared (input.2,s)),QuarticNumericSAT.clauses cs) := by
  subst s cs
  rfl

theorem steps_from_guards_proved
    (agree : ∀ φ : Formula, GuardAgreement (rawFuel φ) (side φ) (raw φ)) : StepAgreement := by
  intro φ
  let s := side φ
  let fuel := rawFuel φ
  let cfg := config fuel s
  let ops := QuarticEffectiveGraph.operations s
  let input := padded (formulaWord φ)
  let F := QuarticNumericCompile.plan input
  let decoded := (raw φ).map (QuarticNumericSATCorrect.decode s)
  let intended := QuarticSATEncoding.clauses φ
  let P : QuarticNumericSteps.Plan := ((cfg,QuarticNumericModel.prepared (fuel,s)),raw φ)
  let related (cs : List (QuarticGuardTable.Clause s)) (plan : QuarticNumericSteps.Plan) : Prop :=
    List.Forall₂ (QuarticNumericKernelCorrect.StepMask (QuarticNumericGlobalForms.base cfg)
      (QuarticCompiledPalette.rules ops cs))
      (QuarticEffectiveSteps.validSteps (QuarticCompiledPalette.directions ops) cs)
      (QuarticNumericSteps.steps plan)
  have proof : related decoded P :=
    scheduled fuel s (raw φ) (field_room φ) (native_budget φ)
      (position_budget φ) (label_budget φ) (local_budget φ) (size_bound φ) (raw_valid φ) (agree φ)
  have machinePlan : F=P :=
    plan_at input s (VIGSATParser.fromFormula φ) (side_exact φ) (parses φ)
  have clauses : decoded=intended := raw_read φ
  have checked : related intended F := (congrArg₂ related clauses machinePlan.symm).mp proof
  change related intended F
  exact checked

end RSGPaper.QuarticNumericMachineAgreement

end

theorem solution :
(∀ (φ : RSGRecognition.Formula),
    RSGPaper.QuarticNumericStepScheduleExact.GuardAgreement (RSGPaper.QuarticNumericMachineAgreement.rawFuel φ)
      (RSGPaper.QuarticSATWidth.side φ) (RSGPaper.QuarticNumericMachineAgreement.raw φ)) →
  RSGPaper.QuarticNumericCompileExact.StepAgreement := by
  exact RSGPaper.QuarticNumericMachineAgreement.steps_from_guards_proved
#print axioms solution
