-- Prove2me | solution 1 for RSGPaper.eig_compiler_correct
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T02:48:12.912038+00:00
-- url     : https://prove2.me/submissions/4008643d-2846-4a0d-ae05-3d05bdd2d26f

import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Set.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_23.hex_69.Def_rsg_paper_eig_bipartite_lift
import Theorems.hex_5a.hex_b5.Thm_RSGPaper_EIGBipartite_lift_spec
import Definitions.hex_00.hex_45.Def_rsg_paper_eig_compiler

-- From Work_EIGIncidence
section

set_option autoImplicit false

namespace RSGPaper.EIGIncidence

open RSGRecognition

def incidence {q v : ℕ} (F : Formula) (code : ℕ → Fin v) (padding : Fin v)
    (row : Fin q) (x : Fin v) (sign : Bool) : Bool :=
  match F[row.val]? with
  | none => decide (x = padding)
  | some clause => decide (∃ i : Fin 3, code (clause i).1 = x ∧ (clause i).2 = sign)

def Accepted {q v : ℕ} (data : Fin q → Fin v → Bool → Bool) : Prop :=
  ∃ assignment : Fin v → Bool, ∀ row, ∃ x sign, data row x sign = true ∧ assignment x = sign

/-- Padding rows contain both signs of one variable. Actual rows record the literal incidence. -/
theorem incidence_accepted_iff {q v : ℕ} (F : Formula) (code : ℕ → Fin v)
    (decode : Fin v → ℕ) (padding : Fin v) (enough : F.length ≤ q)
    (inverse : ∀ clause ∈ F, ∀ i : Fin 3, decode (code (clause i).1) = (clause i).1) :
    Accepted (incidence (q := q) F code padding) ↔ Satisfiable F := by
  constructor
  · rintro ⟨assignment, allRows⟩
    refine ⟨assignment ∘ code, ?_⟩
    intro clause member
    obtain ⟨j, hj, atRow⟩ := List.mem_iff_getElem.mp member
    let row : Fin q := ⟨j, hj.trans_le enough⟩
    obtain ⟨x, sign, lit, satisfied⟩ := allRows row
    have rowValue : F[row.val]? = some clause := by
      change F[j]? = some clause
      rw [List.getElem?_eq_getElem hj, atRow]
    rw [incidence, rowValue] at lit
    obtain ⟨i, codeEq, signEq⟩ := of_decide_eq_true lit
    exact ⟨i, (congrArg assignment codeEq).trans (satisfied.trans signEq.symm)⟩
  · rintro ⟨assignment, allClauses⟩
    refine ⟨assignment ∘ decode, ?_⟩
    intro row
    by_cases actual : row.val < F.length
    · let clause : Clause := F[row.val]
      have member : clause ∈ F := List.getElem_mem actual
      obtain ⟨i, hit⟩ := allClauses clause member
      refine ⟨code (clause i).1, (clause i).2, ?_, ?_⟩
      · rw [incidence, List.getElem?_eq_getElem actual]
        exact decide_eq_true ⟨i, rfl, rfl⟩
      · change assignment (decode (code (clause i).1)) = _
        rwa [inverse clause member i]
    · refine ⟨padding, assignment (decode padding), ?_, rfl⟩
      rw [incidence, List.getElem?_eq_none (Nat.le_of_not_gt actual)]
      simp

def before {n : ℕ} (seen : Fin n → Bool) (i : Fin n) : Bool :=
  if positive : 0 < i.val then seen ⟨i.val - 1, by omega⟩ else false

def summarize {n : ℕ} (hit : Fin n → Bool) : ℕ → Bool
  | 0 => false
  | m + 1 => summarize hit m || (if h : m < n then hit ⟨m, h⟩ else false)

theorem summarize_true {n : ℕ} (hit : Fin n → Bool) (count : ℕ) :
    summarize hit count = true ↔ ∃ i : Fin n, i.val < count ∧ hit i = true := by
  induction count with
  | zero => simp [summarize]
  | succ m ih =>
    rw [summarize, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, bound, on⟩ | atLast)
      · exact ⟨i, by omega, on⟩
      · by_cases bound : m < n
        · exact ⟨⟨m, bound⟩, Nat.lt_succ_self m, by simpa [bound] using atLast⟩
        · simp [bound] at atLast
    · rintro ⟨i, bound, on⟩
      by_cases earlier : i.val < m
      · exact Or.inl ⟨i, earlier, on⟩
      · have eq : i.val = m := by omega
        subst m
        exact Or.inr (by simpa [i.isLt] using on)

theorem prefix_step {n : ℕ} (hit : Fin n → Bool) (i : Fin n) :
    summarize hit (i.val + 1) = (before (fun j => summarize hit (j.val + 1)) i || hit i) := by
  rcases i with ⟨m, bound⟩
  cases m <;> simp [summarize, before, bound]

theorem prefix_unique {n : ℕ} (hit seen : Fin n → Bool)
    (step : ∀ i, seen i = (before seen i || hit i)) (i : Fin n) :
    seen i = summarize hit (i.val + 1) := by
  obtain ⟨m, bound⟩ := i
  induction m with
  | zero =>
    rw [step ⟨0, bound⟩]
    simp [before, summarize, bound]
  | succ m ih =>
    rw [step ⟨m + 1, bound⟩]
    have earlier : m < n := by omega
    have previous := ih earlier
    simp [before, summarize, bound, previous]

/-- Local prefix constraints implement an OR across the literal incidence row. -/
theorem prefix_certificate {n : ℕ} (hit : Fin (n + 1) → Bool) :
    (∃ seen : Fin (n + 1) → Bool,
      (∀ i, seen i = (before seen i || hit i)) ∧ seen (Fin.last n) = true) ↔ ∃ i, hit i = true := by
  constructor
  · rintro ⟨seen, step, halt⟩
    rw [prefix_unique hit seen step, summarize_true] at halt
    obtain ⟨i, _, on⟩ := halt
    exact ⟨i, on⟩
  · rintro ⟨i, on⟩
    refine ⟨fun j => summarize hit (j.val + 1), prefix_step hit, (summarize_true _ _).mpr ?_⟩
    exact ⟨i, i.isLt, on⟩

end RSGPaper.EIGIncidence

end

-- From Work_EIGFormulaData
section

set_option autoImplicit false

namespace RSGPaper.EIGFormulaData

open RSGRecognition

def width (n : ℕ) : ℕ := n.log2 + 1

theorem width_enough (n : ℕ) : n < 2 ^ width n := Nat.lt_log2_self

theorem width_bound (n : ℕ) : 2 ^ width n ≤ 2 * (n + 1) := by
  by_cases zero : n = 0
  · subst n
    decide
  · have smaller := Nat.log2_self_le zero
    rw [width, pow_succ]
    omega

def occurrences (F : Formula) : List ℕ := F.flatMap fun clause => (List.ofFn clause).map Prod.fst

theorem variable_member (F : Formula) (clause : Clause) (member : clause ∈ F) (i : Fin 3) :
    (clause i).1 ∈ occurrences F := by
  apply List.mem_flatMap.mpr
  refine ⟨clause, member, List.mem_map.mpr ⟨clause i, ?_, rfl⟩⟩
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

@[simp] theorem occurrences_length (F : Formula) : (occurrences F).length = 3 * F.length := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    simp [occurrences, Nat.mul_succ]
    omega

def variableBits (F : Formula) : ℕ := width (occurrences F).length
def rowBits (F : Formula) : ℕ := width F.length

def encode (F : Formula) (x : ℕ) : Fin (2 ^ variableBits F) :=
  ⟨(occurrences F).idxOf x, List.idxOf_le_length.trans_lt (width_enough (occurrences F).length)⟩

def decode (F : Formula) (i : Fin (2 ^ variableBits F)) : ℕ := (occurrences F)[i.val]?.getD 0

theorem decode_encode (F : Formula) (clause : Clause) (member : clause ∈ F) (i : Fin 3) :
    decode F (encode F (clause i).1) = (clause i).1 := by
  have bound := List.idxOf_lt_length_iff.mpr (variable_member F clause member i)
  change ((occurrences F)[(occurrences F).idxOf (clause i).1]?).getD 0 = _
  rw [List.getElem?_eq_getElem bound, List.getElem_idxOf bound]
  rfl

def padding (F : Formula) : Fin (2 ^ variableBits F) := ⟨0, Nat.two_pow_pos _⟩

def data (F : Formula) : Fin (2 ^ rowBits F) → Fin (2 ^ variableBits F) → Bool → Bool :=
  EIGIncidence.incidence F (encode F) (padding F)

theorem data_correct (F : Formula) : EIGIncidence.Accepted (data F) ↔ Satisfiable F :=
  EIGIncidence.incidence_accepted_iff F (encode F) (decode F) (padding F) (width_enough F.length).le
    (decode_encode F)

theorem positions_exponent_bound (F : Formula) :
    2 ^ ((variableBits F + 1) + rowBits F) ≤ 8 * (3 * F.length + 1) * (F.length + 1) := by
  have v := width_bound (occurrences F).length
  have r := width_bound F.length
  rw [occurrences_length] at v
  have v' : 2 ^ variableBits F ≤ 2 * (3 * F.length + 1) := by simpa [variableBits] using v
  rw [pow_add, pow_succ]
  have doubled : 2 ^ variableBits F * 2 ≤ (2 * (3 * F.length + 1)) * 2 :=
    Nat.mul_le_mul_right 2 v'
  calc
    _ ≤ ((2 * (3 * F.length + 1)) * 2) * (2 * (F.length + 1)) := Nat.mul_le_mul doubled r
    _ = _ := by ring

end RSGPaper.EIGFormulaData

end

-- From Work_RSGFormulaEncoding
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

private theorem encodePosNum_bits (n : PosNum) :
    Computability.encodePosNum n = Nat.bits (n : ℕ) := by
  induction n with
  | one => rfl
  | bit0 n ih =>
      change false :: Computability.encodePosNum n = Nat.bits ((n : ℕ) + (n : ℕ))
      rw [← two_mul, Nat.bit0_bits n (Nat.ne_of_gt (PosNum.cast_pos n)), ih]
  | bit1 n ih =>
      change true :: Computability.encodePosNum n = Nat.bits ((n : ℕ) + (n : ℕ) + 1)
      rw [← two_mul, Nat.bit1_bits, ih]

private theorem encodeNat_bits (n : ℕ) : Computability.encodeNat n = n.bits := by
  change Computability.encodeNum (n : Num) = Nat.bits n
  generalize h : (n : Num) = numeral
  have hn : (numeral : ℕ) = n := by
    rw [← h]
    exact Num.to_of_nat n
  cases numeral with
  | zero =>
      have zero : n = 0 := by simpa using hn.symm
      subst n
      rfl
  | pos n' =>
      change Computability.encodePosNum n' = Nat.bits n
      rw [← hn]
      exact encodePosNum_bits n'

private theorem firstFalse (n : ℕ) (rest : Word) :
    (List.replicate n true ++ false :: rest).findIdx (!·) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, List.findIdx_cons, ih]

private def readFrame (word : Word) : Word × Word :=
  let n := word.findIdx (!·)
  let rest := word.drop (n + 1)
  (rest.take n, rest.drop n)

private theorem readFrame_append (bits suffix : Word) :
    readFrame (frame bits ++ suffix) = (bits, suffix) := by
  have shaped : frame bits ++ suffix = List.replicate bits.length true ++ false :: (bits ++ suffix) := by
    simp [frame, List.append_assoc]
  rw [shaped, readFrame, firstFalse]
  have discardPrefix : (List.replicate bits.length true ++ false :: (bits ++ suffix)).drop
      (bits.length + 1) = bits ++ suffix := by
    rw [List.drop_append]
    simp
  simp only [discardPrefix, List.take_left, List.drop_left]

private def readLiteral : Word → Option (Literal × Word)
  | [] => none
  | sign :: word =>
      let (bits, rest) := readFrame word
      some ((Computability.decodeNat bits, sign), rest)

private theorem readLiteral_append (literal : Literal) (suffix : Word) :
    readLiteral (literalWord literal ++ suffix) = some (literal, suffix) := by
  rcases literal with ⟨index, sign⟩
  simp [literalWord, readLiteral, readFrame_append, ← encodeNat_bits]

private def readClause (word : Word) : Option (Clause × Word) := do
  let (a, rest) ← readLiteral word
  let (b, rest) ← readLiteral rest
  let (c, rest) ← readLiteral rest
  return (![a, b, c], rest)

private theorem readClause_append (clause : Clause) (suffix : Word) :
    readClause
        (literalWord (clause 0) ++ literalWord (clause 1) ++
          literalWord (clause 2) ++ suffix) =
      some (clause, suffix) := by
  have hclause : ![clause 0, clause 1, clause 2] = clause := by
    funext i
    fin_cases i <;> rfl
  simp [readClause, List.append_assoc, readLiteral_append, hclause]

private def readFormula : ℕ → Word → Option Formula
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bit :: word => do
      let (clause, suffix) ← readClause (bit :: word)
      (readFormula fuel suffix).map (clause :: ·)

private theorem readFormula_cons (fuel : ℕ) (clause : Clause) (rest : Formula) :
    readFormula (fuel + 1) (formulaWord (clause :: rest)) =
      (readFormula fuel (formulaWord rest)).map (clause :: ·) := by
  rw [formulaWord_cons]
  have hread := readClause_append clause (formulaWord rest)
  cases hword : literalWord (clause 0) ++ literalWord (clause 1) ++
      literalWord (clause 2) ++ formulaWord rest with
  | nil =>
      simp [literalWord] at hword
  | cons bit word =>
      rw [hword] at hread
      simp [readFormula, hread]

private theorem readFormula_formulaWord (formula : Formula) (fuel : ℕ)
    (enough : formula.length ≤ fuel) :
    readFormula fuel (formulaWord formula) = some formula := by
  induction formula generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons clause rest ih =>
      cases fuel with
      | zero => simp at enough
      | succ fuel =>
          rw [readFormula_cons, ih fuel (by simpa using enough)]
          rfl

theorem formulaWord_injective : Function.Injective formulaWord := by
  intro a b equal
  have ha := readFormula_formulaWord a (a.length + b.length) (by omega)
  have hb := readFormula_formulaWord b (a.length + b.length) (by omega)
  rw [equal, hb] at ha
  exact (Option.some.inj ha).symm

theorem singleton_not_threeSAT : ¬ threeSAT [false] := by
  rintro ⟨formula, hword, _⟩
  cases formula with
  | nil => simp [formulaWord] at hword
  | cons clause rest =>
      rw [formulaWord_cons] at hword
      have hlength := congrArg List.length hword
      simp [literalWord, frame] at hlength

end RSGRecognition.FormulaEncoding

end

-- From Work_VIGSATParser
section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace RSGPaper.VIGSATParser

open RSGRecognition OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Polynomial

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

private theorem readLiteral_rest_length (w : RSGRecognition.Word) : (readLiteral w).2.length ≤ w.length :=
  (QMCNumericRuntime.readNat_rest_length w.tail).trans (by simp)

private theorem readClause_rest_length (w : RSGRecognition.Word) : (readClause w).2.length ≤ w.length :=
  (readLiteral_rest_length _).trans ((readLiteral_rest_length _).trans (readLiteral_rest_length _))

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

theorem threeSAT_iff_canonical (w : RSGRecognition.Word) :
    threeSAT w ↔ canonical w = true ∧ Satisfiable (toFormula (parse w)) := by
  constructor
  · rintro ⟨F, rfl, satisfiable⟩
    have rendering : renderFormula (fromFormula F) = formulaWord F := by simp [renderFormula_eq]
    rw [← rendering]
    simp [canonical, satisfiable]
  · rintro ⟨encoded, satisfiable⟩
    exact ⟨toFormula (parse w), (beq_iff_eq.mp encoded).symm.trans (renderFormula_eq _), satisfiable⟩

/-! The computation certificate for the parser and validity check. -/

end RSGPaper.VIGSATParser

end

-- From Work_VIGGraphWord
section

set_option autoImplicit false

namespace RSGPaper.VIGGraphWord

open RSGRecognition

private theorem vig_is_iso_invariant_aux {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (vig : IsVIG G) : IsVIG H := by
  intro x
  obtain ⟨f, square, nontrivial, fixes, moves⟩ := vig (e.symm x)
  let action : W → W := fun y => e (f.val (e.symm y))
  have twiceF : Function.Involutive f.val := fun y => congrArg (fun g : GraphAut G => g.val y) square
  have twice : Function.Involutive action := by
    intro y
    change e (f.val (e.symm (e (f.val (e.symm y))))) = y
    rw [RelIso.symm_apply_apply, twiceF, RelIso.apply_symm_apply]
  have preserves (y z : W) : H.Adj (action y) (action z) ↔ H.Adj y z := by
    change H.Adj (e (f.val (e.symm y))) (e (f.val (e.symm z))) ↔ H.Adj y z
    exact e.map_rel_iff.trans ((f.property _ _).trans e.symm.map_rel_iff)
  let g : GraphAut H := ⟨⟨action, action, twice, twice⟩, preserves⟩
  refine ⟨g, Subtype.ext (Equiv.ext twice), ?_, ?_, ?_⟩
  · intro same
    apply nontrivial
    apply Subtype.ext
    apply Equiv.ext
    intro y
    have equality := congrArg (fun g : GraphAut H => g.val (e y)) same
    change e (f.val (e.symm (e y))) = e y at equality
    rw [RelIso.symm_apply_apply] at equality
    exact e.injective equality
  · change e (f.val (e.symm x)) = x
    rw [fixes, RelIso.apply_symm_apply]
  · intro y edge same
    have mapped : G.Adj (e.symm x) (e.symm y) := e.symm.map_rel_iff.mpr edge
    apply moves (e.symm y) mapped
    change e (f.val (e.symm y)) = y at same
    exact e.injective (same.trans (e.apply_symm_apply y).symm)

theorem vig_iff_of_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsVIG G ↔ IsVIG H :=
  ⟨vig_is_iso_invariant_aux e, vig_is_iso_invariant_aux e.symm⟩

private theorem prefix_length (n : ℕ) (tail : Word) :
    (List.replicate n true ++ false :: tail).findIdx (!·) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, List.findIdx_cons, ih]

private theorem flatten_eq_rows {A : Type} (width : ℕ) {xs ys : List (List A)}
    (lengths : xs.length = ys.length)
    (xWidth : ∀ row ∈ xs, row.length = width)
    (yWidth : ∀ row ∈ ys, row.length = width)
    (equal : xs.flatten = ys.flatten) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.length_eq_zero_iff.mp lengths.symm).symm
  | cons x xt ih =>
    cases ys with
    | nil => simp at lengths
    | cons y yt =>
      have xLength := xWidth x (by simp)
      have yLength := yWidth y (by simp)
      change x ++ xt.flatten = y ++ yt.flatten at equal
      have first := congrArg (List.take width) equal
      rw [← xLength, List.take_left, xLength, ← yLength, List.take_left] at first
      have rest := congrArg (List.drop width) equal
      rw [← xLength, List.drop_left, xLength, ← yLength, List.drop_left] at rest
      have tails := ih (by simpa using lengths)
        (fun row mem => xWidth row (List.mem_cons_of_mem _ mem))
        (fun row mem => yWidth row (List.mem_cons_of_mem _ mem)) rest
      rw [first, tails]

theorem graphWord_property (P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop)
    {n : ℕ} (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj) :
    (∃ (m : ℕ) (H : SimpleGraph (Fin m)) (dec : DecidableRel H.Adj),
      graphWord G adj = graphWord H dec ∧ P m H) ↔ P n G := by
  constructor
  · rintro ⟨m, H, decH, same, vig⟩
    have size := congrArg (fun w => w.findIdx (!·)) same
    simp only [graphWord, List.append_assoc, List.singleton_append, prefix_length] at size
    subst m
    have equal : G = H := by
      let rowsG := List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => @decide (G.Adj i j) (adj i j)
      let rowsH := List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => @decide (H.Adj i j) (decH i j)
      have identicalMatrices : rowsG.flatten = rowsH.flatten := by
        change (List.replicate n true ++ [false]) ++ rowsG.flatten =
          (List.replicate n true ++ [false]) ++ rowsH.flatten at same
        exact List.append_cancel_left same
      have identicalRows : rowsG = rowsH := by
        refine flatten_eq_rows n (by simp [rowsG, rowsH]) ?_ ?_ identicalMatrices
        · simp [rowsG]
        · simp [rowsH]
      ext i j
      have bit := congrArg (fun w : List (List Bool) =>
        ((w[i.val]?).getD [])[j.val]?.getD false) identicalRows
      simpa [rowsG, rowsH, i.isLt, j.isLt] using bit
    rwa [equal]
  · intro vig
    exact ⟨n, G, adj, rfl, vig⟩

theorem vigLanguage_graphWord {n : ℕ} (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj) :
    vigLanguage (graphWord G adj) ↔ IsVIG G := graphWord_property (fun _ => IsVIG) G adj

theorem eigLanguage_graphWord {n : ℕ} (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj) :
    eigLanguage (graphWord G adj) ↔ IsEIG G := graphWord_property (fun _ => IsEIG) G adj

/-- Serialize a graph by the order of its supplied vertex enumeration. -/
private def label {A V : Type} (vertices : List A) (code : V → A)
    (membership : ∀ a, a ∈ vertices ↔ ∃ x, code x = a) (x : V) : {a // a ∈ vertices} :=
  ⟨code x, (membership _).mpr ⟨x, rfl⟩⟩

private theorem label_bijective {A V : Type} (vertices : List A)
    (code : V → A) (injective : Function.Injective code)
    (membership : ∀ a, a ∈ vertices ↔ ∃ x, code x = a) :
    Function.Bijective (label vertices code membership) := by
  refine ⟨fun x y e => injective (congrArg Subtype.val e), ?_⟩
  intro a
  obtain ⟨x, hx⟩ := (membership a.val).mp a.property
  exact ⟨x, Subtype.ext hx⟩

/-- Reconcile a duplicate-free enumeration of numeric labels with the underlying vertices. -/
noncomputable def enumerationOfCodes {A V : Type} [DecidableEq A] (vertices : List A)
    (nodup : vertices.Nodup) (code : V → A) (injective : Function.Injective code)
    (membership : ∀ a, a ∈ vertices ↔ ∃ x, code x = a) : Fin vertices.length ≃ V :=
  (List.Nodup.getEquiv vertices nodup).trans
    (Equiv.ofBijective _ (label_bijective vertices code injective membership)).symm

theorem enumerationOfCodes_get {A V : Type} [DecidableEq A] (vertices : List A)
    (nodup : vertices.Nodup) (code : V → A) (injective : Function.Injective code)
    (membership : ∀ a, a ∈ vertices ↔ ∃ x, code x = a) (i : Fin vertices.length) :
    code (enumerationOfCodes vertices nodup code injective membership i) = vertices.get i := by
  let e := Equiv.ofBijective _ (label_bijective vertices code injective membership)
  change (e (e.symm (List.Nodup.getEquiv vertices nodup i))).val = vertices.get i
  rw [Equiv.apply_symm_apply]
  rfl

abbrev Promise (d : ℕ) (w : Word) :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj),
    w = graphWord G adj ∧ G.Connected ∧ G.IsBipartite ∧ ∀ x, (G.neighborSet x).ncard ≤ d

/-- The matrix serializer preserves the graph and all the properties used in the hardness promise. -/
theorem encode_spec {A V : Type} (vertices : List A) (adjacent : A → A → Bool)
    (enumeration : Fin vertices.length ≃ V) (G : SimpleGraph V)
    (correct : ∀ i j, adjacent (vertices.get i) (vertices.get j) = true ↔ G.Adj (enumeration i) (enumeration j))
    (d : ℕ) (connected : G.Connected) (bipartite : G.IsBipartite)
    (bounded : ∀ x, (G.neighborSet x).ncard ≤ d) :
    Promise d (encode vertices adjacent) ∧ (vigLanguage (encode vertices adjacent) ↔ IsVIG G) := by
  let H := G.comap enumeration
  let e : H ≃g G := SimpleGraph.Iso.comap enumeration G
  let adjH : DecidableRel H.Adj := fun i j =>
    decidable_of_iff (adjacent (vertices.get i) (vertices.get j) = true) (correct i j)
  have matrix (i j : Fin vertices.length) :
      adjacent (vertices.get i) (vertices.get j) = @decide (H.Adj i j) (adjH i j) := by
    have membership := correct i j
    cases h : adjacent (vertices.get i) (vertices.get j)
    · have absent : ¬ H.Adj i j := fun edge => Bool.false_ne_true (h ▸ membership.mpr edge)
      exact (@decide_eq_false _ (adjH i j) absent).symm
    · exact (@decide_eq_true _ (adjH i j) (membership.mp h)).symm
  have encoding : encode vertices adjacent = graphWord H adjH := by
    simp only [encode, graphWord, List.flatMap_def, ← List.ofFn_getElem_eq_map, List.ofFn_const]
    congr 2
    exact congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun j => matrix i j))
  have degrees (x : Fin vertices.length) : (H.neighborSet x).ncard ≤ d := by
    have equal := Nat.card_congr (e.mapNeighborSet x)
    simp only [Nat.card_coe_set_eq] at equal
    exact equal.le.trans (bounded (e x))
  exact ⟨⟨_, H, adjH, encoding, e.connected_iff.mpr connected,
    bipartite.of_hom e.toHom, degrees⟩, by
    rw [encoding, vigLanguage_graphWord, vig_iff_of_iso e]⟩

end RSGPaper.VIGGraphWord

end

-- From Work_EIGNumericRuntime
section

set_option autoImplicit false

namespace RSGPaper.EIGNumericRuntime

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime

theorem widthFuel_length (n : ℕ) : (widthFuel n).length = EIGFormulaData.width n := by
  unfold widthFuel EIGFormulaData.width
  by_cases zero : n = 0
  · simp [zero]
  · rw [if_neg zero, Nat.size_eq_bits_len]
    have upper := Nat.size_le.mpr (Nat.lt_log2_self (n := n))
    have lower := Nat.lt_size.mpr (Nat.log2_self_le zero)
    omega

theorem powerOfTwo_value (digits : List Bool) : powerOfTwo digits = 2 ^ digits.length := by
  induction digits with
  | nil => decide
  | cons b xs ih =>
    change Word.value (false :: (xs.map (fun _ => false) ++ [true])) = 2 ^ (xs.length + 1)
    rw [Word.value_cons, ← powerOfTwo, ih, Nat.pow_succ]
    simp [Nat.mul_comm]

theorem boundedRange_eq (fuel : List Bool) {n : ℕ} (enough : n ≤ fuel.length) :
    boundedRange fuel n = List.range n := by
  simp [boundedRange, List.take_range, Nat.min_eq_left enough]

theorem finRange_vals (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i left right
    simp

theorem budgetPower_length (p : ℕ) (fuel : List Bool) : (budgetPower p fuel).length = fuel.length ^ p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have lengthProduct : (fuel.product (budgetPower p fuel)).length = fuel.length * (budgetPower p fuel).length :=
      List.length_product _ _
    simp [budgetPower, lengthProduct, ih, pow_succ, Nat.mul_comm]

theorem scaleTwo_length (p : ℕ) (fuel : List Bool) : (scaleTwo p fuel).length = 2 ^ p * fuel.length := by
  induction p with
  | zero => simp [scaleTwo]
  | succ p ih => simp only [scaleTwo, List.length_append, ih, pow_succ]; ring

end RSGPaper.EIGNumericRuntime

end

-- From Work_EIGRawData
section

set_option autoImplicit false

namespace RSGPaper.EIGRawData

open OAI.MetricKMedian.Binary.Automatic
open RSGRecognition EIGNumericRuntime
open VIGSATParser (Clauses Triple toFormula toClause)

theorem occurrences_eq (cs : Clauses) : occurrences cs = EIGFormulaData.occurrences (toFormula cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change literalIds c ++ occurrences cs = (List.ofFn (toClause c)).map Prod.fst ++ _
    have displayed : List.ofFn (toClause c) = [c.1, c.2.1, c.2.2] := by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
      rfl
    rw [displayed, ih]
    rfl

theorem variable_width (cs : Clauses) : (varFuel cs).length = EIGFormulaData.variableBits (toFormula cs) := by
  rw [varFuel, widthFuel_length, occurrences_eq]
  rfl

theorem row_width (cs : Clauses) : (rowFuel cs).length = EIGFormulaData.rowBits (toFormula cs) := by
  simp [rowFuel, widthFuel_length, EIGFormulaData.rowBits, toFormula]

theorem position_width (cs : Clauses) :
    (positionFuel cs).length = (EIGFormulaData.variableBits (toFormula cs) + 1) + EIGFormulaData.rowBits (toFormula cs) := by
  simp only [positionFuel, List.length_append, List.length_cons, variable_width, row_width]
  omega

theorem dataBit_correct (cs : Clauses)
    (row : Fin (2 ^ EIGFormulaData.rowBits (toFormula cs)))
    (v : Fin (2 ^ EIGFormulaData.variableBits (toFormula cs))) (s : Bool) :
    dataBit cs row.val v.val s = EIGFormulaData.data (toFormula cs) row v s := by
  unfold dataBit EIGFormulaData.data EIGIncidence.incidence
  rw [show (toFormula cs)[row.val]? = cs[row.val]?.map toClause by simp [toFormula]]
  by_cases h : row.val < cs.length
  · rw [if_pos h, List.getElem?_eq_getElem h]
    change _ = decide (∃ i : Fin 3, EIGFormulaData.encode (toFormula cs) (toClause cs[row.val] i).1 = v ∧
      (toClause cs[row.val] i).2 = s)
    have test (c : Literal) : matchesLiteral (occurrences cs) v.val s c = true ↔
        EIGFormulaData.encode (toFormula cs) c.1 = v ∧ c.2 = s := by
      simp [matchesLiteral, variableOrdinal, occurrences_eq, EIGFormulaData.encode, Fin.ext_iff]
    have finite (P : Fin 3 → Prop) : (∃ i : Fin 3, P i) ↔ P 0 ∨ P 1 ∨ P 2 := by
      constructor
      · rintro ⟨i, has⟩
        fin_cases i
        · exact Or.inl has
        · exact Or.inr (Or.inl has)
        · exact Or.inr (Or.inr has)
      · rintro (p | q | r)
        · exact ⟨0, p⟩
        · exact ⟨1, q⟩
        · exact ⟨2, r⟩
    have toBool : ∀ a b : Bool, (a = true ↔ b = true) → a = b := by decide
    apply toBool
    simp only [Option.getD_some, Bool.or_eq_true, test, decide_eq_true_eq, finite, or_assoc]
    rfl
  · rw [if_neg h, List.getElem?_eq_none (Nat.le_of_not_gt h)]
    have law : ∀ a b : Bool, (a = true ↔ b = true) → a = b := by decide
    apply law
    change decide (v.val = 0) = true ↔ decide (v = EIGFormulaData.padding (toFormula cs)) = true
    rw [decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩

end RSGPaper.EIGRawData

end

-- From Work_EIGAmbientLabel
section

set_option autoImplicit false

namespace RSGPaper.EIGAmbientLabel

abbrev Bit := ZMod 2
abbrev Bits (n : ℕ) := Fin n → Bit

private theorem bit_add_self (x : Bit) : x + x = 0 := by
  revert x
  decide

private theorem bits_add_self {n : ℕ} (x : Bits n) : x + x = 0 :=
  funext fun i => bit_add_self (x i)

def twiceBit : Bit →+ ZMod 4 where
  toFun b := if b = 0 then 0 else 2
  map_zero' := rfl
  map_add' := by decide

def parity : ZMod 4 →+ Bit where
  toFun y := (y.val : Bit)
  map_zero' := rfl
  map_add' := by decide

@[simp] theorem parity_twiceBit (b : Bit) : parity (twiceBit b) = 0 := by
  revert b
  decide

theorem add_self_y (y : ZMod 4) : y + y = twiceBit (parity y) := by
  revert y
  decide

theorem twiceBit_add_self (b : Bit) : twiceBit b + twiceBit b = 0 := by
  rw [← map_add, bit_add_self, map_zero]

theorem twiceBit_injective : Function.Injective twiceBit := by decide

/-- Only additivity in the two arguments is used by the label group. -/
structure Bilinear (W Z : Type) [AddCommGroup W] [AddCommGroup Z] where
  value : W → W → Z
  add_left : ∀ x y z, value (x + y) z = value x z + value y z
  add_right : ∀ x y z, value x (y + z) = value x y + value x z

@[simp] theorem Bilinear.zero_left {W Z : Type} [AddCommGroup W] [AddCommGroup Z]
    (B : Bilinear W Z) (x : W) : B.value 0 x = 0 := by
  have h := B.add_left 0 0 x
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

@[simp] theorem Bilinear.zero_right {W Z : Type} [AddCommGroup W] [AddCommGroup Z]
    (B : Bilinear W Z) (x : W) : B.value x 0 = 0 := by
  have h := B.add_right x 0 0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

structure Rule (w z : ℕ) where
  flags : Bilinear (Bits w) (Bits z)
  output : Bilinear (Bits w) Bit

@[ext] structure Label {w z : ℕ} (rule : Rule w z) (taps : ℕ) where
  bits : Bits w
  tap : Bits taps
  y : ZMod 4
  flags : Bits z

variable {w z d : ℕ} {R : Rule w z}

private def product (a b : Label R d) : Label R d :=
  ⟨a.bits + b.bits, a.tap + b.tap, a.y + b.y + twiceBit (R.output.value a.bits b.bits),
    a.flags + b.flags + R.flags.value a.bits b.bits⟩

private def identity : Label R d := ⟨0, 0, 0, 0⟩

private def inverse (a : Label R d) : Label R d :=
  ⟨a.bits, a.tap, -a.y - twiceBit (R.output.value a.bits a.bits),
    a.flags + R.flags.value a.bits a.bits⟩

instance : Group (Label R d) where
  mul := product
  one := identity
  inv := inverse
  mul_assoc a b c := by
    apply Label.ext
    · exact add_assoc a.bits b.bits c.bits
    · exact add_assoc a.tap b.tap c.tap
    · change (a.y + b.y + twiceBit (R.output.value a.bits b.bits)) + c.y +
          twiceBit (R.output.value (a.bits + b.bits) c.bits) =
        a.y + (b.y + c.y + twiceBit (R.output.value b.bits c.bits)) +
          twiceBit (R.output.value a.bits (b.bits + c.bits))
      rw [R.output.add_left, R.output.add_right, map_add, map_add]
      abel
    · change (a.flags + b.flags + R.flags.value a.bits b.bits) + c.flags +
          R.flags.value (a.bits + b.bits) c.bits =
        a.flags + (b.flags + c.flags + R.flags.value b.bits c.bits) +
          R.flags.value a.bits (b.bits + c.bits)
      rw [R.flags.add_left, R.flags.add_right]
      abel
  one_mul a := by
    apply Label.ext
    · exact zero_add a.bits
    · exact zero_add a.tap
    · change 0 + a.y + twiceBit (R.output.value 0 a.bits) = a.y
      simp
    · change 0 + a.flags + R.flags.value 0 a.bits = a.flags
      simp
  mul_one a := by
    apply Label.ext
    · exact add_zero a.bits
    · exact add_zero a.tap
    · change a.y + 0 + twiceBit (R.output.value a.bits 0) = a.y
      simp
    · change a.flags + 0 + R.flags.value a.bits 0 = a.flags
      simp
  inv_mul_cancel a := by
    apply Label.ext
    · exact bits_add_self _
    · exact bits_add_self _
    · change -a.y - twiceBit (R.output.value a.bits a.bits) + a.y +
        twiceBit (R.output.value a.bits a.bits) = 0
      abel
    · change a.flags + R.flags.value a.bits a.bits + a.flags + R.flags.value a.bits a.bits = 0
      calc
        _ = (a.flags + a.flags) + (R.flags.value a.bits a.bits + R.flags.value a.bits a.bits) := by abel
        _ = 0 := by simp only [bits_add_self, add_zero]

@[simp] theorem mul_bits (a b : Label R d) : (a * b).bits = a.bits + b.bits := rfl
@[simp] theorem mul_tap (a b : Label R d) : (a * b).tap = a.tap + b.tap := rfl
@[simp] theorem mul_y (a b : Label R d) :
    (a * b).y = a.y + b.y + twiceBit (R.output.value a.bits b.bits) := rfl
@[simp] theorem mul_flags (a b : Label R d) :
    (a * b).flags = a.flags + b.flags + R.flags.value a.bits b.bits := rfl

@[simp] theorem mul_parity (a b : Label R d) :
    parity (a * b).y = parity a.y + parity b.y := by simp

def central (tap : Bits d) (y : ZMod 4) (flags : Bits z) : Label R d := ⟨0, tap, y, flags⟩

theorem central_commutes (a b : Label R d) (h : a.bits = 0) : Commute a b := by
  change a * b = b * a
  apply Label.ext <;> simp [h, add_comm]

theorem square_eq (a : Label R d) : a ^ 2 =
    central 0 (twiceBit (parity a.y + R.output.value a.bits a.bits)) (R.flags.value a.bits a.bits) := by
  rw [pow_two]
  apply Label.ext
  · exact bits_add_self _
  · exact bits_add_self _
  · simp only [mul_y, central, add_self_y, map_add]
  · simp [central, bits_add_self]

/-- Multiplying the two labels at a position uses the common form values and adds their tap fields. -/
theorem two_half_product (a b : Label R d) (wEqual : b.bits = a.bits)
    (yEqual : b.y = a.y) (zEqual : b.flags = a.flags) :
    a * b = central (a.tap + b.tap)
      (twiceBit (parity a.y + R.output.value a.bits a.bits)) (R.flags.value a.bits a.bits) := by
  apply Label.ext
  · simp only [mul_bits, wEqual, central, bits_add_self]
  · rfl
  · simp only [mul_y, wEqual, yEqual, central, add_self_y, map_add]
  · simp only [mul_flags, wEqual, zEqual, central, bits_add_self, zero_add]

/-- The half-swap correction shifts the parity equation and leaves the other tests unchanged. -/
theorem corrected_half_product (a b : Label R d) (wEqual : b.bits = a.bits)
    (yEqual : b.y = a.y) (zEqual : b.flags = a.flags) (syndrome : Bit) :
    (central 0 (twiceBit syndrome) 0 : Label R d) * (a * b) =
      central (a.tap + b.tap)
        (twiceBit (syndrome + (parity a.y + R.output.value a.bits a.bits)))
        (R.flags.value a.bits a.bits) := by
  rw [two_half_product a b wEqual yEqual zEqual]
  apply Label.ext
  · simp [central]
  · simp [central]
  · simp [central, map_add]
  · simp [central]

theorem corrected_half_product_eq_one (a b : Label R d) (wEqual : b.bits = a.bits)
    (yEqual : b.y = a.y) (zEqual : b.flags = a.flags) (syndrome : Bit) :
    (central 0 (twiceBit syndrome) 0 : Label R d) * (a * b) = 1 ↔
      a.tap + b.tap = 0 ∧
        syndrome + (parity a.y + R.output.value a.bits a.bits) = 0 ∧ R.flags.value a.bits a.bits = 0 := by
  rw [corrected_half_product a b wEqual yEqual zEqual]
  constructor
  · intro h
    have taps : a.tap + b.tap = 0 := congrArg Label.tap h
    have y : twiceBit (syndrome + (parity a.y + R.output.value a.bits a.bits)) = 0 := congrArg Label.y h
    have flag : R.flags.value a.bits a.bits = 0 := congrArg Label.flags h
    refine ⟨taps, twiceBit_injective ?_, flag⟩
    rwa [map_zero]
  · rintro ⟨taps, parityCondition, flag⟩
    apply Label.ext
    · rfl
    · exact taps
    · change twiceBit (syndrome + (parity a.y + R.output.value a.bits a.bits)) = 0
      rw [parityCondition, map_zero]
    · exact flag

theorem fourth_eq_one (a : Label R d) : a ^ 4 = 1 := by
  let t := parity a.y + R.output.value a.bits a.bits
  let flag := R.flags.value a.bits a.bits
  let c : Label R d := central 0 (twiceBit t) flag
  calc
    a ^ 4 = (a ^ 2) ^ 2 := pow_mul a 2 2
    _ = c ^ 2 := congrArg (fun b : Label R d => b ^ 2) (square_eq a)
    _ = 1 := by
      rw [pow_two]
      apply Label.ext
      · exact bits_add_self _
      · exact bits_add_self _
      · change twiceBit t + twiceBit t + twiceBit (R.output.value 0 0) = 0
        simp [twiceBit_add_self]
      · change flag + flag + R.flags.value 0 0 = 0
        simp [bits_add_self]

end RSGPaper.EIGAmbientLabel

end

-- From Work_EIGOrderedClosure
section

set_option autoImplicit false

namespace RSGPaper.EIGOrderedClosure

/-- A permutation belongs to the ordered-pair closure when the image of every ordered pair
can be realized by one permutation of the original group. -/
def closure {X : Type} (A : Subgroup (Equiv.Perm X)) : Subgroup (Equiv.Perm X) where
  carrier := {f | ∀ x y, ∃ a ∈ A, a x = f x ∧ a y = f y}
  one_mem' := fun x y => ⟨1, A.one_mem, rfl, rfl⟩
  mul_mem' {f g} hf hg := by
    intro x y
    obtain ⟨a, ha, ax, ay⟩ := hg x y
    obtain ⟨b, hb, bx, by'⟩ := hf (g x) (g y)
    exact ⟨b * a, A.mul_mem hb ha,
      (congrArg b ax).trans bx, (congrArg b ay).trans by'⟩
  inv_mem' {f} hf := by
    intro x y
    obtain ⟨a, ha, ax, ay⟩ := hf (f.symm x) (f.symm y)
    refine ⟨a⁻¹, A.inv_mem ha, ?_, ?_⟩
    · change a.symm x = f.symm x
      exact a.symm_apply_eq.mpr (ax.trans (f.apply_symm_apply x)).symm
    · change a.symm y = f.symm y
      exact a.symm_apply_eq.mpr (ay.trans (f.apply_symm_apply y)).symm

theorem le_closure {X : Type} (A : Subgroup (Equiv.Perm X)) : A ≤ closure A :=
  fun f member x y => ⟨f, member, rfl, rfl⟩

def leftAt {I L : Type} [Group L] (a : I → L) : Equiv.Perm (I × L) where
  toFun x := (x.1, a x.1 * x.2)
  invFun x := (x.1, (a x.1)⁻¹ * x.2)
  left_inv x := Prod.ext rfl (by simp [← mul_assoc])
  right_inv x := Prod.ext rfl (by simp [← mul_assoc])

@[simp] theorem leftAt_apply {I L : Type} [Group L] (a : I → L) (x : I × L) :
    leftAt a x = (x.1, a x.1 * x.2) := rfl

/-- Pairwise restrictions characterize a subgroup of label tuples. -/
def PairClosed {I L : Type} [Group L] (P : Subgroup (I → L)) : Prop :=
  ∀ w : I → L, (∀ i j, ∃ p ∈ P, p i = w i ∧ p j = w j) → w ∈ P

theorem pairClosed_of_pair_tests {I L : Type} [Group L] (P : Subgroup (I → L))
    (test : I → I → L → L → Prop)
    (membership : ∀ w : I → L, w ∈ P ↔ ∀ i j, test i j (w i) (w j)) : PairClosed P := by
  intro w localWitness
  apply (membership w).mpr
  intro i j
  obtain ⟨p, allowed, left, right⟩ := localWitness i j
  have h := (membership p).mp allowed i j
  rwa [left, right] at h

def TranslatesPositions {I L : Type} [Group I] (A : Subgroup (Equiv.Perm (I × L))) : Prop :=
  ∀ f ∈ A, ∃ d : I, ∀ x : I × L, (f x).1 = d * x.1

def IsPositionKernel {I L : Type} [Group L]
    (A : Subgroup (Equiv.Perm (I × L))) (P : Subgroup (I → L)) : Prop :=
  (∀ g ∈ A, (∀ x : I × L, (g x).1 = x.1) → ∃ p ∈ P, g = leftAt p) ∧
    (∀ p ∈ P, leftAt p ∈ A)

/-- If the position action consists of regular translations and the position kernel is
given by pairwise constraints, the action is closed on ordered pairs. -/
theorem closed_of_pairClosed_kernel {I L : Type} [Group I] [Group L]
    (A : Subgroup (Equiv.Perm (I × L))) (P : Subgroup (I → L))
    (translations : TranslatesPositions A) (kernel : IsPositionKernel A P) (pair : PairClosed P) :
    closure A = A := by
  apply le_antisymm _ (le_closure A)
  intro f inClosure
  let origin : I × L := (1, 1)
  have matchPair (x y : I × L) :
      ∃ a ∈ A, a x = f x ∧ a y = f y := inClosure x y
  have fShift (x : I × L) : (f x).1 = (f origin).1 * x.1 := by
    obtain ⟨b, hb, start, end_⟩ := matchPair origin x
    obtain ⟨d, moves⟩ := translations b hb
    have dAtOrigin : (f origin).1 = d := by
      rw [← start, moves]
      simp [origin]
    rw [← end_, moves, dAtOrigin]
  obtain ⟨a, inA, atOrigin, _⟩ := matchPair origin origin
  obtain ⟨d, movesA⟩ := translations a inA
  let g := a⁻¹ * f
  have inClosed : g ∈ closure A :=
    (closure A).mul_mem ((closure A).inv_mem (le_closure A inA)) inClosure
  have dSame : (f origin).1 = d := by
    rw [← atOrigin, movesA]
    simp [origin]
  have posFixed (x : I × L) : (g x).1 = x.1 := by
    apply mul_left_cancel (a := d)
    have fg : a (g x) = f x := by
      change a (a.symm (f x)) = f x
      exact a.apply_symm_apply _
    have positions := congrArg Prod.fst fg
    rw [movesA, fShift, dSame] at positions
    exact positions
  have realize (x y : I × L) :
      ∃ p ∈ P, leftAt p x = g x ∧ leftAt p y = g y := by
    obtain ⟨b, member, atX, atY⟩ :=
      (show ∀ x y, ∃ b ∈ A, b x = g x ∧ b y = g y from inClosed) x y
    obtain ⟨d', move⟩ := translations b member
    have h : d' * x.1 = 1 * x.1 := by
      rw [one_mul, ← move, atX, posFixed]
    have idShift : d' = 1 := mul_right_cancel h
    have fixesAll (z : I × L) : (b z).1 = z.1 := by rw [move, idShift, one_mul]
    obtain ⟨p, inP, rfl⟩ := kernel.1 b member fixesAll
    exact ⟨p, inP, atX, atY⟩
  let w (i : I) : L := (g (i, 1)).2
  have membership : w ∈ P := pair w (fun i j => by
    obtain ⟨p, inP, x, y⟩ := realize (i, 1) (j, 1)
    refine ⟨p, inP, ?_, ?_⟩
    · simpa [w] using congrArg Prod.snd x
    · simpa [w] using congrArg Prod.snd y)
  have gEq : g = leftAt w := by
    apply Equiv.ext
    rintro ⟨i, l⟩
    obtain ⟨p, _, x, y⟩ := realize (i, 1) (i, l)
    have localEq : p i = w i := by simpa [w] using congrArg Prod.snd x
    rw [← y, leftAt_apply, leftAt_apply, localEq]
  have gMember : g ∈ A := by
    rw [gEq]
    exact kernel.2 w membership
  have both := A.mul_mem inA gMember
  change a * (a⁻¹ * f) ∈ A at both
  simpa [← mul_assoc] using both

/-- Translations across positions and surjective local kernel projections give a transitive action. -/
theorem transitive_of_positions_and_projections {I L : Type} [Group L]
    (A : Subgroup (Equiv.Perm (I × L))) (P : Subgroup (I → L))
    (positions : ∀ x y : I × L, ∃ a ∈ A, (a x).1 = y.1)
    (localAction : ∀ p ∈ P, leftAt p ∈ A)
    (surjects : ∀ (i : I) (c : L), ∃ p ∈ P, p i = c) :
    ∀ x y : I × L, ∃ a ∈ A, a x = y := by
  intro x y
  obtain ⟨a, inA, base⟩ := positions x y
  obtain ⟨p, inP, label⟩ := surjects (a x).1 (y.2 * ((a x).2)⁻¹)
  refine ⟨leftAt p * a, A.mul_mem (localAction p inP) inA, ?_⟩
  change leftAt p (a x) = y
  exact Prod.ext base (by change p (a x).1 * (a x).2 = y.2; rw [label]; simp)

def twistedSwap {X : Type} (f : Equiv.Perm X) : Equiv.Perm (X × X) where
  toFun p := (f p.2, f.symm p.1)
  invFun p := (f p.2, f.symm p.1)
  left_inv p := Prod.ext (f.apply_symm_apply p.1) (f.symm_apply_apply p.2)
  right_inv p := Prod.ext (f.apply_symm_apply p.1) (f.symm_apply_apply p.2)

theorem twistedSwap_square {X : Type} (f : Equiv.Perm X) : twistedSwap f * twistedSwap f = 1 :=
  Equiv.ext fun p => (twistedSwap f).left_inv p

theorem twistedSwap_exchanges {X : Type} (f : Equiv.Perm X) {a b : X × X}
    (first : f b.2 = a.1) (second : f a.2 = b.1) :
    twistedSwap f a = b ∧ twistedSwap f b = a :=
  ⟨Prod.ext second (f.symm_apply_eq.mpr first.symm), Prod.ext first (f.symm_apply_eq.mpr second.symm)⟩

end RSGPaper.EIGOrderedClosure

end

-- From Work_EIGSyndrome
section

set_option autoImplicit false

namespace RSGPaper.EIGSyndrome

open Finset
open scoped BigOperators

abbrev Bit := ZMod 2
abbrev Pair := Bit × Bit
abbrev Position (k : ℕ) := Fin k → Pair
abbrev Corner (k : ℕ) := Fin k → Bool
abbrev Array (k : ℕ) := Position k → Bit

theorem bit_add_self (x : Bit) : x + x = 0 := by revert x; decide

def mark (second : Bool) : Pair := if second then (0, 1) else (1, 0)

theorem mark_injective : Function.Injective mark := by
  intro a b h
  cases a <;> cases b <;> simp_all [mark]

theorem mark_ne_zero (b : Bool) : mark b ≠ 0 := by
  revert b
  decide

def cornerPosition {k : ℕ} (c : Corner k) : Position k := fun j => mark (c j)

theorem cornerPosition_injective {k : ℕ} : Function.Injective (cornerPosition (k := k)) := by
  intro a b equal
  funext j
  exact mark_injective (congrFun equal j)

def direction {k : ℕ} (i : Fin k) (second : Bool) : Position k :=
  fun j => if j = i then mark second else 0

def chosenBit (second : Bool) (entry : Pair) : Bit := if second then entry.2 else entry.1

theorem chosenBit_mark (b c : Bool) : chosenBit b (mark c) = if b = c then 1 else 0 := by
  revert b c
  decide

def weight {k : ℕ} (c : Corner k) (p : Position k) : Bit := ∏ j, chosenBit (c j) (p j)

theorem weight_zero_pair {k : ℕ} (c : Corner k) (p : Position k) (j : Fin k) (zero : p j = 0) :
    weight c p = 0 := by
  unfold weight
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [zero]
  cases c j <;> rfl

theorem weight_corner {k : ℕ} (c d : Corner k) :
    weight c (cornerPosition d) = if c = d then 1 else 0 := by
  classical
  by_cases equal : c = d
  · subst d
    simp [weight, cornerPosition, chosenBit_mark]
  · rw [if_neg equal]
    have differs : ∃ j : Fin k, c j ≠ d j := by
      by_contra! same
      exact equal (funext same)
    obtain ⟨j, different⟩ := differs
    unfold weight
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [cornerPosition, chosenBit_mark, different]

def project (k : ℕ) : Array k →ₗ[Bit] (Corner k → Bit) where
  toFun f c := ∑ p, f p * weight c p
  map_add' f g := by
    funext c
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' b f := by
    funext c
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

@[simp] theorem project_apply {k : ℕ} (f : Array k) (c : Corner k) :
    project k f c = ∑ p, f p * weight c p := rfl

/-- For arrays vanishing away from the corners and zero-pair positions, the projection
reads the actual coefficient at a corner. -/
theorem project_reads_corner {k : ℕ} (f : Array k)
    (vanishes : ∀ p, (∀ j, p j ≠ 0) → (¬ ∃ c, p = cornerPosition c) → f p = 0)
    (c : Corner k) : project k f c = f (cornerPosition c) := by
  classical
  rw [project_apply, Finset.sum_eq_single (cornerPosition c)]
  · simp [weight_corner]
  · intro p _ different
    by_cases zero : ∃ j, p j = 0
    · obtain ⟨j, h⟩ := zero
      rw [weight_zero_pair c p j h, mul_zero]
    · by_cases corner : ∃ d, p = cornerPosition d
      · obtain ⟨d, rfl⟩ := corner
        have unequal : c ≠ d := fun same => different (congrArg cornerPosition same.symm)
        rw [weight_corner, if_neg unequal, mul_zero]
      · rw [vanishes p (fun j h => zero ⟨j, h⟩) corner, zero_mul]
  · simp

def shift {k : ℕ} (a : Position k) : Array k →ₗ[Bit] Array k where
  toFun f p := f (p + a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def difference {k : ℕ} (a : Position k) : Array k →ₗ[Bit] Array k :=
  LinearMap.id + shift a

@[simp] theorem shift_apply {k : ℕ} (a : Position k) (f : Array k) (p : Position k) :
    shift a f p = f (p + a) := rfl

@[simp] theorem difference_apply {k : ℕ} (a : Position k) (f : Array k) (p : Position k) :
    difference a f p = f p + f (p + a) := rfl

theorem difference_commutes {k : ℕ} (a b : Position k) (f : Array k) :
    difference a (difference b f) = difference b (difference a f) := by
  funext p
  simp only [difference_apply]
  rw [show p + a + b = p + b + a by abel]
  abel

theorem weight_shift_unselected {k : ℕ} (c : Corner k) (j : Fin k) (p : Position k) :
    weight c (p + direction j (!(c j))) = weight c p := by
  unfold weight
  apply Finset.prod_congr rfl
  intro i _
  by_cases equal : i = j
  · subst i
    cases h : c j <;> simp [direction, chosenBit, mark, h]
  · simp [direction, equal]

private theorem project_shift {k : ℕ} (c : Corner k) (a : Position k)
    (preserves : ∀ p, weight c (p + a) = weight c p) (f : Array k) :
    project k (shift a f) c = project k f c := by
  rw [project_apply, project_apply]
  calc
    _ = ∑ p, f (p + a) * weight c (p + a) := by simp only [shift_apply, preserves]
    _ = ∑ p, f p * weight c p := Equiv.sum_comp (Equiv.addRight a) (fun p => f p * weight c p)

theorem project_difference_unselected {k : ℕ} (c : Corner k) (j : Fin k) (f : Array k) :
    project k (difference (direction j (!(c j))) f) c = 0 := by
  change project k (f + shift (direction j (!(c j))) f) c = 0
  rw [map_add, Pi.add_apply, project_shift c _ (weight_shift_unselected c j)]
  exact bit_add_self _

/-- The four-term rectangle operator is the paper's multiplication by the syndrome. -/
def syndrome (k : ℕ) : Array k →ₗ[Bit] Array k :=
  ∑ j : Fin k, (difference (direction j false)).comp (difference (direction j true))

theorem syndrome_apply {k : ℕ} (f : Array k) :
    syndrome k f = ∑ j : Fin k, difference (direction j false) (difference (direction j true) f) := by
  simp [syndrome, LinearMap.sum_apply]

theorem project_syndrome {k : ℕ} (f : Array k) : project k (syndrome k f) = 0 := by
  funext c
  rw [syndrome_apply, map_sum]
  simp only [Finset.sum_apply, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro j _
  cases h : c j
  · rw [difference_commutes]
    simpa only [h, Bool.not_false] using
      project_difference_unselected c j (difference (direction j false) f)
  · simpa only [h, Bool.not_true] using
      project_difference_unselected c j (difference (direction j true) f)

end RSGPaper.EIGSyndrome

end

-- From Work_EIGKernel
section

set_option autoImplicit false

namespace RSGPaper.EIGKernel

open EIGAmbientLabel EIGOrderedClosure
open EIGSyndrome (Position syndrome)
open scoped BigOperators

abbrev Site (k : ℕ) := Position k × Bit

/-- A weighted list of translates realizing the syndrome. The origin slot may have weight zero. -/
structure TapLayout (k d : ℕ) where
  offset : Fin d → Position k
  origin : Fin d
  origin_zero : offset origin = 0
  weight : Fin d → Bit
  expands : ∀ (a : EIGSyndrome.Array k) (p : Position k),
    syndrome k a p = ∑ i, weight i * a (p + offset i)

/-- A homogeneous linear check involving two positions in the same half. -/
structure Wire (k w : ℕ) where
  offset : Position k
  test : (Bits w × Bits w) →ₗ[Bit] Bit

variable {k w z d : ℕ} {R : Rule w z}

def tapSum (T : TapLayout k d) (a : Bits d) : Bit := ∑ i, T.weight i * a i

@[simp] theorem tapSum_zero (T : TapLayout k d) : tapSum T 0 = 0 := by simp [tapSum]

@[simp] theorem tapSum_add (T : TapLayout k d) (a b : Bits d) :
    tapSum T (a + b) = tapSum T a + tapSum T b := by
  simp only [tapSum, Pi.add_apply, mul_add, Finset.sum_add_distrib]

structure Allowed (T : TapLayout k d) (wires : List (Wire k w))
    (g : Site k → Label R d) : Prop where
  bits_agree : ∀ p h j, (g (p, h)).bits = (g (p, j)).bits
  y_agree : ∀ p h j, (g (p, h)).y = (g (p, j)).y
  flags_agree : ∀ p h j, (g (p, h)).flags = (g (p, j)).flags
  wire_zero : ∀ wire ∈ wires, ∀ p h,
    wire.test ((g (p, h)).bits, (g (p + wire.offset, h)).bits) = 0
  tap_reads : ∀ p h i, (g (p, h)).tap i = (g (p + T.offset i, h)).tap T.origin
  parity_eq : ∀ p h, parity (g (p, h)).y = tapSum T (g (p, h)).tap

theorem allowed_one (T : TapLayout k d) (wires : List (Wire k w)) :
    Allowed T wires (1 : Site k → Label R d) := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, fun _ _ _ => rfl, ?_⟩
  · intro wire _ p h
    change wire.test 0 = 0
    exact map_zero _
  · intro p h
    change parity 0 = tapSum T 0
    simp

theorem Allowed.mul {T : TapLayout k d} {wires : List (Wire k w)}
    {g b : Site k → Label R d} (hg : Allowed T wires g) (hb : Allowed T wires b) :
    Allowed T wires (g * b) := by
  constructor
  · intro p h j
    simp only [Pi.mul_apply, mul_bits, hg.bits_agree p h j, hb.bits_agree p h j]
  · intro p h j
    simp only [Pi.mul_apply, mul_y, hg.y_agree p h j, hb.y_agree p h j,
      hg.bits_agree p h j, hb.bits_agree p h j]
  · intro p h j
    simp only [Pi.mul_apply, mul_flags, hg.flags_agree p h j, hb.flags_agree p h j,
      hg.bits_agree p h j, hb.bits_agree p h j]
  · intro wire member p h
    change wire.test (((g (p, h)).bits, (g (p + wire.offset, h)).bits) +
      ((b (p, h)).bits, (b (p + wire.offset, h)).bits)) = 0
    rw [map_add, hg.wire_zero wire member p h, hb.wire_zero wire member p h, add_zero]
  · intro p h i
    simp only [Pi.mul_apply, mul_tap, Pi.add_apply, hg.tap_reads p h i, hb.tap_reads p h i]
  · intro p h
    simp only [Pi.mul_apply, mul_parity, mul_tap, tapSum_add, hg.parity_eq, hb.parity_eq]

def kernel (T : TapLayout k d) (wires : List (Wire k w)) : Subgroup (Site k → Label R d) where
  carrier := {g | Allowed T wires g}
  one_mem' := allowed_one T wires
  mul_mem' := Allowed.mul
  inv_mem' {g} hg := by
    change Allowed T wires g at hg
    change Allowed T wires g⁻¹
    have fourth : g ^ 4 = 1 := funext fun i => fourth_eq_one (g i)
    have inverse : g⁻¹ = (g * g) * g := by
      apply mul_right_cancel (b := g)
      rw [inv_mul_cancel]
      simpa only [pow_succ, pow_zero, one_mul] using fourth.symm
    rw [inverse]
    exact (hg.mul hg).mul hg

theorem kernel_pairClosed (T : TapLayout k d) (wires : List (Wire k w)) :
    PairClosed (kernel (R := R) T wires) := by
  intro g pair
  change Allowed T wires g
  constructor
  · intro p h j
    obtain ⟨b, allowed, left, right⟩ := pair (p, h) (p, j)
    have eq := (show Allowed T wires b from allowed).bits_agree p h j
    rwa [left, right] at eq
  · intro p h j
    obtain ⟨b, allowed, left, right⟩ := pair (p, h) (p, j)
    have eq := (show Allowed T wires b from allowed).y_agree p h j
    rwa [left, right] at eq
  · intro p h j
    obtain ⟨b, allowed, left, right⟩ := pair (p, h) (p, j)
    have eq := (show Allowed T wires b from allowed).flags_agree p h j
    rwa [left, right] at eq
  · intro wire member p h
    obtain ⟨b, allowed, left, right⟩ := pair (p, h) (p + wire.offset, h)
    have eq := (show Allowed T wires b from allowed).wire_zero wire member p h
    rwa [left, right] at eq
  · intro p h i
    obtain ⟨b, allowed, left, right⟩ := pair (p, h) (p + T.offset i, h)
    have eq := (show Allowed T wires b from allowed).tap_reads p h i
    rwa [left, right] at eq
  · intro p h
    obtain ⟨b, allowed, left, _⟩ := pair (p, h) (p, h)
    have eq := (show Allowed T wires b from allowed).parity_eq p h
    rwa [left] at eq

theorem Allowed.translate {T : TapLayout k d} {wires : List (Wire k w)}
    {g : Site k → Label R d} (allowed : Allowed T wires g) (a : Site k) :
    Allowed T wires (fun i => g (i + a)) := by
  constructor
  · intro p h j
    exact allowed.bits_agree (p + a.1) (h + a.2) (j + a.2)
  · intro p h j
    exact allowed.y_agree (p + a.1) (h + a.2) (j + a.2)
  · intro p h j
    exact allowed.flags_agree (p + a.1) (h + a.2) (j + a.2)
  · intro wire member p h
    have shift : p + wire.offset + a.1 = p + a.1 + wire.offset := by abel
    change wire.test ((g (p + a.1, h + a.2)).bits,
      (g (p + wire.offset + a.1, h + a.2)).bits) = 0
    rw [shift]
    exact allowed.wire_zero wire member (p + a.1) (h + a.2)
  · intro p h i
    have shift : p + T.offset i + a.1 = p + a.1 + T.offset i := by abel
    change (g (p + a.1, h + a.2)).tap i = (g (p + T.offset i + a.1, h + a.2)).tap T.origin
    rw [shift]
    exact allowed.tap_reads (p + a.1) (h + a.2) i
  · intro p h
    exact allowed.parity_eq (p + a.1) (h + a.2)

theorem Allowed.parity_syndrome {T : TapLayout k d} {wires : List (Wire k w)}
    {g : Site k → Label R d} (allowed : Allowed T wires g) (p : Position k) (h : Bit) :
    parity (g (p, h)).y = syndrome k (fun q => (g (q, h)).tap T.origin) p := by
  rw [allowed.parity_eq, T.expands]
  unfold tapSum
  apply Finset.sum_congr rfl
  intro i _
  rw [allowed.tap_reads p h i]

end RSGPaper.EIGKernel

end

-- From Work_EIGQuadraticGates
section

set_option autoImplicit false

namespace RSGPaper.EIGQuadraticGates

open EIGAmbientLabel

/-- Each gate is checked by a homogeneous quadratic equation in the local label. -/
inductive Gate (w : ℕ) where
  | and (result left right : Fin w)
  | xor (result left right : Fin w)
  | zero (bit : Fin w)

def gateValue {w : ℕ} (marker : Fin w) (gate : Gate w) (a b : Bits w) : Bit :=
  match gate with
  | .and r s t => a marker * b r + a s * b t
  | .xor r s t => a marker * (b r + b s + b t)
  | .zero r => a marker * b r

def gateBilinear {w : ℕ} (marker : Fin w) (gate : Gate w) : Bilinear (Bits w) Bit where
  value := gateValue marker gate
  add_left a b c := by
    cases gate <;> simp only [gateValue, Pi.add_apply] <;> ring
  add_right a b c := by
    cases gate <;> simp only [gateValue, Pi.add_apply] <;> ring

def gateRule {w z : ℕ} (marker out : Fin w) (gates : Fin z → Gate w) : Rule w z where
  flags :=
    { value := fun a b i => gateValue marker (gates i) a b
      add_left := fun a b c => funext fun i => (gateBilinear marker (gates i)).add_left a b c
      add_right := fun a b c => funext fun i => (gateBilinear marker (gates i)).add_right a b c }
  output :=
    { value := fun a b => a marker * b out
      add_left := fun _ _ _ => add_mul _ _ _
      add_right := fun _ _ _ => mul_add _ _ _ }

def Holds {w : ℕ} (a : Bits w) : Gate w → Prop
  | .and r s t => a r = a s * a t
  | .xor r s t => a r = a s + a t
  | .zero r => a r = 0

theorem add_eq_zero_iff (a b : Bit) : a + b = 0 ↔ a = b := by revert a b; decide

theorem gate_diagonal_iff {w : ℕ} (marker : Fin w) (a : Bits w) (marked : a marker = 1)
    (gate : Gate w) : gateValue marker gate a a = 0 ↔ Holds a gate := by
  cases gate with
  | and r s t => simp [gateValue, Holds, marked, add_eq_zero_iff]
  | xor r s t => simp [gateValue, Holds, marked, add_assoc, add_eq_zero_iff]
  | zero r => simp [gateValue, Holds, marked]

theorem flags_iff {w z : ℕ} (marker out : Fin w) (gates : Fin z → Gate w) (a : Bits w)
    (marked : a marker = 1) :
    (gateRule marker out gates).flags.value a a = 0 ↔ ∀ i, Holds a (gates i) := by
  constructor
  · intro zero i
    exact (gate_diagonal_iff marker a marked (gates i)).mp (congrFun zero i)
  · intro all
    funext i
    exact (gate_diagonal_iff marker a marked (gates i)).mpr (all i)

theorem output_eq {w z : ℕ} (marker out : Fin w) (gates : Fin z → Gate w) (a : Bits w)
    (marked : a marker = 1) : (gateRule marker out gates).output.value a a = a out := by
  change a marker * a out = a out
  rw [marked, one_mul]

end RSGPaper.EIGQuadraticGates

end

-- From Work_EIGGateChains
section

set_option autoImplicit false

namespace RSGPaper.EIGGateChains

open EIGAmbientLabel
open scoped BigOperators

def prefixIndex {n : ℕ} (i : Fin (n + 1)) (j : Fin i.val) : Fin n :=
  ⟨j.val, j.isLt.trans_le (Nat.le_of_lt_succ i.isLt)⟩

def prefixProduct {n : ℕ} (a : Bits n) (i : Fin (n + 1)) : Bit :=
  ∏ j : Fin i.val, a (prefixIndex i j)

def prefixSum {n : ℕ} (a : Bits n) (i : Fin (n + 1)) : Bit :=
  ∑ j : Fin i.val, a (prefixIndex i j)

@[simp] theorem prefixProduct_zero {n : ℕ} (a : Bits n) : prefixProduct a 0 = 1 := by
  simp [prefixProduct]

@[simp] theorem prefixSum_zero {n : ℕ} (a : Bits n) : prefixSum a 0 = 0 := by
  unfold prefixSum
  apply Finset.sum_eq_zero
  intro j _
  exact Fin.elim0 j

theorem prefixProduct_succ {n : ℕ} (a : Bits n) (i : Fin n) :
    prefixProduct a i.succ = prefixProduct a i.castSucc * a i := by
  unfold prefixProduct
  change (∏ j : Fin (i.val + 1), a (prefixIndex i.succ j)) = _
  rw [Fin.prod_univ_castSucc]
  rfl

theorem prefixSum_succ {n : ℕ} (a : Bits n) (i : Fin n) :
    prefixSum a i.succ = prefixSum a i.castSucc + a i := by
  unfold prefixSum
  change (∑ j : Fin (i.val + 1), a (prefixIndex i.succ j)) = _
  rw [Fin.sum_univ_castSucc]
  rfl

theorem product_eq_of_steps {n : ℕ} (a : Bits n) (p : Bits (n + 1)) (start : p 0 = 1)
    (step : ∀ i : Fin n, p i.succ = p i.castSucc * a i) : p = prefixProduct a := by
  funext i
  refine Fin.induction (by simpa using start) (fun j ih => ?_) i
  rw [step j, prefixProduct_succ, ih]

theorem sum_eq_of_steps {n : ℕ} (a : Bits n) (p : Bits (n + 1)) (start : p 0 = 0)
    (step : ∀ i : Fin n, p i.succ = p i.castSucc + a i) : p = prefixSum a := by
  funext i
  refine Fin.induction (by simpa using start) (fun j ih => ?_) i
  rw [step j, prefixSum_succ, ih]

theorem bit_zero_or_one (b : Bit) : b = 0 ∨ b = 1 := by revert b; decide

theorem prefixProduct_one_iff {n : ℕ} (a : Bits n) (i : Fin (n + 1)) :
    prefixProduct a i = 1 ↔ ∀ j : Fin n, j.val < i.val → a j = 1 := by
  constructor
  · intro all j prior
    rcases bit_zero_or_one (a j) with zero | one
    · have bad := Finset.prod_eq_zero (f := fun t : Fin i.val => a (prefixIndex i t))
        (Finset.mem_univ (⟨j.val, prior⟩ : Fin i.val))
        (show a (prefixIndex i ⟨j.val, prior⟩) = 0 from zero)
      exact (zero_ne_one (bad.symm.trans all)).elim
    · exact one
  · intro all
    unfold prefixProduct
    apply Finset.prod_eq_one
    intro j _
    exact all (prefixIndex i j) j.isLt

def firstOne {n : ℕ} (input : Bits n) (i : Fin n) : Bit :=
  prefixProduct (fun j => 1 + input j) i.castSucc * input i

theorem firstOne_iff {n : ℕ} (input : Bits n) (i : Fin n) :
    firstOne input i = 1 ↔ input i = 1 ∧ ∀ j : Fin n, j < i → input j = 0 := by
  have mul : ∀ a b : Bit, a * b = 1 ↔ a = 1 ∧ b = 1 := by decide
  have comp : ∀ a : Bit, 1 + a = 1 ↔ a = 0 := by decide
  rw [firstOne, mul, prefixProduct_one_iff]
  simp only [comp]
  exact and_comm

theorem firstOne_eq_zero {n : ℕ} (input : Bits n) (i : Fin n)
    (off : ¬ (input i = 1 ∧ ∀ j : Fin n, j < i → input j = 0)) : firstOne input i = 0 := by
  rcases bit_zero_or_one (firstOne input i) with zero | one
  · exact zero
  · exact (off ((firstOne_iff input i).mp one)).elim

theorem firstOne_sum_empty {n : ℕ} (input read : Bits n) (zero : ∀ j, input j = 0) :
    prefixSum (fun j => firstOne input j * read j) (Fin.last n) = 0 := by
  unfold prefixSum
  apply Finset.sum_eq_zero
  intro j _
  have off : firstOne input (prefixIndex (Fin.last n) j) = 0 := by
    unfold firstOne
    rw [zero, mul_zero]
  exact show firstOne input (prefixIndex (Fin.last n) j) * read (prefixIndex (Fin.last n) j) = 0 by
    rw [off, zero_mul]

theorem firstOne_sum_selected {n : ℕ} (input read : Bits n) (i : Fin n)
    (on : input i = 1) (earlier : ∀ j : Fin n, j < i → input j = 0) :
    prefixSum (fun j => firstOne input j * read j) (Fin.last n) = read i := by
  unfold prefixSum
  change (∑ j : Fin n, firstOne input j * read j) = read i
  rw [Finset.sum_eq_single i]
  · rw [(firstOne_iff input i).mpr ⟨on, earlier⟩, one_mul]
  · intro j _ distinct
    have notFirst : ¬ (input j = 1 ∧ ∀ t : Fin n, t < j → input t = 0) := by
      rintro ⟨hit, previous⟩
      rcases lt_or_gt_of_ne distinct with lt | gt
      · rw [earlier j lt] at hit
        exact zero_ne_one hit
      · have h := previous i gt
        rw [on] at h
        exact one_ne_zero h
    rw [firstOne_eq_zero input j notFirst, zero_mul]
  · simp

end RSGPaper.EIGGateChains

end

-- From Work_EIGSyndromeExpansion
section

set_option autoImplicit false

namespace RSGPaper.EIGSyndrome

open Finset
open scoped BigOperators

private def localCorner (b : Bool) (p : Pair) : Bit :=
  if p = 0 ∨ p = mark b then 1 else 0

private def localOrigin (p : Pair) : Bit := if p = 0 then 1 else 0

private def localDifference (b : Bool) (f : Pair → Bit) (p : Pair) : Bit :=
  f p + f (p + mark b)

private theorem local_selected_zero : ∀ b p, localDifference b (localCorner b) p = 0 := by decide

private theorem local_rectangle : ∀ b p, localDifference (!b) (localCorner b) p =
    localDifference false (localDifference true localOrigin) p := by decide

def tensor {k : ℕ} (f : Fin k → Pair → Bit) : Array k :=
  fun p => ∏ i, f i (p i)

private theorem tensor_at {k : ℕ} (f : Fin k → Pair → Bit) (p : Position k) (j : Fin k) :
    tensor f p = f j (p j) * ∏ i ∈ Finset.univ.erase j, f i (p i) :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm

theorem difference_tensor {k : ℕ} (f : Fin k → Pair → Bit) (j : Fin k) (b : Bool) :
    difference (direction j b) (tensor f) =
      tensor (Function.update f j (localDifference b (f j))) := by
  funext p
  rw [difference_apply, tensor_at f p j, tensor_at f (p + direction j b) j, tensor_at _ p j]
  have shiftOther :
      (∏ i ∈ Finset.univ.erase j, f i ((p + direction j b) i)) =
        ∏ i ∈ Finset.univ.erase j, f i (p i) := by
    apply Finset.prod_congr rfl
    intro i mem
    simp [direction, (Finset.mem_erase.mp mem).1]
  have updateOther :
      (∏ i ∈ Finset.univ.erase j, (Function.update f j (localDifference b (f j))) i (p i)) =
        ∏ i ∈ Finset.univ.erase j, f i (p i) := by
    apply Finset.prod_congr rfl
    intro i mem
    simp [Function.update_of_ne (Finset.mem_erase.mp mem).1]
  rw [shiftOther, updateOther, Function.update_self]
  simp only [localDifference, direction, Pi.add_apply, if_true, add_mul]

private theorem tensor_eq_zero_at {k : ℕ} (f : Fin k → Pair → Bit) (j : Fin k)
    (zero : ∀ p, f j p = 0) : tensor f = 0 := by
  funext p
  rw [tensor_at f p j, zero, zero_mul]
  rfl

def cornerTerm {k : ℕ} (c : Corner k) : Array k := tensor fun i => localCorner (c i)

def omitted {k : ℕ} (c : Corner k) (j : Fin k) : Array k :=
  tensor (Function.update (fun i => localCorner (c i)) j localOrigin)

theorem cornerTerm_selected_zero {k : ℕ} (c : Corner k) (j : Fin k) :
    difference (direction j (c j)) (cornerTerm c) = 0 := by
  rw [cornerTerm, difference_tensor]
  apply tensor_eq_zero_at _ j
  intro p
  rw [Function.update_self]
  exact local_selected_zero _ _

private theorem omitted_selected_zero {k : ℕ} (c : Corner k) {i j : Fin k} (different : i ≠ j) :
    difference (direction i (c i)) (omitted c j) = 0 := by
  rw [omitted, difference_tensor]
  apply tensor_eq_zero_at _ i
  intro p
  rw [Function.update_self, Function.update_of_ne different]
  exact local_selected_zero _ _

private theorem difference_omitted_rectangle {k : ℕ} (c : Corner k) (j : Fin k) :
    difference (direction j false) (difference (direction j true) (omitted c j)) =
      difference (direction j (!(c j))) (cornerTerm c) := by
  simp only [omitted, cornerTerm, difference_tensor, Function.update_self, Function.update_idem]
  congr 1
  funext i p
  by_cases same : i = j
  · subst i
    simp only [Function.update_self, local_rectangle]
  · simp only [Function.update_of_ne same]

theorem syndrome_omitted {k : ℕ} (c : Corner k) (j : Fin k) :
    syndrome k (omitted c j) = difference (direction j (!(c j))) (cornerTerm c) := by
  rw [syndrome_apply, Finset.sum_eq_single j]
  · exact difference_omitted_rectangle c j
  · intro i _ different
    have selected := omitted_selected_zero c different
    cases atSlot : c i
    · rw [atSlot] at selected
      rw [difference_commutes, selected, map_zero]
    · rw [atSlot] at selected
      rw [selected, map_zero]
  · simp

def expansion {k : ℕ} (values : Corner k → Bit) : Array k :=
  ∑ c, values c • cornerTerm c

def basisTaps {k : ℕ} (values : Corner k → Bit) (j : Fin k) (b : Bool) : Array k :=
  ∑ c : Corner k, if b = c j then 0 else values c • omitted c j

/-- Translating the corner expansion by any basis direction changes it by a syndrome. -/
theorem syndrome_basisTaps {k : ℕ} (values : Corner k → Bit) (j : Fin k) (b : Bool) :
    syndrome k (basisTaps values j b) = difference (direction j b) (expansion values) := by
  simp only [basisTaps, expansion, map_sum]
  apply Finset.sum_congr rfl
  intro c _
  by_cases chosen : b = c j
  · rw [if_pos chosen, map_zero, map_smul, chosen, cornerTerm_selected_zero, smul_zero]
  · have opposite : b = !(c j) := by
      generalize h : c j = a at chosen ⊢
      cases b <;> cases a <;> simp_all
    rw [if_neg chosen, map_smul, map_smul, opposite, syndrome_omitted]

theorem expansion_difference_in_range {k : ℕ} (values : Corner k → Bit) (j : Fin k) (b : Bool) :
    ∃ taps : Array k, syndrome k taps = difference (direction j b) (expansion values) :=
  ⟨basisTaps values j b, syndrome_basisTaps values j b⟩

theorem cornerTerm_formula {k : ℕ} (c : Corner k) (p : Position k) :
    cornerTerm c p = if (∀ i, p i = 0 ∨ p i = mark (c i)) then 1 else 0 := by
  classical
  by_cases all : ∀ i, p i = 0 ∨ p i = mark (c i)
  · simp [cornerTerm, tensor, localCorner, all]
  · rw [if_neg all]
    have fails : ∃ i, ¬ (p i = 0 ∨ p i = mark (c i)) := by
      by_contra! none
      exact all none
    obtain ⟨i, absent⟩ := fails
    change (∏ i, localCorner (c i) (p i)) = 0
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [localCorner, absent]

theorem omitted_formula {k : ℕ} (c : Corner k) (j : Fin k) (p : Position k) :
    omitted c j p = if (∀ i, if i = j then p i = 0 else p i = 0 ∨ p i = mark (c i)) then 1 else 0 := by
  classical
  let support (i : Fin k) : Prop := if i = j then p i = 0 else p i = 0 ∨ p i = mark (c i)
  have terms (i : Fin k) : (Function.update (fun t => localCorner (c t)) j localOrigin) i (p i) =
      if support i then 1 else 0 := by
    by_cases equal : i = j
    · subst i
      simp [support, localOrigin]
    · simp [support, localCorner, Function.update_of_ne equal, equal]
  have prod : omitted c j p = ∏ i, (if support i then 1 else 0 : Bit) := by
    unfold omitted tensor
    exact Finset.prod_congr rfl (fun i _ => terms i)
  change omitted c j p = if (∀ i, support i) then 1 else 0
  rw [prod]
  by_cases yes : ∀ i, support i
  · simp [yes]
  · rw [if_neg yes]
    obtain ⟨i, no⟩ : ∃ i, ¬ support i := not_forall.mp yes
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg no)

theorem cornerTerm_at_corner {k : ℕ} (c d : Corner k) :
    cornerTerm c (cornerPosition d) = if c = d then 1 else 0 := by
  classical
  rw [cornerTerm_formula]
  have condition : (∀ i : Fin k, (cornerPosition d) i = 0 ∨
      (cornerPosition d) i = mark (c i)) ↔ c = d := by
    constructor
    · intro all
      funext i
      exact (mark_injective ((all i).resolve_left (mark_ne_zero _))).symm
    · rintro rfl i
      exact Or.inr rfl
  simp only [condition]

theorem expansion_at_corner {k : ℕ} (values : Corner k → Bit) (c : Corner k) :
    expansion values (cornerPosition c) = values c := by
  classical
  rw [expansion, Finset.sum_apply, Finset.sum_eq_single c]
  · simp [cornerTerm_at_corner]
  · intro d _ unequal
    simp [cornerTerm_at_corner, unequal]
  · simp

theorem expansion_vanishes {k : ℕ} (values : Corner k → Bit) (p : Position k)
    (nonzero : ∀ i, p i ≠ 0) (notCorner : ¬ ∃ c, p = cornerPosition c) :
    expansion values p = 0 := by
  classical
  rw [expansion, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro c _
  have unsupported : ¬ (∀ i, p i = 0 ∨ p i = mark (c i)) := by
    intro supports
    exact notCorner ⟨c, funext fun i => (supports i).resolve_left (nonzero i)⟩
  simp [cornerTerm_formula, unsupported]

/-- The syndrome constraint fixes the input data on every corner. -/
theorem syndrome_recovers_data {k : ℕ} (values : Corner k → Bit) (output taps : Array k)
    (vanishes : ∀ p, (∀ j, p j ≠ 0) → (¬ ∃ c, p = cornerPosition c) → output p = 0)
    (localEquation : syndrome k taps = output + expansion values) (c : Corner k) :
    output (cornerPosition c) = values c := by
  have zero := project_syndrome taps
  rw [localEquation, map_add] at zero
  have test := congrFun zero c
  change project k output c + project k (expansion values) c = 0 at test
  rw [project_reads_corner output vanishes c,
    project_reads_corner (expansion values) (expansion_vanishes values) c, expansion_at_corner] at test
  calc
    output (cornerPosition c) = (output (cornerPosition c) + values c) + values c := by
      rw [add_assoc, bit_add_self, add_zero]
    _ = values c := by rw [test, zero_add]

end RSGPaper.EIGSyndrome

end

-- From Work_EIGSyndromeTranslations
section

set_option autoImplicit false

namespace RSGPaper.EIGSyndrome

open Finset
open scoped BigOperators

theorem shift_difference {k : ℕ} (a b : Position k) (f : Array k) :
    shift a (difference b f) = difference b (shift a f) := by
  funext p
  simp only [shift_apply, difference_apply]
  rw [show p + a + b = p + b + a by abel]

theorem shift_syndrome {k : ℕ} (a : Position k) (f : Array k) :
    shift a (syndrome k f) = syndrome k (shift a f) := by
  rw [syndrome_apply, map_sum, syndrome_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [shift_difference, shift_difference]

theorem difference_add_position {k : ℕ} (a b : Position k) (f : Array k) :
    difference (a + b) f = difference b f + shift b (difference a f) := by
  funext p
  simp only [difference_apply, shift_apply, Pi.add_apply]
  have shifted : p + b + a = p + (a + b) := by abel
  rw [shifted]
  calc
    _ = f p + (f (p + b) + f (p + b)) + f (p + (a + b)) := by rw [bit_add_self, add_zero]
    _ = _ := by abel

private def component {k : ℕ} (p : Position k) (b : Bool) (j : Fin k) : Position k :=
  if chosenBit b (p j) = 1 then direction j b else 0

private theorem sum_component_apply {k : ℕ} (p : Position k) (b : Bool) (i : Fin k) :
    (∑ j : Fin k, component p b j) i =
      if chosenBit b (p i) = 1 then mark b else 0 := by
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · by_cases yes : chosenBit b (p i) = 1 <;> simp [component, yes, direction]
  · intro j _ different
    by_cases yes : chosenBit b (p j) = 1 <;> simp [component, yes, direction, Ne.symm different]
  · simp

theorem basis_spans {k : ℕ} (p : Position k) :
    p = (∑ j : Fin k, component p false j) + ∑ j : Fin k, component p true j := by
  funext i
  rw [Pi.add_apply, sum_component_apply p false i, sum_component_apply p true i]
  have pair : ∀ q : Pair, q = (if chosenBit false q = 1 then mark false else 0) +
      (if chosenBit true q = 1 then mark true else 0) := by decide
  exact pair (p i)

def selectedDirection {k : ℕ} (p : Position k) (b : Bool) (j : Fin k) : Position k :=
  if chosenBit b (p j) = 1 then direction j b else 0

theorem selected_directions_sum {k : ℕ} (p : Position k) :
    p = (∑ j : Fin k, selectedDirection p false j) + ∑ j : Fin k, selectedDirection p true j :=
  basis_spans p

theorem position_induction {k : ℕ} (P : Position k → Prop) (atZero : P 0)
    (step : ∀ p, P p → ∀ j b, P (p + direction j b)) (a : Position k) : P a := by
  classical
  let stable (b : Position k) := ∀ p, P p → P (p + b)
  have zero : stable 0 := by
    intro p known
    simpa using known
  have add {b c : Position k} (left : stable b) (right : stable c) : stable (b + c) := by
    intro p known
    rw [← add_assoc]
    exact right (p + b) (left p known)
  have part (side : Bool) (s : Finset (Fin k)) : stable (∑ j ∈ s, component a side j) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact zero
    | insert j s absent ih =>
      rw [Finset.sum_insert absent]
      apply add _ ih
      unfold component
      split
      · intro p known
        exact step p known j side
      · exact zero
  have all : stable a := (basis_spans a).symm ▸ add (part false Finset.univ) (part true Finset.univ)
  simpa using all 0 atZero

private def HasTaps {k : ℕ} (z : Array k) (a : Position k) : Prop :=
  ∃ d : Array k, syndrome k d = difference a z

private theorem zero_hasTaps {k : ℕ} (z : Array k) : HasTaps z 0 := by
  refine ⟨0, ?_⟩
  rw [map_zero]
  funext p
  simp [difference_apply, bit_add_self]

private theorem add_hasTaps {k : ℕ} (z : Array k) {a b : Position k}
    (left : HasTaps z a) (right : HasTaps z b) : HasTaps z (a + b) := by
  obtain ⟨d, left⟩ := left
  obtain ⟨e, right⟩ := right
  refine ⟨e + shift b d, ?_⟩
  rw [map_add, ← shift_syndrome, left, right, difference_add_position]

private theorem sum_hasTaps {k : ℕ} (z : Array k) (s : Finset (Fin k)) (p : Fin k → Position k)
    (individual : ∀ i ∈ s, HasTaps z (p i)) : HasTaps z (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact zero_hasTaps z
  | insert i s absent ih =>
    rw [Finset.sum_insert absent]
    exact add_hasTaps z (individual i (Finset.mem_insert_self _ _))
      (ih (fun j mem => individual j (Finset.mem_insert_of_mem mem)))

/-- Every translation of the expanded input has an explicit preimage under the syndrome. -/
theorem expansion_translation_in_range {k : ℕ} (values : Corner k → Bit) (a : Position k) :
    ∃ d : Array k, syndrome k d = difference a (expansion values) := by
  change HasTaps (expansion values) a
  have part (b : Bool) : HasTaps (expansion values) (∑ j : Fin k, component a b j) := by
    apply sum_hasTaps
    intro j _
    unfold component
    split
    · exact expansion_difference_in_range values j b
    · exact zero_hasTaps _
  have hl := part false
  have hr := part true
  refine (basis_spans a).symm ▸ ?_
  exact add_hasTaps (expansion values) hl hr

end RSGPaper.EIGSyndrome

end

-- From Work_EIGAddressWires
section

set_option autoImplicit false

namespace RSGPaper.EIGAddressWires

open EIGAmbientLabel EIGKernel
open EIGSyndrome (Position direction chosenBit)

def bitAt {k : ℕ} (p : Position k) (i : Fin k × Bool) : Bit := chosenBit i.2 (p i.1)

@[simp] theorem bitAt_zero {k : ℕ} (i : Fin k × Bool) : bitAt (0 : Position k) i = 0 := by
  rcases i with ⟨j, side⟩
  cases side <;> rfl

@[simp] theorem bitAt_add {k : ℕ} (p q : Position k) (i : Fin k × Bool) :
    bitAt (p + q) i = bitAt p i + bitAt q i := by
  rcases i with ⟨j, side⟩
  cases side <;> rfl

def readWire {k w : ℕ} (offset : Position k) (read raw : Fin w) : Wire k w where
  offset := offset
  test :=
    { toFun := fun pair => pair.1 read + pair.2 raw
      map_add' := by
        intro a b
        change (a.1 read + b.1 read) + (a.2 raw + b.2 raw) = _
        change _ = (a.1 read + a.2 raw) + (b.1 read + b.2 raw)
        abel
      map_smul' := by
        intro x a
        change x * a.1 read + x * a.2 raw = x * (a.1 read + a.2 raw)
        exact (mul_add _ _ _).symm }

def addressWire {k w : ℕ} (offset : Position k) (marker address : Fin w) (bit : Bit) : Wire k w where
  offset := offset
  test :=
    { toFun := fun pair => pair.1 address + pair.2 address + bit * pair.1 marker
      map_add' := by
        intro a b
        change (a.1 address + b.1 address) + (a.2 address + b.2 address) +
          bit * (a.1 marker + b.1 marker) = _
        change _ = (a.1 address + a.2 address + bit * a.1 marker) +
          (b.1 address + b.2 address + bit * b.1 marker)
        rw [mul_add]
        abel
      map_smul' := by
        intro x a
        change x * a.1 address + x * a.2 address + bit * (x * a.1 marker) =
          x * (a.1 address + a.2 address + bit * a.1 marker)
        ring }

theorem read_test_iff {k w : ℕ} (offset : Position k) (read raw : Fin w) (a b : Bits w) :
    (readWire offset read raw).test (a, b) = 0 ↔ a read = b raw := by
  change a read + b raw = 0 ↔ a read = b raw
  have bit : ∀ x y : Bit, x + y = 0 ↔ x = y := by decide
  exact bit _ _

theorem address_test_iff {k w : ℕ} (offset : Position k) (marker address : Fin w) (bit : Bit)
    (a b : Bits w) : (addressWire offset marker address bit).test (a, b) = 0 ↔
      b address = a address + bit * a marker := by
  change a address + b address + bit * a marker = 0 ↔ b address = a address + bit * a marker
  have law : ∀ x y z : Bit, x + y + z = 0 ↔ y = x + z := by decide
  exact law _ _ _

/-- Once the marker and address are pinned at the origin, the linear checks fix them at every site. -/
theorem address_propagation {k w : ℕ} (a : Position k → Bits w) (marker : Fin w)
    (address : Fin k × Bool → Fin w) (pinMarker : a 0 marker = 1)
    (pinAddress : ∀ i, a 0 (address i) = 0)
    (markerSteps : ∀ p j side, a p marker = a (p + direction j side) marker)
    (addressSteps : ∀ p j side i, a (p + direction j side) (address i) =
      a p (address i) + bitAt (direction j side) i * a p marker) :
    ∀ p, a p marker = 1 ∧ ∀ i, a p (address i) = bitAt p i := by
  apply EIGSyndrome.position_induction (fun p => a p marker = 1 ∧ ∀ i, a p (address i) = bitAt p i)
  · exact ⟨pinMarker, fun i => (pinAddress i).trans (bitAt_zero i).symm⟩
  · intro p ih j side
    refine ⟨(markerSteps p j side).symm.trans ih.1, ?_⟩
    intro i
    rw [addressSteps, ih.2 i, ih.1, mul_one, bitAt_add]

end RSGPaper.EIGAddressWires

end

-- From Work_EIGBinaryAddress
section

set_option autoImplicit false

namespace RSGPaper.EIGBinaryAddress

def number : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, bits => (bits 0).toNat + 2 * number n (fun i => bits i.succ)

theorem toNat_le_one (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem number_lt : ∀ (n : ℕ) (bits : Fin n → Bool), number n bits < 2 ^ n := by
  intro n
  induction n with
  | zero => intro bits; exact Nat.zero_lt_one
  | succ n ih =>
    intro bits
    have bound := ih (fun i => bits i.succ)
    have low := toNat_le_one (bits 0)
    rw [number, pow_succ]
    omega

def address (n : ℕ) (bits : Fin n → Bool) : Fin (2 ^ n) := ⟨number n bits, number_lt n bits⟩

theorem number_injective (n : ℕ) : Function.Injective (number n) := by
  induction n with
  | zero => intro a b _; funext i; exact Fin.elim0 i
  | succ n ih =>
    intro a b eq
    rw [number, number] at eq
    have la := toNat_le_one (a 0)
    have lb := toNat_le_one (b 0)
    have low : (a 0).toNat = (b 0).toNat := by omega
    have high : number n (fun i => a i.succ) = number n (fun i => b i.succ) := by omega
    funext i
    refine Fin.cases ?_ (fun j => congrFun (ih high) j) i
    have inject : ∀ a b : Bool, a.toNat = b.toNat → a = b := by decide
    exact inject _ _ low

def bitsOf : (n : ℕ) → ℕ → Fin n → Bool
  | 0, _ => Fin.elim0
  | n + 1, x => Fin.cases (decide (x % 2 = 1)) (bitsOf n (x / 2))

theorem number_bitsOf (n x : ℕ) (bound : x < 2 ^ n) : number n (bitsOf n x) = x := by
  induction n generalizing x with
  | zero =>
    have zero : x = 0 := by simpa using bound
    simp [number, zero]
  | succ n ih =>
    have smaller : x / 2 < 2 ^ n := by rw [pow_succ] at bound; omega
    rw [number]
    simp only [bitsOf, Fin.cases_zero, Fin.cases_succ]
    rw [ih _ smaller]
    by_cases odd : x % 2 = 1 <;> simp [odd] <;> omega

def equiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun := address n
  invFun i := bitsOf n i.val
  left_inv a := number_injective n (number_bitsOf n (number n a) (number_lt n a))
  right_inv i := Fin.ext (number_bitsOf n i.val i.isLt)

@[simp] theorem equiv_apply_val (n : ℕ) (bits : Fin n → Bool) : (equiv n bits).val = number n bits := rfl

theorem number_false (n : ℕ) : number n (fun _ => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [number, ih]

theorem number_true (n : ℕ) : number n (fun _ => true) + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [number, pow_succ]
    change 1 + 2 * number n (fun _ => true) + 1 = 2 ^ n * 2
    omega

theorem number_eq_zero_iff {n : ℕ} (a : Fin n → Bool) : number n a = 0 ↔ ∀ i, a i = false := by
  rw [← number_false n]
  exact ⟨fun h i => congrFun (number_injective n h) i, fun h => congrArg (number n) (funext h)⟩

theorem number_last_iff {n : ℕ} (a : Fin n → Bool) :
    number n a + 1 = 2 ^ n ↔ ∀ i, a i = true := by
  rw [← number_true n]
  exact ⟨fun h i => congrFun (number_injective n (Nat.add_right_cancel h)) i,
    fun h => congrArg (fun b => number n b + 1) (funext h)⟩

def flipPrefix {n : ℕ} (a : Fin n → Bool) (j : Fin n) (i : Fin n) : Bool :=
  if i.val ≤ j.val then !(a i) else a i

theorem number_flipPrefix {n : ℕ} (a : Fin n → Bool) (j : Fin n) (one : a j = true)
    (earlierZero : ∀ i : Fin n, i < j → a i = false) :
    number n (flipPrefix a j) + 1 = number n a := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun j' => ?_) j one earlierZero
    · intro one _
      simp [number, flipPrefix, one, Nat.add_comm]
    · intro one earlierZero
      have below : (0 : Fin (n + 1)) < j'.succ := by
        change 0 < j'.val + 1
        omega
      have atZero : a 0 = false := earlierZero 0 below
      have tail : (fun i : Fin n => flipPrefix a j'.succ i.succ) =
          flipPrefix (fun i : Fin n => a i.succ) j' := by
        funext i
        simp [flipPrefix]
      have prev := ih (fun i => a i.succ) j' one
        (fun i hi => earlierZero i.succ (Fin.succ_lt_succ_iff.mpr hi))
      rw [number, number, tail]
      simp only [flipPrefix, Fin.val_zero, Nat.zero_le, if_true, atZero, Bool.not_false, Bool.toNat_true,
        Bool.toNat_false, zero_add]
      omega

theorem exists_first_true {n : ℕ} (a : Fin n → Bool) (positive : 0 < number n a) :
    ∃ j : Fin n, a j = true ∧ ∀ i : Fin n, i < j → a i = false := by
  classical
  have existsOn : ∃ j : Fin n, a j = true := by
    by_contra! none
    have allZero : ∀ j, a j = false := fun j => Bool.eq_false_iff.mpr (none j)
    exact (Nat.ne_of_gt positive) ((number_eq_zero_iff a).mpr allZero)
  have existsIndex : ∃ m : ℕ, ∃ h : m < n, a ⟨m, h⟩ = true := by
    obtain ⟨j, yes⟩ := existsOn
    exact ⟨j.val, j.isLt, yes⟩
  obtain ⟨bound, yes⟩ := Nat.find_spec existsIndex
  refine ⟨⟨Nat.find existsIndex, bound⟩, yes, ?_⟩
  intro i prior
  apply Bool.eq_false_iff.mpr
  intro on
  exact Nat.find_min existsIndex prior ⟨i.isLt, on⟩

end RSGPaper.EIGBinaryAddress

end

-- From Work_EIGCornerMasks
section

set_option autoImplicit false

namespace RSGPaper.EIGCornerMasks

open EIGSyndrome (Position Pair Corner cornerPosition mark)

def diagonalMask {k : ℕ} (flip : Fin k → Bool) : Position k :=
  fun i => if flip i then (1, 1) else 0

def toggle {k : ℕ} (a flip : Fin k → Bool) : Fin k → Bool :=
  fun i => if flip i then !(a i) else a i

theorem toggle_cancel {k : ℕ} (a flip : Fin k → Bool) : toggle (toggle a flip) flip = a := by
  funext i
  by_cases yes : flip i = true <;> simp [toggle, yes]

theorem mark_toggle (b f : Bool) :
    mark b + (if f then (1, 1) else 0 : Pair) = mark (if f then !b else b) := by
  revert b f
  decide

theorem mask_add_self {k : ℕ} (flip : Fin k → Bool) : diagonalMask flip + diagonalMask flip = 0 := by
  funext i
  have bit : ∀ f : Bool, (if f then (1, 1) else 0 : Pair) + (if f then (1, 1) else 0) = 0 := by decide
  exact bit (flip i)

theorem shift_corner {k : ℕ} (a flip : Fin k → Bool) :
    cornerPosition a + diagonalMask flip = cornerPosition (toggle a flip) := by
  funext i
  exact mark_toggle (a i) (flip i)

theorem shifted_is_corner_iff {k : ℕ} (p : Position k) (flip : Fin k → Bool) :
    (∃ c, p + diagonalMask flip = cornerPosition c) ↔ ∃ c, p = cornerPosition c := by
  constructor
  · rintro ⟨c, h⟩
    refine ⟨toggle c flip, ?_⟩
    rw [← shift_corner, ← h, add_assoc, mask_add_self, add_zero]
  · rintro ⟨c, rfl⟩
    exact ⟨toggle c flip, shift_corner c flip⟩

def cornerParts {m r : ℕ} (literal : Fin m → Bool) (row : Fin r → Bool) : Corner (m + r) :=
  Fin.addCases literal row

def literalBits {m r : ℕ} (c : Corner (m + r)) : Fin m → Bool := fun i => c (i.castAdd r)

def rowBits {m r : ℕ} (c : Corner (m + r)) : Fin r → Bool := fun i => c (i.natAdd m)

@[simp] theorem literalBits_cornerParts {m r : ℕ} (l : Fin m → Bool) (c : Fin r → Bool) :
    literalBits (cornerParts l c) = l := by funext i; simp [literalBits, cornerParts]

@[simp] theorem rowBits_cornerParts {m r : ℕ} (l : Fin m → Bool) (c : Fin r → Bool) :
    rowBits (cornerParts l c) = c := by funext i; simp [rowBits, cornerParts]

@[simp] theorem cornerParts_parts {m r : ℕ} (c : Corner (m + r)) :
    cornerParts (literalBits c) (rowBits c) = c := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [cornerParts, literalBits, rowBits]

def prefixSelection {m : ℕ} (j : Fin m) (i : Fin m) : Bool := decide (i.val ≤ j.val)

def prefixMask {m : ℕ} (r : ℕ) (j : Fin m) : Position (m + r) :=
  diagonalMask (cornerParts (prefixSelection j) (fun _ => false))

theorem prefixMask_corner {m r : ℕ} (l : Fin m → Bool) (c : Fin r → Bool) (j : Fin m) :
    cornerPosition (cornerParts l c) + prefixMask r j =
      cornerPosition (cornerParts (EIGBinaryAddress.flipPrefix l j) c) := by
  rw [prefixMask, shift_corner]
  congr 1
  funext i
  refine Fin.addCases (fun q => ?_) (fun q => ?_) i
  · simp [toggle, cornerParts, prefixSelection, EIGBinaryAddress.flipPrefix]
  · simp [toggle, cornerParts]

def singleSelection {n : ℕ} (j i : Fin n) : Bool := decide (i = j)

def rowMask {r : ℕ} (m : ℕ) (j : Fin r) : Position (m + r) :=
  diagonalMask (cornerParts (fun _ => false) (singleSelection j))

def signMask (m r : ℕ) : Position ((m + 1) + r) :=
  diagonalMask (cornerParts (singleSelection (0 : Fin (m + 1))) (fun _ => false))

theorem rowMask_corner {m r : ℕ} (l : Fin m → Bool) (c : Fin r → Bool) (j : Fin r) :
    cornerPosition (cornerParts l c) + rowMask m j =
      cornerPosition (cornerParts l (toggle c (singleSelection j))) := by
  rw [rowMask, shift_corner]
  congr 1
  funext i
  refine Fin.addCases (fun q => ?_) (fun q => ?_) i <;> simp [toggle, cornerParts]

theorem signMask_corner {m r : ℕ} (l : Fin (m + 1) → Bool) (c : Fin r → Bool) :
    cornerPosition (cornerParts l c) + signMask m r =
      cornerPosition (cornerParts (toggle l (singleSelection 0)) c) := by
  rw [signMask, shift_corner]
  congr 1
  funext i
  refine Fin.addCases (fun q => ?_) (fun q => ?_) i <;> simp [toggle, cornerParts]

theorem invariant_const {n : ℕ} {A : Type} (a : (Fin n → Bool) → A)
    (invariant : ∀ v j, a (toggle v (singleSelection j)) = a v) (v : Fin n → Bool) :
    a v = a (fun _ => false) := by
  classical
  let flag (s : Finset (Fin n)) : Fin n → Bool := fun i => decide (i ∈ s)
  have one (s : Finset (Fin n)) : a (flag s) = a (fun _ => false) := by
    induction s using Finset.induction_on with
    | empty =>
      have empty : flag ∅ = fun _ => false := by funext i; simp [flag]
      rw [empty]
    | insert j s notMem ih =>
      have set : flag (insert j s) = toggle (flag s) (singleSelection j) := by
        funext i
        by_cases same : i = j
        · subst i; simp [flag, toggle, singleSelection, notMem]
        · simp [flag, toggle, singleSelection, same]
      rw [set, invariant, ih]
  have repr : v = flag (Finset.univ.filter fun i => v i = true) := by
    funext i
    cases h : v i <;> simp [flag, h]
  rw [repr, one]

end RSGPaper.EIGCornerMasks

end

-- From Work_EIGGridSemantics
section

set_option autoImplicit false

namespace RSGPaper.EIGGridSemantics

open EIGBinaryAddress EIGCornerMasks EIGIncidence

abbrev Word (n : ℕ) := Fin n → Bool

def high {m : ℕ} (l : Word (m + 1)) : Word m := fun i => l i.succ

def pack {m : ℕ} (sign : Bool) (v : Word m) : Word (m + 1) := Fin.cases sign v

@[simp] theorem high_pack {m : ℕ} (s : Bool) (v : Word m) : high (pack s v) = v := rfl

@[simp] theorem pack_sign {m : ℕ} (s : Bool) (v : Word m) : pack s v 0 = s := rfl

@[simp] theorem pack_parts {m : ℕ} (l : Word (m + 1)) : pack (l 0) (high l) = l := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem toggle_sign {m : ℕ} (l : Word (m + 1)) :
    toggle l (singleSelection 0) = pack (!(l 0)) (high l) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [toggle, singleSelection]
  · simp [toggle, singleSelection, pack, high]

abbrev Grid (m r : ℕ) := Word (m + 1) → Word r → Bool

def dataGrid {m r : ℕ} (data : Fin (2 ^ r) → Fin (2 ^ m) → Bool → Bool) : Grid m r :=
  fun l row => data (equiv r row) (equiv m (high l)) (l 0)

def hit {m r : ℕ} (data a : Grid m r) (l : Word (m + 1)) (row : Word r) : Bool :=
  data l row && (a l row == l 0)

def previous {m r : ℕ} (seen : Grid m r) (l : Word (m + 1)) (row : Word r) : Bool :=
  before (fun i => seen ((equiv (m + 1)).symm i) row) (equiv (m + 1) l)

structure Valid {m r : ℕ} (data a seen : Grid m r) : Prop where
  sameRows : ∀ l row j, a l (toggle row (singleSelection j)) = a l row
  sameSigns : ∀ l row, a (toggle l (singleSelection 0)) row = a l row
  step : ∀ l row, seen l row = (previous seen l row || hit data a l row)
  terminal : ∀ l row, (∀ j, l j = true) → seen l row = true

theorem previous_zero {m r : ℕ} (seen : Grid m r) (l : Word (m + 1)) (row : Word r)
    (zero : number (m + 1) l = 0) : previous seen l row = false := by
  unfold previous before
  split
  · rename_i positive
    change 0 < number (m + 1) l at positive
    omega
  · rfl

theorem previous_mask {m r : ℕ} (seen : Grid m r) (l : Word (m + 1)) (row : Word r)
    (j : Fin (m + 1)) (one : l j = true) (earlier : ∀ i, i < j → l i = false) :
    previous seen l row = seen (flipPrefix l j) row := by
  have predecessor := number_flipPrefix l j one earlier
  unfold previous before
  split
  · apply congrArg (fun bits => seen bits row)
    apply (equiv (m + 1)).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    change number (m + 1) l - 1 = number (m + 1) (flipPrefix l j)
    omega
  · rename_i notPositive
    change ¬ 0 < number (m + 1) l at notPositive
    omega

theorem constant_assignment {m r : ℕ} {data a seen : Grid m r} (valid : Valid data a seen) :
    ∃ f : Fin (2 ^ m) → Bool, ∀ l row, a l row = f (equiv m (high l)) := by
  let blank : Word r := fun _ => false
  refine ⟨fun v => a (pack false ((equiv m).symm v)) blank, ?_⟩
  intro l row
  have sameRow : a l row = a l blank := invariant_const (a l) (valid.sameRows l) row
  rw [sameRow]
  change a l blank = a (pack false ((equiv m).symm ((equiv m) (high l)))) blank
  rw [Equiv.symm_apply_apply]
  cases value : l 0 with
  | false => rw [← value, pack_parts]
  | true =>
    have flip := valid.sameSigns l blank
    rwa [toggle_sign, value, Bool.not_true, eq_comm] at flip

theorem dataGrid_acceptance {m r : ℕ} (data : Fin (2 ^ r) → Fin (2 ^ m) → Bool → Bool) :
    (∃ a seen, Valid (dataGrid data) a seen) ↔ Accepted data := by
  constructor
  · rintro ⟨a, seen, valid⟩
    obtain ⟨f, agrees⟩ := constant_assignment valid
    refine ⟨f, ?_⟩
    intro rowIndex
    let row := (equiv r).symm rowIndex
    let seenAt (i : Fin (2 ^ (m + 1))) := seen ((equiv (m + 1)).symm i) row
    let hitAt (i : Fin (2 ^ (m + 1))) := hit (dataGrid data) a ((equiv (m + 1)).symm i) row
    have sweep (i : Fin (2 ^ (m + 1))) : seenAt i = (before seenAt i || hitAt i) := by
      have step := valid.step ((equiv (m + 1)).symm i) row
      simpa only [seenAt, hitAt, previous, Equiv.apply_symm_apply] using step
    let endpoint := equiv (m + 1) (fun _ => true)
    have stop : seenAt endpoint = true := by
      simp only [seenAt, endpoint, Equiv.symm_apply_apply]
      exact valid.terminal _ row fun _ => rfl
    rw [prefix_unique hitAt seenAt sweep, summarize_true] at stop
    obtain ⟨i, _, on⟩ := stop
    let l := (equiv (m + 1)).symm i
    refine ⟨equiv m (high l), l 0, ?_⟩
    simpa only [hitAt, hit, dataGrid, l, row, Equiv.apply_symm_apply, Bool.and_eq_true,
      beq_iff_eq, agrees] using on
  · rintro ⟨f, allRows⟩
    let a : Grid m r := fun l _ => f (equiv m (high l))
    let hitAt (row : Word r) (i : Fin (2 ^ (m + 1))) := hit (dataGrid data) a ((equiv (m + 1)).symm i) row
    let seen : Grid m r := fun l row => summarize (hitAt row) (number (m + 1) l + 1)
    refine ⟨a, seen, ⟨fun _ _ _ => rfl, ?_, ?_, ?_⟩⟩
    · intro l row
      simp [a, toggle_sign]
    · intro l row
      have step := prefix_step (hitAt row) (equiv (m + 1) l)
      have seenFn : (fun j => summarize (hitAt row) (j.val + 1)) =
          (fun j => seen ((equiv (m + 1)).symm j) row) := by
        funext j
        have h := congrArg Fin.val ((equiv (m + 1)).apply_symm_apply j)
        exact congrArg (fun t => summarize (hitAt row) (t + 1)) h.symm
      rw [seenFn] at step
      simpa only [seen, previous, hitAt, Equiv.symm_apply_apply, equiv_apply_val] using step
    · intro l row allTrue
      obtain ⟨x, sign, inData, matchesSign⟩ := allRows (equiv r row)
      let witness := pack sign ((equiv m).symm x)
      let i := equiv (m + 1) witness
      change summarize (hitAt row) (number (m + 1) l + 1) = true
      apply (summarize_true _ _).mpr
      refine ⟨i, ?_, ?_⟩
      · rw [(number_last_iff l).mpr allTrue]
        exact i.isLt
      · simp [hitAt, i, witness, hit, dataGrid, a, inData, matchesSign]

end RSGPaper.EIGGridSemantics

end

-- From Work_EIGSiteChecks
section

set_option autoImplicit false

namespace RSGPaper.EIGSiteChecks

open EIGAmbientLabel EIGGateChains EIGCornerMasks EIGGridSemantics EIGAddressWires
open EIGSyndrome (Position Pair Corner cornerPosition mark)

def fromBool (b : Bool) : Bit := if b then 1 else 0

def toBool (b : Bit) : Bool := decide (b = 1)

@[simp] theorem toBool_fromBool (b : Bool) : toBool (fromBool b) = b := by revert b; decide
@[simp] theorem fromBool_toBool (b : Bit) : fromBool (toBool b) = b := by revert b; decide
@[simp] theorem toBool_zero : toBool 0 = false := rfl
@[simp] theorem toBool_one : toBool 1 = true := rfl
@[simp] theorem fromBool_false : fromBool false = 0 := rfl
@[simp] theorem fromBool_true : fromBool true = 1 := rfl

theorem fromBool_injective : Function.Injective fromBool :=
  fun _ _ eq => (toBool_fromBool _).symm.trans ((congrArg toBool eq).trans (toBool_fromBool _))

theorem toBool_injective : Function.Injective toBool :=
  fun _ _ eq => (fromBool_toBool _).symm.trans ((congrArg fromBool eq).trans (fromBool_toBool _))

def orBit (a b : Bit) : Bit := a + b + a * b

theorem toBool_or (a b : Bit) : toBool (orBit a b) = (toBool a || toBool b) := by revert a b; decide

theorem toBool_and (a b : Bit) : toBool (a * b) = (toBool a && toBool b) := by revert a b; decide

theorem toBool_equal (a b : Bit) : toBool (1 + (a + b)) = (toBool a == toBool b) := by revert a b; decide

theorem fromBool_eq_one (b : Bool) : fromBool b = 1 ↔ b = true := by revert b; decide
theorem fromBool_eq_zero (b : Bool) : fromBool b = 0 ↔ b = false := by revert b; decide

def exclusive (p : Pair) : Bit := p.1 + p.2

def nonemptyPair (p : Pair) : Bit := orBit p.1 p.2

def cornerOn {k : ℕ} (p : Position k) : Bit := prefixProduct (fun i => exclusive (p i)) (Fin.last k)

def presentOn {k : ℕ} (p : Position k) : Bit := prefixProduct (fun i => nonemptyPair (p i)) (Fin.last k)

def readCorner {k : ℕ} (p : Position k) : Corner k := fun i => toBool (p i).2

theorem exclusive_iff (p : Pair) : exclusive p = 1 ↔ p = mark (toBool p.2) := by revert p; decide

theorem nonempty_iff (p : Pair) : nonemptyPair p = 1 ↔ p ≠ 0 := by revert p; decide

@[simp] theorem readCorner_cornerPosition {k : ℕ} (c : Corner k) : readCorner (cornerPosition c) = c := by
  funext i
  change toBool (mark (c i)).2 = c i
  cases c i <;> rfl

theorem cornerOn_iff {k : ℕ} (p : Position k) : cornerOn p = 1 ↔ ∃ c, p = cornerPosition c := by
  rw [cornerOn, prefixProduct_one_iff]
  constructor
  · intro all
    exact ⟨readCorner p, funext fun i => (exclusive_iff (p i)).mp (all i i.isLt)⟩
  · rintro ⟨c, rfl⟩ i _
    cases h : c i <;> simp [cornerPosition, h, exclusive, mark]

theorem presentOn_iff {k : ℕ} (p : Position k) : presentOn p = 1 ↔ ∀ i, p i ≠ 0 := by
  rw [presentOn, prefixProduct_one_iff]
  refine ⟨fun all i => (nonempty_iff (p i)).mp (all i i.isLt), fun all i _ => (nonempty_iff (p i)).mpr (all i)⟩

theorem cornerOn_off {k : ℕ} (p : Position k) (noncorner : ¬ ∃ c, p = cornerPosition c) : cornerOn p = 0 := by
  rcases bit_zero_or_one (cornerOn p) with zero | one
  · exact zero
  · exact (noncorner ((cornerOn_iff p).mp one)).elim

theorem presentOn_off {k : ℕ} (p : Position k) (zero : ∃ i, p i = 0) : presentOn p = 0 := by
  rcases bit_zero_or_one (presentOn p) with off | on
  · exact off
  · obtain ⟨i, hi⟩ := zero
    exact (((presentOn_iff p).mp on) i hi).elim

def digits {m r : ℕ} (p : Position ((m + 1) + r)) : Bits (m + 1) := fun i => (p (i.castAdd r)).2

theorem digits_corner {m r : ℕ} (l : Word (m + 1)) (row : Word r) (i : Fin (m + 1)) :
    digits (cornerPosition (cornerParts l row)) i = fromBool (l i) := by
  change (mark ((cornerParts l row) (i.castAdd r))).2 = fromBool (l i)
  simp [cornerParts]
  cases l i <;> rfl

def previousBit {m r : ℕ} (p : Position ((m + 1) + r)) (reads : Bits (m + 1)) : Bit :=
  prefixSum (fun j => firstOne (digits p) j * reads j) (Fin.last (m + 1))

theorem previous_reads {m r : ℕ} (s : Grid m r) (l : Word (m + 1)) (row : Word r)
    (reads : Bits (m + 1)) (copied : ∀ j, reads j = fromBool (s (EIGBinaryAddress.flipPrefix l j) row)) :
    previousBit (cornerPosition (cornerParts l row)) reads = fromBool (previous s l row) := by
  let p := cornerPosition (cornerParts l row)
  change previousBit p reads = _
  by_cases isZero : EIGBinaryAddress.number (m + 1) l = 0
  · have digitsZero (j : Fin (m + 1)) : digits p j = 0 := by
      change digits (cornerPosition (cornerParts l row)) j = 0
      rw [digits_corner, (EIGBinaryAddress.number_eq_zero_iff l).mp isZero j]
      rfl
    rw [previousBit, firstOne_sum_empty _ _ digitsZero, previous_zero s l row isZero]
    rfl
  · obtain ⟨j, on, earlier⟩ := EIGBinaryAddress.exists_first_true l (Nat.pos_of_ne_zero isZero)
    have digitOn : digits p j = 1 := by
      change digits (cornerPosition (cornerParts l row)) j = 1
      rw [digits_corner, on]
      rfl
    have beforeZero (i : Fin (m + 1)) (prior : i < j) : digits p i = 0 := by
      change digits (cornerPosition (cornerParts l row)) i = 0
      rw [digits_corner, earlier i prior]
      rfl
    rw [previousBit, firstOne_sum_selected _ _ j digitOn beforeZero, copied, previous_mask s l row j on earlier]

end RSGPaper.EIGSiteChecks

end

-- From Work_EIGGridCircuit
section

set_option autoImplicit false

namespace RSGPaper.EIGGridCircuit

open EIGAmbientLabel EIGQuadraticGates EIGGateChains EIGSiteChecks
open EIGSyndrome (Position)

abbrev Indices (k l : ℕ) :=
  Fin 19 ⊕ (Fin 5 × Fin k) ⊕ (Fin 4 × Fin l) ⊕ (Fin 2 × Fin (k + 1)) ⊕ (Fin 3 × Fin (l + 1))

def indexEquiv (k l : ℕ) : Indices k l ≃ Fin (Width k l) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr finProdFinEquiv
      ((Equiv.sumCongr finProdFinEquiv ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans
        finSumFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv

def fixed (k l : ℕ) (i : Fin 19) : Fin (Width k l) := indexEquiv k l (.inl i)

def atPosition {k : ℕ} (l : ℕ) (tag : Fin 5) (i : Fin k) : Fin (Width k l) :=
  indexEquiv k l (.inr (.inl (tag, i)))

def atLiteral {l : ℕ} (k : ℕ) (tag : Fin 4) (i : Fin l) : Fin (Width k l) :=
  indexEquiv k l (.inr (.inr (.inl (tag, i))))

def positionPrefix {k : ℕ} (l : ℕ) (tag : Fin 2) (i : Fin (k + 1)) : Fin (Width k l) :=
  indexEquiv k l (.inr (.inr (.inr (.inl (tag, i)))))

def literalPrefix {l : ℕ} (k : ℕ) (tag : Fin 3) (i : Fin (l + 1)) : Fin (Width k l) :=
  indexEquiv k l (.inr (.inr (.inr (.inr (tag, i)))))

abbrev marker (k l : ℕ) := fixed k l 0
abbrev output (k l : ℕ) := fixed k l 1
abbrev assignment (k l : ℕ) := fixed k l 2
abbrev seen (k l : ℕ) := fixed k l 3

def address {k : ℕ} (l : ℕ) (i : Fin k × Bool) : Fin (Width k l) :=
  atPosition l (if i.2 then 1 else 0) i.1

abbrev read {l : ℕ} (k : ℕ) (i : Fin l) := atLiteral k 0 i

def positionGates {k : ℕ} (l : ℕ) (i : Fin k) : List (Gate (Width k l)) :=
  [ .xor (atPosition l 2 i) (atPosition l 0 i) (atPosition l 1 i)
  , .and (atPosition l 3 i) (atPosition l 0 i) (atPosition l 1 i)
  , .xor (atPosition l 4 i) (atPosition l 2 i) (atPosition l 3 i)
  , .and (positionPrefix l 0 i.succ) (positionPrefix l 0 i.castSucc) (atPosition l 2 i)
  , .and (positionPrefix l 1 i.succ) (positionPrefix l 1 i.castSucc) (atPosition l 4 i) ]

def literalGates (m r : ℕ) (i : Fin (m + 1)) : List (Gate (Width ((m + 1) + r) (m + 1))) :=
  let k := (m + 1) + r
  let l := m + 1
  let digit := atPosition l 1 (i.castAdd r)
  [ .xor (atLiteral k 1 i) (marker k l) digit
  , .and (atLiteral k 2 i) (literalPrefix k 0 i.castSucc) digit
  , .and (atLiteral k 3 i) (atLiteral k 2 i) (read k i)
  , .and (literalPrefix k 0 i.succ) (literalPrefix k 0 i.castSucc) (atLiteral k 1 i)
  , .and (literalPrefix k 1 i.succ) (literalPrefix k 1 i.castSucc) digit
  , .xor (literalPrefix k 2 i.succ) (literalPrefix k 2 i.castSucc) (atLiteral k 3 i) ]

def staticGates (m r : ℕ) : List (Gate (Width ((m + 1) + r) (m + 1))) :=
  let k := (m + 1) + r
  let l := m + 1
  let f := fixed k l
  let corner := positionPrefix l 0 (Fin.last k)
  let present := positionPrefix l 1 (Fin.last k)
  let last := literalPrefix k 1 (Fin.last l)
  let previous := literalPrefix k 2 (Fin.last l)
  let sign := atPosition l 1 ((0 : Fin l).castAdd r)
  [ .zero (f 4)
  , .xor (positionPrefix l 0 0) (f 0) (f 4)
  , .xor (positionPrefix l 1 0) (f 0) (f 4)
  , .xor (literalPrefix k 0 0) (f 0) (f 4)
  , .xor (literalPrefix k 1 0) (f 0) (f 4)
  , .zero (literalPrefix k 2 0)
  , .xor (f 5) (f 0) corner
  , .and (f 6) present (f 5)
  , .and (f 7) (f 6) (f 1)
  , .zero (f 7)
  , .xor (f 8) (f 2) sign
  , .xor (f 9) (f 0) (f 8)
  , .and (f 10) (f 1) (f 9)
  , .and (f 11) (f 10) previous
  , .xor (f 12) (f 10) previous
  , .xor (f 13) (f 12) (f 11)
  , .xor (f 14) (f 3) (f 13)
  , .and (f 15) corner (f 14)
  , .zero (f 15)
  , .xor (f 16) (f 0) (f 3)
  , .and (f 17) corner last
  , .and (f 18) (f 17) (f 16)
  , .zero (f 18) ]

def gates (m r : ℕ) : List (Gate (Width ((m + 1) + r) (m + 1))) :=
  staticGates m r ++ (List.finRange ((m + 1) + r)).flatMap (positionGates (m + 1)) ++
    (List.finRange (m + 1)).flatMap (literalGates m r)

def gridRule (m r : ℕ) : Rule (Width ((m + 1) + r) (m + 1)) (gates m r).length :=
  gateRule (marker ((m + 1) + r) (m + 1)) (output ((m + 1) + r) (m + 1)) (gates m r).get

def proposed {m r : ℕ} (p : Position ((m + 1) + r)) (out a : Bit) (reads : Bits (m + 1)) : Bit :=
  orBit (out * (1 + (a + digits p 0))) (previousBit p reads)

def LocalTests {m r : ℕ} (p : Position ((m + 1) + r)) (out a scan : Bit) (reads : Bits (m + 1)) : Prop :=
  (presentOn p * (1 + cornerOn p)) * out = 0 ∧
    cornerOn p * (scan + proposed p out a reads) = 0 ∧
    (cornerOn p * prefixProduct (digits p) (Fin.last (m + 1))) * (1 + scan) = 0

end RSGPaper.EIGGridCircuit

end

-- From Work_EIGGridEvaluation
section

set_option autoImplicit false

namespace RSGPaper.EIGGridCircuit

open EIGAmbientLabel EIGQuadraticGates EIGGateChains EIGSiteChecks
open EIGSyndrome (Position)

abbrev GridWidth (m r : ℕ) := Width ((m + 1) + r) (m + 1)

structure Input (m r : ℕ) where
  site : Position ((m + 1) + r)
  out : Bit
  assign : Bit
  scan : Bit
  copies : Bits (m + 1)

def fixedValue {m r : ℕ} (a : Input m r) : Fin 19 → Bit :=
  let corner := cornerOn a.site
  let present := presentOn a.site
  let previous := previousBit a.site a.copies
  let hit := a.out * (1 + (a.assign + digits a.site 0))
  let last := prefixProduct (digits a.site) (Fin.last (m + 1))
  ![1, a.out, a.assign, a.scan, 0, 1 + corner, present * (1 + corner),
    (present * (1 + corner)) * a.out, a.assign + digits a.site 0, 1 + (a.assign + digits a.site 0),
    hit, hit * previous, hit + previous, orBit hit previous, a.scan + orBit hit previous,
    corner * (a.scan + orBit hit previous), 1 + a.scan, corner * last, (corner * last) * (1 + a.scan)]

def positionValue {m r : ℕ} (a : Input m r) (tag : Fin 5) (i : Fin ((m + 1) + r)) : Bit :=
  let p := a.site i
  ![p.1, p.2, exclusive p, p.1 * p.2, nonemptyPair p] tag

def literalValue {m r : ℕ} (a : Input m r) (tag : Fin 4) (i : Fin (m + 1)) : Bit :=
  ![a.copies i, 1 + digits a.site i, firstOne (digits a.site) i, firstOne (digits a.site) i * a.copies i] tag

def positionPrefixValue {m r : ℕ} (a : Input m r) (tag : Fin 2) (i : Fin (((m + 1) + r) + 1)) : Bit :=
  ![prefixProduct (fun j => exclusive (a.site j)) i, prefixProduct (fun j => nonemptyPair (a.site j)) i] tag

def literalPrefixValue {m r : ℕ} (a : Input m r) (tag : Fin 3) (i : Fin ((m + 1) + 1)) : Bit :=
  ![prefixProduct (fun j => 1 + digits a.site j) i, prefixProduct (digits a.site) i,
    prefixSum (fun j => firstOne (digits a.site) j * a.copies j) i] tag

def evaluate {m r : ℕ} (a : Input m r) : Bits (GridWidth m r) := fun j =>
  match (indexEquiv ((m + 1) + r) (m + 1)).symm j with
  | .inl i => fixedValue a i
  | .inr (.inl (t, i)) => positionValue a t i
  | .inr (.inr (.inl (t, i))) => literalValue a t i
  | .inr (.inr (.inr (.inl (t, i)))) => positionPrefixValue a t i
  | .inr (.inr (.inr (.inr (t, i)))) => literalPrefixValue a t i

@[simp] theorem evaluate_fixed {m r : ℕ} (a : Input m r) (i : Fin 19) :
    evaluate a (fixed ((m + 1) + r) (m + 1) i) = fixedValue a i := by simp [evaluate, fixed]

@[simp] theorem evaluate_position {m r : ℕ} (a : Input m r) (t : Fin 5) (i : Fin ((m + 1) + r)) :
    evaluate a (atPosition (m + 1) t i) = positionValue a t i := by simp [evaluate, atPosition]

@[simp] theorem evaluate_literal {m r : ℕ} (a : Input m r) (t : Fin 4) (i : Fin (m + 1)) :
    evaluate a (atLiteral ((m + 1) + r) t i) = literalValue a t i := by simp [evaluate, atLiteral]

@[simp] theorem evaluate_positionPrefix {m r : ℕ} (a : Input m r) (t : Fin 2) (i : Fin (((m + 1) + r) + 1)) :
    evaluate a (positionPrefix (m + 1) t i) = positionPrefixValue a t i := by simp [evaluate, positionPrefix]

@[simp] theorem evaluate_literalPrefix {m r : ℕ} (a : Input m r) (t : Fin 3) (i : Fin ((m + 1) + 1)) :
    evaluate a (literalPrefix ((m + 1) + r) t i) = literalPrefixValue a t i := by simp [evaluate, literalPrefix]

@[simp] theorem evaluate_marker {m r : ℕ} (a : Input m r) :
    evaluate a (marker ((m + 1) + r) (m + 1)) = 1 := evaluate_fixed a 0

@[simp] theorem evaluate_out {m r : ℕ} (a : Input m r) :
    evaluate a (output ((m + 1) + r) (m + 1)) = a.out := evaluate_fixed a 1

@[simp] theorem evaluate_assign {m r : ℕ} (a : Input m r) :
    evaluate a (assignment ((m + 1) + r) (m + 1)) = a.assign := evaluate_fixed a 2

@[simp] theorem evaluate_seen {m r : ℕ} (a : Input m r) :
    evaluate a (seen ((m + 1) + r) (m + 1)) = a.scan := evaluate_fixed a 3

@[simp] theorem evaluate_read {m r : ℕ} (a : Input m r) (i : Fin (m + 1)) :
    evaluate a (read ((m + 1) + r) i) = a.copies i := evaluate_literal a 0 i

@[simp] theorem evaluate_address {m r : ℕ} (a : Input m r) (i : Fin ((m + 1) + r) × Bool) :
    evaluate a (address (m + 1) i) = EIGAddressWires.bitAt a.site i := by
  obtain ⟨j, b⟩ := i
  cases b <;> simp [address, positionValue, EIGAddressWires.bitAt, EIGSyndrome.chosenBit]

theorem gatesParts {m r : ℕ} (a : Bits (GridWidth m r)) :
    (∀ g ∈ gates m r, Holds a g) ↔
      (∀ g ∈ staticGates m r, Holds a g) ∧
      (∀ i g, g ∈ positionGates (m + 1) i → Holds a g) ∧
      (∀ i g, g ∈ literalGates m r i → Holds a g) := by
  simp only [gates, List.forall_mem_append, List.forall_mem_flatMap, List.mem_finRange,
    true_implies, and_assoc]

theorem flags_equiv {m r : ℕ} (a : Bits (GridWidth m r))
    (marked : a (marker ((m + 1) + r) (m + 1)) = 1) :
    (gridRule m r).flags.value a a = 0 ↔ ∀ g ∈ gates m r, Holds a g := by
  rw [gridRule, flags_iff _ _ _ _ marked]
  constructor
  · intro all g member
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp member
    exact all i
  · exact fun all i => all _ (List.get_mem _ _)

theorem evaluation_holds {m r : ℕ} (a : Input m r)
    (tests : LocalTests a.site a.out a.assign a.scan a.copies) :
    ∀ g ∈ gates m r, Holds (evaluate a) g := by
  apply (gatesParts (evaluate a)).mpr
  refine ⟨?_, ?_, ?_⟩
  · simpa [staticGates, Holds, fixedValue, positionValue, literalPrefixValue,
      positionPrefixValue, LocalTests, proposed, previousBit, digits, cornerOn, presentOn, orBit] using tests
  · intro i
    simp [positionGates, Holds, positionValue, positionPrefixValue, exclusive,
      nonemptyPair, orBit, prefixProduct_succ]
  · intro i
    simp [literalGates, Holds, fixedValue, positionValue, literalValue,
      literalPrefixValue, firstOne, digits, prefixProduct_succ, prefixSum_succ]

end RSGPaper.EIGGridCircuit

end

-- From Work_EIGGridSoundness
section

set_option autoImplicit false

namespace RSGPaper.EIGGridCircuit

open EIGAmbientLabel EIGQuadraticGates EIGGateChains EIGSiteChecks
open EIGSyndrome (Position)

theorem tests_of_gates {m r : ℕ} (a : Bits (GridWidth m r)) (p : Position ((m + 1) + r))
    (marked : a (marker ((m + 1) + r) (m + 1)) = 1)
    (located : ∀ i, a (address (m + 1) i) = EIGAddressWires.bitAt p i)
    (all : ∀ g ∈ gates m r, Holds a g) :
    LocalTests p (a (output ((m + 1) + r) (m + 1))) (a (assignment ((m + 1) + r) (m + 1)))
      (a (seen ((m + 1) + r) (m + 1))) (fun i => a (read ((m + 1) + r) i)) := by
  let k := (m + 1) + r
  let l := m + 1
  let f := fixed k l
  let copies : Bits l := fun i => a (read k i)
  obtain ⟨main, positions, literals⟩ := (gatesParts a).mp all
  simp only [staticGates, List.forall_mem_cons, Holds] at main
  simp only [positionGates, List.forall_mem_cons, Holds] at positions
  simp only [literalGates, List.forall_mem_cons, Holds] at literals
  obtain ⟨zero, cornerStart, presentStart, earlierStart, lastStart, prevStart,
    notCorner, bad, outGate, outAssert, mismatchSign, matchSign, hitGate, overlapGate, xorGate,
    nextGate, scanGate, scanGuard, scanAssert, notSeen, terminalGate, terminalGuard, terminalAssert⟩ := main
  have left (i : Fin k) : a (atPosition l 0 i) = (p i).1 := located (i, false)
  have right (i : Fin k) : a (atPosition l 1 i) = (p i).2 := located (i, true)
  have excl (i : Fin k) : a (atPosition l 2 i) = exclusive (p i) := by
    rw [(positions i).1, left i, right i]
    rfl
  have both (i : Fin k) : a (atPosition l 3 i) = (p i).1 * (p i).2 := by
    rw [(positions i).2.1, left i, right i]
  have present (i : Fin k) : a (atPosition l 4 i) = nonemptyPair (p i) := by
    rw [(positions i).2.2.1, excl i, both i]
    rfl
  have digit (i : Fin l) : a (atPosition l 1 (i.castAdd r)) = digits p i := right (i.castAdd r)
  have cornerPrefix : (fun i => a (positionPrefix l 0 i)) = prefixProduct (fun j => exclusive (p j)) := by
    apply product_eq_of_steps
    · rw [cornerStart, marked, zero, add_zero]
    · intro i
      rw [(positions i).2.2.2.1, excl i]
  have presentPrefix : (fun i => a (positionPrefix l 1 i)) = prefixProduct (fun j => nonemptyPair (p j)) := by
    apply product_eq_of_steps
    · rw [presentStart, marked, zero, add_zero]
    · intro i
      rw [(positions i).2.2.2.2.1, present i]
  have earlierPrefix : (fun i => a (literalPrefix k 0 i)) = prefixProduct (fun j => 1 + digits p j) := by
    apply product_eq_of_steps
    · rw [earlierStart, marked, zero, add_zero]
    · intro i
      rw [(literals i).2.2.2.1, (literals i).1, marked, digit i]
  have lastPrefix : (fun i => a (literalPrefix k 1 i)) = prefixProduct (digits p) := by
    apply product_eq_of_steps
    · rw [lastStart, marked, zero, add_zero]
    · intro i
      rw [(literals i).2.2.2.2.1, digit i]
  have pivot (i : Fin l) : a (atLiteral k 2 i) = firstOne (digits p) i := by
    rw [(literals i).2.1, digit i, firstOne]
    rw [show a (literalPrefix k 0 i.castSucc) = _ from congrFun earlierPrefix i.castSucc]
  have prevPrefix : (fun i => a (literalPrefix k 2 i)) = prefixSum (fun j => firstOne (digits p) j * copies j) := by
    apply sum_eq_of_steps _ _ prevStart
    intro i
    rw [(literals i).2.2.2.2.2.1, (literals i).2.2.1, pivot i]
  have corner : a (positionPrefix l 0 (Fin.last k)) = cornerOn p := congrFun cornerPrefix _
  have nonempty : a (positionPrefix l 1 (Fin.last k)) = presentOn p := congrFun presentPrefix _
  have previous : a (literalPrefix k 2 (Fin.last l)) = previousBit p copies := congrFun prevPrefix _
  have last : a (literalPrefix k 1 (Fin.last l)) = prefixProduct (digits p) (Fin.last l) := congrFun lastPrefix _
  have hit : a (f 10) = a (output k l) * (1 + (a (assignment k l) + digits p 0)) := by
    rw [hitGate, matchSign, mismatchSign, marked, digit 0]
  have next : a (f 13) = proposed p (a (output k l)) (a (assignment k l)) copies := by
    rw [nextGate, xorGate, overlapGate, hit, previous]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [outGate, bad, notCorner, nonempty, corner, marked] at outAssert
    exact outAssert
  · rw [scanGuard, scanGate, corner, next] at scanAssert
    exact scanAssert
  · have h := terminalAssert.1
    rw [terminalGuard, terminalGate, notSeen, corner, last, marked] at h
    exact h

end RSGPaper.EIGGridCircuit

end

-- From Work_EIGKernelProjection
section

set_option autoImplicit false

namespace RSGPaper.EIGKernel

open EIGAmbientLabel EIGOrderedClosure
open EIGSyndrome (Position syndrome)

variable {k w z d : ℕ} {R : Rule w z}

def evalAt (i : Site k) : (Site k → Label R d) →* Label R d where
  toFun g := g i
  map_one' := rfl
  map_mul' _ _ := rfl

def localGroup (T : TapLayout k d) (wires : List (Wire k w)) : Subgroup (Label R d) :=
  (kernel T wires).map (evalAt 0)

theorem mem_localGroup_iff (T : TapLayout k d) (wires : List (Wire k w))
    (i : Site k) (a : Label R d) :
    a ∈ localGroup T wires ↔ ∃ g : Site k → Label R d, Allowed T wires g ∧ g i = a := by
  change (∃ g : Site k → Label R d, Allowed T wires g ∧ g 0 = a) ↔ _
  constructor
  · rintro ⟨g, allowed, value⟩
    refine ⟨fun j => g (j + -i), allowed.translate (-i), ?_⟩
    change g (i + -i) = a
    rw [add_neg_cancel, value]
  · rintro ⟨g, allowed, value⟩
    refine ⟨fun j => g (j + i), allowed.translate i, ?_⟩
    change g (0 + i) = a
    rw [zero_add, value]

abbrev Local (R : Rule w z) (T : TapLayout k d) (wires : List (Wire k w)) :=
  ↥(localGroup (R := R) T wires)

def forgetLocal (T : TapLayout k d) (wires : List (Wire k w)) :
    (Site k → Local R T wires) →* (Site k → Label R d) where
  toFun g i := (g i).val
  map_one' := rfl
  map_mul' _ _ := rfl

def regularKernel (T : TapLayout k d) (wires : List (Wire k w)) :
    Subgroup (Site k → Local R T wires) := (kernel T wires).comap (forgetLocal T wires)

theorem regularKernel_pairClosed (T : TapLayout k d) (wires : List (Wire k w)) :
    PairClosed (regularKernel (R := R) T wires) := by
  intro g matches_
  apply kernel_pairClosed T wires (forgetLocal T wires g)
  intro i j
  obtain ⟨b, inKernel, left, right⟩ := matches_ i j
  exact ⟨forgetLocal T wires b, inKernel, congrArg Subtype.val left, congrArg Subtype.val right⟩

def liftAllowed {T : TapLayout k d} {wires : List (Wire k w)} {g : Site k → Label R d}
    (allowed : Allowed T wires g) (i : Site k) : Local R T wires :=
  ⟨g i, (mem_localGroup_iff T wires i (g i)).mpr ⟨g, allowed, rfl⟩⟩

theorem liftAllowed_mem {T : TapLayout k d} {wires : List (Wire k w)} {g : Site k → Label R d}
    (allowed : Allowed T wires g) : liftAllowed allowed ∈ regularKernel T wires := allowed

theorem regularKernel_projects (T : TapLayout k d) (wires : List (Wire k w))
    (i : Site k) (a : Local R T wires) :
    ∃ g ∈ regularKernel T wires, g i = a := by
  obtain ⟨g, allowed, value⟩ := (mem_localGroup_iff T wires i a.val).mp a.property
  exact ⟨liftAllowed allowed, liftAllowed_mem allowed, Subtype.ext value⟩

/-- A central correction whose tap array realizes its parity gives a legal tuple in both halves. -/
theorem centralTuple_allowed (T : TapLayout k d) (wires : List (Wire k w))
    (a : EIGSyndrome.Array k) (y : Position k → ZMod 4)
    (aligned : ∀ p, parity (y p) = syndrome k a p) :
    Allowed (R := R) T wires (fun i => central (fun t => a (i.1 + T.offset t)) (y i.1) 0) := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro wire _ _ _
    change wire.test 0 = 0
    exact map_zero _
  · intro p h t
    change a (p + T.offset t) = a (p + T.offset t + T.offset T.origin)
    rw [T.origin_zero, add_zero]
  · intro p h
    change parity (y p) = tapSum T (fun t => a (p + T.offset t))
    rw [aligned, T.expands]
    rfl

end RSGPaper.EIGKernel

end

-- From Work_EIGShiftConditions
section

set_option autoImplicit false

namespace RSGPaper.EIGShiftConditions

open EIGAmbientLabel EIGKernel
open EIGSyndrome (Position syndrome)

variable {k w z d : ℕ} {R : Rule w z}

def phase (h : Bit) : ZMod 4 := if h = 0 then 1 else -1

@[simp] theorem phase_zero : phase 0 = 1 := rfl

theorem phase_add (h j : Bit) : phase (h + j) = phase h * phase j := by
  revert h j
  decide

theorem half_eq_or_flip (h j : Bit) : j = h ∨ j = h + 1 := by
  revert h j
  decide

theorem half_zero_or_one (h : Bit) : h = 0 ∨ h = 1 := by revert h; decide

def delta (v : Position k → ZMod 4) (a : Site k) (p : Position k) (h : Bit) : ZMod 4 :=
  phase h * (phase a.2 * v (p + a.1) - v p)

@[simp] theorem delta_zero (v : Position k → ZMod 4) (p : Position k) (h : Bit) :
    delta v 0 p h = 0 := by
  change phase h * (phase 0 * v (p + 0) - v p) = 0
  simp

theorem delta_compose (v : Position k → ZMod 4) (a b : Site k) (p : Position k) (h : Bit) :
    delta v a (p + b.1) (h + b.2) + delta v b p h = delta v (b + a) p h := by
  change phase (h + b.2) * (phase a.2 * v (p + b.1 + a.1) - v (p + b.1)) +
    phase h * (phase b.2 * v (p + b.1) - v p) =
    phase h * (phase (b.2 + a.2) * v (p + (b.1 + a.1)) - v p)
  rw [phase_add h b.2, phase_add b.2 a.2, add_assoc p b.1 a.1]
  ring

/-- The half-to-half difference of the mod-four coordinate records the position shift. -/
structure Permits (T : TapLayout k d) (wires : List (Wire k w)) (v : Position k → ZMod 4)
    (a : Site k) (g : Site k → Label R d) : Prop where
  bits_agree : ∀ p h j, (g (p, h)).bits = (g (p, j)).bits
  y_difference : ∀ p h, (g (p, h + 1)).y - (g (p, h)).y = delta v a p h
  flags_agree : ∀ p h j, (g (p, h)).flags = (g (p, j)).flags
  wire_zero : ∀ wire ∈ wires, ∀ p h,
    wire.test ((g (p, h)).bits, (g (p + wire.offset, h)).bits) = 0
  tap_reads : ∀ p h i, (g (p, h)).tap i = (g (p + T.offset i, h)).tap T.origin
  parity_eq : ∀ p h, parity (g (p, h)).y = tapSum T (g (p, h)).tap

theorem permits_zero_iff {T : TapLayout k d} {wires : List (Wire k w)}
    {v : Position k → ZMod 4} {g : Site k → Label R d} :
    Permits T wires v 0 g ↔ Allowed T wires g := by
  constructor
  · intro permits
    refine ⟨permits.bits_agree, ?_, permits.flags_agree, permits.wire_zero,
      permits.tap_reads, permits.parity_eq⟩
    intro p h j
    rcases half_eq_or_flip h j with rfl | rfl
    · rfl
    · exact ((sub_eq_zero.mp ((permits.y_difference p h).trans (delta_zero v p h))).symm)
  · intro allowed
    refine ⟨allowed.bits_agree, ?_, allowed.flags_agree, allowed.wire_zero,
      allowed.tap_reads, allowed.parity_eq⟩
    intro p h
    rw [allowed.y_agree p (h + 1) h, sub_self, delta_zero]

theorem Permits.compose {T : TapLayout k d} {wires : List (Wire k w)} {v : Position k → ZMod 4}
    {a b : Site k} {g f : Site k → Label R d}
    (left : Permits T wires v a g) (right : Permits T wires v b f) :
    Permits T wires v (b + a) (fun i => g (i + b) * f i) := by
  constructor
  · intro p h j
    change (g (p + b.1, h + b.2) * f (p, h)).bits = (g (p + b.1, j + b.2) * f (p, j)).bits
    simp only [mul_bits, left.bits_agree (p + b.1) (h + b.2) (j + b.2), right.bits_agree p h j]
  · intro p h
    have rearr : h + 1 + b.2 = h + b.2 + 1 := by abel
    change (g (p + b.1, h + 1 + b.2) * f (p, h + 1)).y -
      (g (p + b.1, h + b.2) * f (p, h)).y = delta v (b + a) p h
    rw [rearr]
    simp only [mul_y, left.bits_agree (p + b.1) (h + b.2 + 1) (h + b.2),
      right.bits_agree p (h + 1) h]
    calc
      _ = ((g (p + b.1, h + b.2 + 1)).y - (g (p + b.1, h + b.2)).y) +
            ((f (p, h + 1)).y - (f (p, h)).y) := by abel
      _ = _ := by
        rw [left.y_difference, right.y_difference, delta_compose]
  · intro p h j
    change (g (p + b.1, h + b.2) * f (p, h)).flags = (g (p + b.1, j + b.2) * f (p, j)).flags
    simp only [mul_flags, left.flags_agree (p + b.1) (h + b.2) (j + b.2), right.flags_agree p h j,
      left.bits_agree (p + b.1) (h + b.2) (j + b.2), right.bits_agree p h j]
  · intro wire member p h
    have rearr : p + wire.offset + b.1 = p + b.1 + wire.offset := by abel
    change wire.test (((g (p + b.1, h + b.2)).bits, (g (p + wire.offset + b.1, h + b.2)).bits) +
      ((f (p, h)).bits, (f (p + wire.offset, h)).bits)) = 0
    rw [rearr, map_add, left.wire_zero wire member, right.wire_zero wire member, add_zero]
  · intro p h i
    have rearr : p + T.offset i + b.1 = p + b.1 + T.offset i := by abel
    change (g (p + b.1, h + b.2) * f (p, h)).tap i =
      (g (p + T.offset i + b.1, h + b.2) * f (p + T.offset i, h)).tap T.origin
    rw [rearr]
    simp only [mul_tap, Pi.add_apply, left.tap_reads (p + b.1) (h + b.2) i, right.tap_reads p h i]
  · intro p h
    change parity (g (p + b.1, h + b.2) * f (p, h)).y = tapSum T (g (p + b.1, h + b.2) * f (p, h)).tap
    simp only [mul_parity, mul_tap, tapSum_add, left.parity_eq, right.parity_eq]

end RSGPaper.EIGShiftConditions

end

-- From Work_EIGShiftAction
section

set_option autoImplicit false

namespace RSGPaper.EIGShiftAction

open EIGAmbientLabel EIGKernel EIGOrderedClosure EIGShiftConditions
open EIGSyndrome (Position)

variable {k w z d : ℕ} {R : Rule w z}

def shiftedAt {I L : Type} [AddCommGroup I] [Group L] (a : I) (g : I → L) : Equiv.Perm (I × L) where
  toFun x := (x.1 + a, g x.1 * x.2)
  invFun x := (x.1 - a, (g (x.1 - a))⁻¹ * x.2)
  left_inv x := by simp
  right_inv x := by simp

@[simp] theorem shiftedAt_apply {I L : Type} [AddCommGroup I] [Group L] (a : I) (g : I → L) (x : I × L) :
    shiftedAt a g x = (x.1 + a, g x.1 * x.2) := rfl

theorem shiftedAt_zero {I L : Type} [AddCommGroup I] [Group L] (g : I → L) :
    shiftedAt 0 g = leftAt g := by ext x <;> simp

theorem shiftedAt_mul {I L : Type} [AddCommGroup I] [Group L] (a b : I) (g f : I → L) :
    shiftedAt a g * shiftedAt b f = shiftedAt (b + a) (fun i => g (i + b) * f i) := by
  apply Equiv.ext
  intro x
  change shiftedAt a g (shiftedAt b f x) = _
  simp [add_assoc, mul_assoc]

variable {T : TapLayout k d} {wires : List (Wire k w)}

abbrev Points (R : Rule w z) (T : TapLayout k d) (wires : List (Wire k w)) :=
  Site k × Local R T wires

def Eligible (v : Position k → ZMod 4) (f : Equiv.Perm (Points R T wires)) : Prop :=
  ∃ (a : Site k) (g : Site k → Local R T wires),
    Permits T wires v a (forgetLocal T wires g) ∧ f = shiftedAt a g

def HasShifts (R : Rule w z) (T : TapLayout k d) (wires : List (Wire k w))
    (v : Position k → ZMod 4) : Prop :=
  ∀ a : Site k, ∃ g : Site k → Local R T wires, Permits T wires v a (forgetLocal T wires g)

theorem eligible_kernel (v : Position k → ZMod 4) (g : Site k → Local R T wires)
    (ok : g ∈ regularKernel T wires) : Eligible v (leftAt g) :=
  ⟨0, g, permits_zero_iff.mpr ok, (shiftedAt_zero g).symm⟩

theorem eligible_mul {v : Position k → ZMod 4} {g f : Equiv.Perm (Points R T wires)}
    (left : Eligible v g) (right : Eligible v f) : Eligible v (g * f) := by
  obtain ⟨a, p, hp, rfl⟩ := left
  obtain ⟨b, q, hq, rfl⟩ := right
  exact ⟨b + a, fun i => p (i + b) * q i, hp.compose hq, shiftedAt_mul a b p q⟩

theorem eligible_posFixed {v : Position k → ZMod 4} {f : Equiv.Perm (Points R T wires)}
    (member : Eligible v f) (fixed : ∀ x, (f x).1 = x.1) :
    ∃ g ∈ regularKernel T wires, f = leftAt g := by
  obtain ⟨a, p, hp, rfl⟩ := member
  have atZero := fixed (0, 1)
  change 0 + a = 0 at atZero
  have zero : a = 0 := by simpa using atZero
  subst a
  exact ⟨p, permits_zero_iff.mp hp, shiftedAt_zero p⟩

def action (v : Position k → ZMod 4) (shifts : HasShifts R T wires v) :
    Subgroup (Equiv.Perm (Points R T wires)) where
  carrier := {g | Eligible v g}
  one_mem' := by
    have identity : leftAt (1 : Site k → Local R T wires) = 1 := by
      apply Equiv.ext
      intro x
      simp
    rw [← identity]
    exact eligible_kernel v 1 (regularKernel T wires).one_mem
  mul_mem' := eligible_mul
  inv_mem' {f} member := by
    change Eligible v f at member
    change Eligible v f⁻¹
    have represented := member
    obtain ⟨a, p, _, form⟩ := represented
    obtain ⟨q, hq⟩ := shifts (-a)
    let undo := shiftedAt (-a) q
    have legal : Eligible v undo := ⟨-a, q, hq, rfl⟩
    have fixed (x : Points R T wires) : ((f * undo) x).1 = x.1 := by
      rw [form]
      change (shiftedAt a p (shiftedAt (-a) q x)).1 = x.1
      simp [add_assoc]
    obtain ⟨g, hg, product⟩ := eligible_posFixed (eligible_mul member legal) fixed
    have auxiliary := eligible_kernel v g⁻¹ ((regularKernel T wires).inv_mem hg)
    have invLabel : (leftAt g : Equiv.Perm (Points R T wires)) * leftAt g⁻¹ = 1 := by
      apply Equiv.ext
      intro x
      change leftAt g (leftAt g⁻¹ x) = x
      simp [← mul_assoc]
    have inverse : f⁻¹ = undo * leftAt g⁻¹ := by
      apply mul_left_cancel (a := f)
      rw [mul_inv_cancel, ← mul_assoc, product, invLabel]
    rw [inverse]
    exact eligible_mul legal auxiliary

theorem action_positions (v : Position k → ZMod 4) (shifts : HasShifts R T wires v) :
    TranslatesPositions (I := Multiplicative (Site k)) (action v shifts) := by
  intro f member
  obtain ⟨a, p, _, rfl⟩ := (show Eligible v f from member)
  refine ⟨Multiplicative.ofAdd a, ?_⟩
  intro x
  change Multiplicative.toAdd x.1 + a = a + Multiplicative.toAdd x.1
  exact add_comm _ _

theorem action_kernel (v : Position k → ZMod 4) (shifts : HasShifts R T wires v) :
    IsPositionKernel (action v shifts) (regularKernel T wires) :=
  ⟨fun _ member fixed => eligible_posFixed member fixed, fun g ok => eligible_kernel v g ok⟩

theorem action_closed (v : Position k → ZMod 4) (shifts : HasShifts R T wires v) :
    closure (action v shifts) = action v shifts :=
  closed_of_pairClosed_kernel (I := Multiplicative (Site k)) (action v shifts)
    (regularKernel T wires) (action_positions v shifts) (action_kernel v shifts)
    (regularKernel_pairClosed T wires)

theorem action_transitive (v : Position k → ZMod 4) (shifts : HasShifts R T wires v) :
    ∀ x y : Points R T wires, ∃ a ∈ action v shifts, a x = y := by
  apply transitive_of_positions_and_projections (action v shifts) (regularKernel T wires) _
    (action_kernel v shifts).2 (regularKernel_projects T wires)
  intro x y
  obtain ⟨g, allowed⟩ := shifts (y.1 - x.1)
  refine ⟨shiftedAt (y.1 - x.1) g, ⟨_, g, allowed, rfl⟩, ?_⟩
  change x.1 + (y.1 - x.1) = y.1
  abel

end RSGPaper.EIGShiftAction

end

-- From Work_EIGSourceLifts
section

set_option autoImplicit false

namespace RSGPaper.EIGSourceLifts

open EIGAmbientLabel EIGKernel EIGShiftConditions EIGShiftAction
open EIGSyndrome (Position Corner syndrome expansion)

variable {k w z d : ℕ} {R : Rule w z} {T : TapLayout k d} {wires : List (Wire k w)}

def bitLift (b : Bit) : ZMod 4 := if b = 0 then 0 else 1

@[simp] theorem parity_bitLift (b : Bit) : parity (bitLift b) = b := by revert b; decide

theorem sub_bit_eq_add (a b : Bit) : a - b = a + b := by revert a b; decide

@[simp] theorem phase_one : phase 1 = -1 := rfl

@[simp] theorem flip_one : (1 : Bit) + 1 = 0 := by decide

def halfLabel (T : TapLayout k d) (a : EIGSyndrome.Array k) (y : Position k → ZMod 4)
    (i : Site k) : Label R d :=
  if i.2 = 0 then 1 else central (fun t => a (i.1 + T.offset t)) (y i.1) 0

@[simp] theorem halfLabel_zero (T : TapLayout k d) (a : EIGSyndrome.Array k)
    (y : Position k → ZMod 4) (p : Position k) : halfLabel (R := R) T a y (p, 0) = 1 := by
  simp [halfLabel]

@[simp] theorem halfLabel_one (T : TapLayout k d) (a : EIGSyndrome.Array k)
    (y : Position k → ZMod 4) (p : Position k) :
    halfLabel (R := R) T a y (p, 1) = central (fun t => a (p + T.offset t)) (y p) 0 := by
  simp [halfLabel]

theorem halfLabel_y (T : TapLayout k d) (a : EIGSyndrome.Array k) (y : Position k → ZMod 4)
    (p : Position k) (h : Bit) :
    (halfLabel (R := R) T a y (p, h)).y = if h = 0 then 0 else y p := by
  unfold halfLabel
  split <;> rfl

def halfLift (T : TapLayout k d) (wires : List (Wire k w)) (a : EIGSyndrome.Array k)
    (y : Position k → ZMod 4) (aligned : ∀ p, parity (y p) = syndrome k a p)
    (i : Site k) : Local R T wires :=
  ⟨halfLabel T a y i, by
    unfold halfLabel
    split_ifs with h
    · exact (localGroup T wires).one_mem
    · apply (mem_localGroup_iff T wires i _).mpr
      exact ⟨_, centralTuple_allowed T wires a y aligned, rfl⟩⟩

theorem halfLift_permits (v : Position k → ZMod 4) (s : Site k) (a : EIGSyndrome.Array k)
    (y : Position k → ZMod 4) (aligned : ∀ p, parity (y p) = syndrome k a p)
    (difference : ∀ p h, (halfLabel (R := R) T a y (p, h + 1)).y -
      (halfLabel (R := R) T a y (p, h)).y = EIGShiftConditions.delta v s p h) :
    Permits T wires v s (forgetLocal T wires (halfLift (R := R) T wires a y aligned)) := by
  change Permits T wires v s (halfLabel T a y)
  let both : Site k → Label R d := fun i => central (fun t => a (i.1 + T.offset t)) (y i.1) 0
  have allowed : Allowed T wires both := centralTuple_allowed T wires a y aligned
  have bitsZero (i : Site k) : (halfLabel (R := R) T a y i).bits = 0 := by
    unfold halfLabel
    split <;> rfl
  have flagsZero (i : Site k) : (halfLabel (R := R) T a y i).flags = 0 := by
    unfold halfLabel
    split <;> rfl
  refine ⟨?_, difference, ?_, ?_, ?_, ?_⟩
  · intro p h j
    rw [bitsZero, bitsZero]
  · intro p h j
    rw [flagsZero, flagsZero]
  · intro wire member p h
    rw [bitsZero, bitsZero]
    exact map_zero _
  · intro p h t
    rcases half_zero_or_one h with rfl | rfl
    · simp only [halfLabel_zero]
      rfl
    · simp only [halfLabel_one]
      exact allowed.tap_reads p 1 t
  · intro p h
    rcases half_zero_or_one h with rfl | rfl
    · rw [halfLabel_zero]
      change parity 0 = tapSum T 0
      simp
    · rw [halfLabel_one]
      exact allowed.parity_eq p 1

def encoded (values : Corner k → Bit) : Position k → ZMod 4 := fun p => bitLift (expansion values p)

def shiftHeight (values : Corner k → Bit) (a : Position k) (p : Position k) : ZMod 4 :=
  encoded values (p + a) - encoded values p

theorem shiftHeight_aligned (values : Corner k → Bit) (a : Position k) (e : EIGSyndrome.Array k)
    (preimage : syndrome k e = EIGSyndrome.difference a (expansion values)) :
    ∀ p, parity (shiftHeight values a p) = syndrome k e p := by
  intro p
  rw [shiftHeight, map_sub, preimage]
  simp [encoded, sub_bit_eq_add, add_comm]

theorem base_with_taps_legal (values : Corner k → Bit) (a : Position k) (e : EIGSyndrome.Array k)
    (he : syndrome k e = EIGSyndrome.difference a (expansion values)) :
    Permits T wires (encoded values) (a, 0)
      (forgetLocal T wires (halfLift (R := R) T wires e (shiftHeight values a) (shiftHeight_aligned values a e he))) := by
  let y := shiftHeight values a
  have aligned := shiftHeight_aligned values a e he
  refine halfLift_permits _ _ _ _ aligned ?_
  intro p h
  rcases half_zero_or_one h with rfl | rfl
  · simp only [zero_add, halfLabel_one, halfLabel_zero]
    change y p - 0 = EIGShiftConditions.delta (encoded values) (a, 0) p 0
    simp [EIGShiftConditions.delta, y, shiftHeight]
  · simp only [flip_one, halfLabel_zero, halfLabel_one]
    change 0 - y p = EIGShiftConditions.delta (encoded values) (a, 0) p 1
    simp [EIGShiftConditions.delta, y, shiftHeight]

theorem base_lift_legal (values : Corner k → Bit) (a : Position k) :
    ∃ g : Site k → Local R T wires, Permits T wires (encoded values) (a, 0) (forgetLocal T wires g) := by
  obtain ⟨e, he⟩ := EIGSyndrome.expansion_translation_in_range values a
  exact ⟨halfLift T wires e (shiftHeight values a) (shiftHeight_aligned values a e he), base_with_taps_legal values a e he⟩

def swapHeight (values : Corner k → Bit) (p : Position k) : ZMod 4 := twiceBit (expansion values p)

theorem swapHeight_aligned (values : Corner k → Bit) (p : Position k) :
    parity (swapHeight values p) = syndrome k 0 p := by simp [swapHeight]

def swapLabels (T : TapLayout k d) (wires : List (Wire k w)) (values : Corner k → Bit) :
    Site k → Local R T wires := halfLift T wires 0 (swapHeight values) (swapHeight_aligned values)

theorem swapLabels_permits (values : Corner k → Bit) :
    Permits T wires (encoded values) (0, 1) (forgetLocal T wires (swapLabels (R := R) T wires values)) := by
  apply halfLift_permits
  intro p h
  change (halfLabel (R := R) T 0 (swapHeight values) (p, h + 1)).y -
    (halfLabel (R := R) T 0 (swapHeight values) (p, h)).y =
    phase h * (phase 1 * encoded values (p + 0) - encoded values p)
  rw [add_zero, halfLabel_y, halfLabel_y]
  unfold swapHeight encoded
  generalize expansion values p = b
  revert b h
  decide

theorem all_shifts (values : Corner k → Bit) : HasShifts R T wires (encoded values) := by
  rintro ⟨p, h⟩
  rcases half_zero_or_one h with rfl | rfl
  · exact base_lift_legal values p
  · obtain ⟨g, base⟩ := base_lift_legal (R := R) (T := T) (wires := wires) values p
    have sum : (p, (0 : Bit)) + (0, 1) = (p, 1) := by simp
    refine ⟨fun i => swapLabels T wires values (i + (p, 0)) * g i, ?_⟩
    have legal := (swapLabels_permits (R := R) (T := T) (wires := wires) values).compose base
    rwa [sum] at legal

def sourceAction (T : TapLayout k d) (wires : List (Wire k w)) (values : Corner k → Bit) :
    Subgroup (Equiv.Perm (Points R T wires)) := action (encoded values) (all_shifts values)

theorem sourceAction_closed (values : Corner k → Bit) :
    EIGOrderedClosure.closure (sourceAction (R := R) T wires values) = sourceAction T wires values :=
  action_closed _ _

theorem sourceAction_transitive (values : Corner k → Bit) :
    ∀ x y : Points R T wires, ∃ f ∈ sourceAction T wires values, f x = y := action_transitive _ _

end RSGPaper.EIGSourceLifts

end

-- From Work_EIGSourceSquare
section

set_option autoImplicit false

namespace RSGPaper.EIGSourceSquare

open EIGAmbientLabel EIGKernel EIGOrderedClosure EIGShiftAction EIGSourceLifts
open EIGSyndrome (Corner Position expansion)

variable {k w z d : ℕ} {R : Rule w z} {T : TapLayout k d} {wires : List (Wire k w)}

def rho (T : TapLayout k d) (wires : List (Wire k w)) (values : Corner k → Bit) :
    Equiv.Perm (Points R T wires) := shiftedAt (0, 1) (swapLabels T wires values)

theorem rho_mem (values : Corner k → Bit) : rho (R := R) T wires values ∈ sourceAction T wires values :=
  ⟨(0, 1), swapLabels T wires values, swapLabels_permits values, rfl⟩

def correction (T : TapLayout k d) (wires : List (Wire k w)) (values : Corner k → Bit) (p : Position k) :
    Local R T wires := swapLabels T wires values (p, 1)

theorem correction_val (values : Corner k → Bit) (p : Position k) :
    (correction (R := R) T wires values p).val = central 0 (swapHeight values p) 0 := by
  change halfLabel (R := R) T 0 (swapHeight values) (p, 1) = central 0 (swapHeight values p) 0
  rw [halfLabel_one]
  rfl

theorem correction_commutes (values : Corner k → Bit) (p : Position k) (a : Local R T wires) :
    Commute (correction T wires values p) a :=
  Subtype.ext (central_commutes _ a.val (by rw [correction_val]; rfl))

@[simp] theorem rho_zero (values : Corner k → Bit) (p : Position k) (a : Local R T wires) :
    rho T wires values ((p, 0), a) = ((p, 1), a) := by
  have label : swapLabels (R := R) T wires values (p, 0) = 1 := by
    apply Subtype.ext
    exact halfLabel_zero T 0 (swapHeight values) p
  simp [rho, label]

@[simp] theorem rho_one (values : Corner k → Bit) (p : Position k) (a : Local R T wires) :
    rho T wires values ((p, 1), a) = ((p, 0), correction T wires values p * a) := by
  simp [rho, correction]

def reverser (T : TapLayout k d) (wires : List (Wire k w)) (values : Corner k → Bit)
    (g : Site k → Local R T wires) : Equiv.Perm (Points R T wires) := rho T wires values * leftAt g

@[simp] theorem reverser_zero (values : Corner k → Bit) (g : Site k → Local R T wires)
    (p : Position k) (a : Local R T wires) :
    reverser T wires values g ((p, 0), a) = ((p, 1), g (p, 0) * a) := by
  change rho T wires values ((p, 0), g (p, 0) * a) = _
  simp

@[simp] theorem reverser_one (values : Corner k → Bit) (g : Site k → Local R T wires)
    (p : Position k) (a : Local R T wires) :
    reverser T wires values g ((p, 1), a) = ((p, 0), correction T wires values p * (g (p, 1) * a)) := by
  change rho T wires values ((p, 1), g (p, 1) * a) = _
  simp

theorem reverser_mem (values : Corner k → Bit) (g : Site k → Local R T wires)
    (ok : g ∈ regularKernel T wires) : reverser T wires values g ∈ sourceAction T wires values :=
  (sourceAction T wires values).mul_mem (rho_mem values) ((action_kernel _ _).2 g ok)

def squareLabel (T : TapLayout k d) (wires : List (Wire k w)) (values : Corner k → Bit)
    (g : Site k → Local R T wires) (p : Position k) (h : Bit) : Local R T wires :=
  correction T wires values p * (g (p, h + 1) * g (p, h))

theorem reverser_squared (values : Corner k → Bit) (g : Site k → Local R T wires)
    (p : Position k) (h : Bit) (a : Local R T wires) :
    (reverser T wires values g ^ 2) ((p, h), a) = ((p, h), squareLabel T wires values g p h * a) := by
  rw [pow_two]
  change reverser T wires values g (reverser T wires values g ((p, h), a)) = _
  rcases EIGShiftConditions.half_zero_or_one h with rfl | rfl
  · simp only [reverser_zero, reverser_one, squareLabel, zero_add, mul_assoc]
  · simp only [reverser_one, reverser_zero, squareLabel, flip_one]
    rw [← mul_assoc (g (p, 0)) (correction T wires values p),
      (correction_commutes values p (g (p, 0))).eq.symm]
    simp only [mul_assoc]

theorem squareLabel_val (values : Corner k → Bit) (g : Site k → Local R T wires)
    (ok : g ∈ regularKernel T wires) (p : Position k) (h : Bit) :
    (squareLabel T wires values g p h).val =
      central ((g (p, h + 1)).val.tap + (g (p, h)).val.tap)
        (twiceBit (expansion values p + (parity (g (p, h)).val.y +
          R.output.value (g (p, h)).val.bits (g (p, h)).val.bits)))
        (R.flags.value (g (p, h)).val.bits (g (p, h)).val.bits) := by
  have allowed : Allowed T wires (forgetLocal T wires g) := ok
  change (correction T wires values p).val * ((g (p, h + 1)).val * (g (p, h)).val) = _
  rw [correction_val, swapHeight]
  have sameBits : (g (p, h)).val.bits = (g (p, h + 1)).val.bits := allowed.bits_agree p h (h + 1)
  have sameY : (g (p, h)).val.y = (g (p, h + 1)).val.y := allowed.y_agree p h (h + 1)
  have sameFlags : (g (p, h)).val.flags = (g (p, h + 1)).val.flags := allowed.flags_agree p h (h + 1)
  rw [corrected_half_product _ _ sameBits sameY sameFlags, ← sameBits, ← sameY]

theorem squareLabel_halves (values : Corner k → Bit) (g : Site k → Local R T wires)
    (ok : g ∈ regularKernel T wires) (p : Position k) :
    squareLabel T wires values g p 1 = squareLabel T wires values g p 0 := by
  have allowed : Allowed T wires (forgetLocal T wires g) := ok
  have sameBits : (g (p, 1)).val.bits = (g (p, 0)).val.bits := allowed.bits_agree p 1 0
  have sameY : (g (p, 1)).val.y = (g (p, 0)).val.y := allowed.y_agree p 1 0
  apply Subtype.ext
  simp only [squareLabel_val values g ok, flip_one, zero_add, sameBits, sameY]
  rw [add_comm (g (p, 0)).val.tap (g (p, 1)).val.tap]

theorem squareLabel_one_iff (values : Corner k → Bit) (g : Site k → Local R T wires)
    (ok : g ∈ regularKernel T wires) (p : Position k) :
    squareLabel T wires values g p 0 = 1 ↔
      (g (p, 1)).val.tap + (g (p, 0)).val.tap = 0 ∧
      expansion values p + (parity (g (p, 0)).val.y +
        R.output.value (g (p, 0)).val.bits (g (p, 0)).val.bits) = 0 ∧
      R.flags.value (g (p, 0)).val.bits (g (p, 0)).val.bits = 0 := by
  have allowed : Allowed T wires (forgetLocal T wires g) := ok
  have sameBits : (g (p, 0)).val.bits = (g (p, 1)).val.bits := allowed.bits_agree p 0 1
  have sameY : (g (p, 0)).val.y = (g (p, 1)).val.y := allowed.y_agree p 0 1
  have sameFlags : (g (p, 0)).val.flags = (g (p, 1)).val.flags := allowed.flags_agree p 0 1
  rw [← Subtype.coe_inj]
  change (correction T wires values p).val * ((g (p, 1)).val * (g (p, 0)).val) = 1 ↔ _
  rw [correction_val, swapHeight]
  rw [corrected_half_product_eq_one _ _ sameBits sameY sameFlags, ← sameBits, ← sameY]

theorem reverser_sq_eq_one (values : Corner k → Bit) (g : Site k → Local R T wires)
    (ok : g ∈ regularKernel T wires) :
    reverser T wires values g ^ 2 = 1 ↔ ∀ p, squareLabel T wires values g p 0 = 1 := by
  constructor
  · intro square p
    have h := congrArg (fun f : Equiv.Perm (Points R T wires) => f ((p, 0), 1)) square
    rw [reverser_squared] at h
    simpa using congrArg Prod.snd h
  · intro h
    apply Equiv.ext
    rintro ⟨⟨p, half⟩, a⟩
    rw [reverser_squared]
    have localSquare : squareLabel T wires values g p half = 1 := by
      rcases EIGShiftConditions.half_zero_or_one half with rfl | rfl
      · exact h p
      · rw [squareLabel_halves values g ok p, h p]
    simp [localSquare]

end RSGPaper.EIGSourceSquare

end

-- From Work_EIGSourcePin
section

set_option autoImplicit false

namespace RSGPaper.EIGSourcePin

open EIGAmbientLabel EIGKernel EIGOrderedClosure EIGShiftAction EIGSourceLifts EIGSourceSquare
open EIGSyndrome (Corner Position expansion)

variable {k w z d : ℕ} {R : Rule w z} {T : TapLayout k d} {wires : List (Wire k w)}

def start (R : Rule w z) (T : TapLayout k d) (wires : List (Wire k w)) : Points R T wires := (0, 1)

def finish (pin : Local R T wires) : Points R T wires := ((0, 1), pin)

theorem start_ne_finish (pin : Local R T wires) : start R T wires ≠ finish pin := by
  intro eq
  have half : (0 : Bit) = 1 := congrArg (fun x : Points R T wires => x.1.2) eq
  exact zero_ne_one half

abbrev PinnedWitness (values : Corner k → Bit) (pin : Local R T wires) (m : ℕ) :=
  ∃ f ∈ closure (sourceAction T wires values), f ^ m = 1 ∧ f (start R T wires) = finish pin ∧
    f (finish pin) = start R T wires

theorem normal_form (values : Corner k → Bit) (pin : Local R T wires)
    (f : Equiv.Perm (Points R T wires)) (member : f ∈ sourceAction T wires values)
    (sends : f (start R T wires) = finish pin) :
    ∃ g ∈ regularKernel T wires, f = reverser T wires values g ∧ g 0 = pin := by
  have positions (x : Points R T wires) : (f x).1 = x.1 + (0, 1) := by
    obtain ⟨shift, g, _, form⟩ := (show Eligible (encoded values) f from member)
    have shift_eq : shift = (0, 1) := by
      have h := congrArg Prod.fst sends
      rw [form] at h
      change 0 + shift = (0, 1) at h
      simpa only [zero_add] using h
    rw [form, shift_eq]
    rfl
  let a := rho (R := R) T wires values
  let b := a⁻¹ * f
  have legal : b ∈ sourceAction T wires values :=
    (sourceAction T wires values).mul_mem ((sourceAction T wires values).inv_mem (rho_mem values)) member
  have prod : a * b = f := by simp [a, b]
  have fixed (x : Points R T wires) : (b x).1 = x.1 := by
    have h := congrArg (fun g : Equiv.Perm (Points R T wires) => (g x).1) prod
    change (b x).1 + (0, 1) = (f x).1 at h
    rw [positions] at h
    exact add_right_cancel h
  obtain ⟨g, hg, gEq⟩ := (action_kernel _ _).1 b legal fixed
  have fEq : f = reverser T wires values g := by
    rw [← prod, gEq]
    rfl
  refine ⟨g, hg, fEq, ?_⟩
  rw [fEq] at sends
  change reverser T wires values g (((0 : Position k), 0), 1) = ((0, 1), pin) at sends
  rw [reverser_zero, mul_one] at sends
  exact congrArg Prod.snd sends

theorem reverser_sends (values : Corner k → Bit) (pin : Local R T wires) (g : Site k → Local R T wires)
    (atPin : g 0 = pin) : reverser T wires values g (start R T wires) = finish pin := by
  change reverser T wires values g (((0 : Position k), 0), 1) = _
  rw [reverser_zero, mul_one]
  exact Prod.ext rfl atPin

theorem reverser_returns (values : Corner k → Bit) (pin : Local R T wires) (g : Site k → Local R T wires)
    (atPin : g 0 = pin) (squareAtPin : squareLabel T wires values g 0 0 = 1) :
    reverser T wires values g (finish pin) = start R T wires := by
  calc
    _ = (reverser T wires values g ^ 2) (start R T wires) := by
      rw [← reverser_sends values pin g atPin, pow_two]
      rfl
    _ = _ := by
      change (reverser T wires values g ^ 2) (((0 : Position k), 0), 1) = _
      rw [reverser_squared, squareAtPin, one_mul]
      rfl

theorem pinned_sq_iff (values : Corner k → Bit) (pin : Local R T wires) :
    PinnedWitness values pin 2 ↔
      ∃ g ∈ regularKernel T wires, g 0 = pin ∧ ∀ p, squareLabel T wires values g p 0 = 1 := by
  rw [PinnedWitness, sourceAction_closed]
  constructor
  · rintro ⟨f, member, sq, sends, _⟩
    obtain ⟨g, hg, rfl, atPin⟩ := normal_form values pin f member sends
    exact ⟨g, hg, atPin, (reverser_sq_eq_one values g hg).mp sq⟩
  · rintro ⟨g, hg, atPin, localSq⟩
    exact ⟨reverser T wires values g, reverser_mem values g hg,
      (reverser_sq_eq_one values g hg).mpr localSq, reverser_sends values pin g atPin,
      reverser_returns values pin g atPin (localSq 0)⟩

theorem squareLabel_order_two (values : Corner k → Bit) (g : Site k → Local R T wires)
    (ok : g ∈ regularKernel T wires) (p : Position k) (h : Bit) :
    squareLabel T wires values g p h ^ 2 = 1 := by
  apply Subtype.ext
  change ((squareLabel T wires values g p h).val) ^ 2 = 1
  rw [squareLabel_val values g ok, square_eq]
  simp [central]
  rfl

theorem reverser_fourth (values : Corner k → Bit) (g : Site k → Local R T wires)
    (ok : g ∈ regularKernel T wires) : reverser T wires values g ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_two]
  apply Equiv.ext
  rintro ⟨⟨p, h⟩, a⟩
  change (reverser T wires values g ^ 2) ((reverser T wires values g ^ 2) ((p, h), a)) = ((p, h), a)
  rw [reverser_squared, reverser_squared, ← mul_assoc, ← pow_two, squareLabel_order_two values g ok, one_mul]

theorem pinned_fourth (values : Corner k → Bit) (pin : Local R T wires) (g : Site k → Local R T wires)
    (ok : g ∈ regularKernel T wires) (atPin : g 0 = pin)
    (squareAtPin : squareLabel T wires values g 0 0 = 1) : PinnedWitness values pin 4 :=
  ⟨reverser T wires values g, le_closure _ (reverser_mem values g ok), reverser_fourth values g ok,
    reverser_sends values pin g atPin, reverser_returns values pin g atPin squareAtPin⟩

end RSGPaper.EIGSourcePin

end

-- From Work_EIGSourceConstraints
section

set_option autoImplicit false

namespace RSGPaper.EIGSourceConstraints

open EIGAmbientLabel EIGKernel EIGShiftAction EIGSourceSquare EIGSourcePin
open EIGSyndrome (Corner Position Array expansion syndrome cornerPosition)

variable {k w z d : ℕ} {R : Rule w z} {T : TapLayout k d} {wires : List (Wire k w)}

def Wired (wires : List (Wire k w)) (a : Position k → Bits w) : Prop :=
  ∀ wire ∈ wires, ∀ p, wire.test (a p, a (p + wire.offset)) = 0

def flags (R : Rule w z) (a : Bits w) : Bits z := R.flags.value a a

def output (R : Rule w z) (a : Bits w) : Bit := R.output.value a a

def rawLabel (R : Rule w z) (d : ℕ) (a : Bits w) : Label R d := ⟨a, 0, 0, 0⟩

theorem rawAllowed (a : Position k → Bits w) (wired : Wired wires a) :
    Allowed T wires (fun i => rawLabel R d (a i.1)) := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, fun _ _ _ => rfl, ?_⟩
  · intro wire member p _
    exact wired wire member p
  · intro p h
    change parity 0 = tapSum T 0
    simp

def rawPin (a : Position k → Bits w) (wired : Wired wires a) : Local R T wires :=
  liftAllowed (rawAllowed a wired) 0

theorem rawWitness_pin (pin : Local R T wires) (a : Position k → Bits w) (wired : Wired wires a)
    (agrees : pin.val = rawLabel R d (a 0)) : liftAllowed (rawAllowed (T := T) a wired) 0 = pin :=
  Subtype.ext agrees.symm

theorem rawWitness_local_square (values : Corner k → Bit) (a : Position k → Bits w) (wired : Wired wires a)
    (p : Position k) (flagZero : flags R (a p) = 0) (outputs : output R (a p) = expansion values p) :
    squareLabel T wires values (liftAllowed (rawAllowed (R := R) a wired)) p 0 = 1 := by
  have ok := liftAllowed_mem (rawAllowed (R := R) (T := T) a wired)
  apply (squareLabel_one_iff values _ ok p).mpr
  change (0 : Bits d) + 0 = 0 ∧ expansion values p + (parity 0 + output R (a p)) = 0 ∧
    flags R (a p) = 0
  simp [outputs, flagZero, EIGSyndrome.bit_add_self]

theorem pinned_complete (values : Corner k → Bit) (pin : Local R T wires) (a : Position k → Bits w)
    (wired : Wired wires a) (agrees : pin.val = rawLabel R d (a 0))
    (flagZero : ∀ p, flags R (a p) = 0) (outputs : ∀ p, output R (a p) = expansion values p) :
    PinnedWitness values pin 2 := by
  refine (pinned_sq_iff values pin).mpr ⟨liftAllowed (rawAllowed a wired),
    liftAllowed_mem _, rawWitness_pin pin a wired agrees, ?_⟩
  intro p
  exact rawWitness_local_square values a wired p (flagZero p) (outputs p)

theorem pinned_has_fourth (values : Corner k → Bit) (pin : Local R T wires) (a : Position k → Bits w)
    (wired : Wired wires a) (agrees : pin.val = rawLabel R d (a 0))
    (flagZero : flags R (a 0) = 0) (outputs : output R (a 0) = expansion values 0) :
    PinnedWitness values pin 4 :=
  pinned_fourth values pin (liftAllowed (rawAllowed a wired)) (liftAllowed_mem _)
    (rawWitness_pin pin a wired agrees) (rawWitness_local_square values a wired 0 flagZero outputs)

theorem bit_equation (v p q : Bit) : v + (p + q) = 0 → p = q + v := by
  revert v p q
  decide

/-- Reading the half-zero fields of an involution gives the tested labels and a syndrome witness. -/
theorem pinned_extract (values : Corner k → Bit) (pin : Local R T wires) (has : PinnedWitness values pin 2) :
    ∃ a : Position k → Bits w, Wired wires a ∧ a 0 = pin.val.bits ∧ (∀ p, flags R (a p) = 0) ∧
      ∃ e : Array k, syndrome k e = (fun p => output R (a p)) + expansion values := by
  obtain ⟨g, ok, atPin, allSq⟩ := (pinned_sq_iff values pin).mp has
  have allowed : Allowed T wires (forgetLocal T wires g) := ok
  let a (p : Position k) := (g (p, 0)).val.bits
  let e (p : Position k) := (g (p, 0)).val.tap T.origin
  refine ⟨a, ?_, congrArg (fun x : Local R T wires => x.val.bits) atPin, ?_, e, ?_⟩
  · intro wire member p
    exact allowed.wire_zero wire member p 0
  · intro p
    exact ((squareLabel_one_iff values g ok p).mp (allSq p)).2.2
  · funext p
    have equation := ((squareLabel_one_iff values g ok p).mp (allSq p)).2.1
    change syndrome k e p = output R (a p) + expansion values p
    have syndrome_eq : parity (g (p, 0)).val.y = syndrome k e p := allowed.parity_syndrome p 0
    rw [← syndrome_eq]
    exact bit_equation _ _ _ equation

theorem input_from_syndrome (values : Corner k → Bit) (a : Position k → Bits w) (e : Array k)
    (vanishes : ∀ p, (∀ j, p j ≠ 0) → (¬ ∃ c, p = cornerPosition c) → output R (a p) = 0)
    (eq : syndrome k e = (fun p => output R (a p)) + expansion values) (c : Corner k) :
    output R (a (cornerPosition c)) = values c :=
  EIGSyndrome.syndrome_recovers_data values (fun p => output R (a p)) e vanishes eq c

end RSGPaper.EIGSourceConstraints

end

-- From Work_EIGGridWiring
section

set_option autoImplicit false

namespace RSGPaper.EIGGridWiring

open EIGAmbientLabel EIGKernel EIGAddressWires EIGGridCircuit EIGCornerMasks
open EIGSourceConstraints (Wired)
open EIGSyndrome (Position direction)

abbrev GridSites (m r : ℕ) := Position ((m + 1) + r)
abbrev Labeling (m r : ℕ) := GridSites m r → Bits (GridWidth m r)

def directions (k : ℕ) : List (Fin k × Bool) :=
  (List.finRange k).flatMap fun i => [(i, false), (i, true)]

@[simp] theorem mem_directions {k : ℕ} (d : Fin k × Bool) : d ∈ directions k := by
  rcases d with ⟨j, b⟩
  cases b <;> exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by simp⟩

def markerWire (m r : ℕ) (j : Fin ((m + 1) + r) × Bool) : Wire ((m + 1) + r) (GridWidth m r) :=
  let c := marker ((m + 1) + r) (m + 1)
  readWire (direction j.1 j.2) c c

def addrWire (m r : ℕ) (j i : Fin ((m + 1) + r) × Bool) : Wire ((m + 1) + r) (GridWidth m r) :=
  let offset := direction j.1 j.2
  addressWire offset (marker ((m + 1) + r) (m + 1)) (address (m + 1) i) (bitAt offset i)

def predWire (m r : ℕ) (j : Fin (m + 1)) : Wire ((m + 1) + r) (GridWidth m r) :=
  readWire (prefixMask r j) (read ((m + 1) + r) j) (seen ((m + 1) + r) (m + 1))

def rowWire (m r : ℕ) (j : Fin r) : Wire ((m + 1) + r) (GridWidth m r) :=
  let a := assignment ((m + 1) + r) (m + 1)
  readWire (rowMask (m + 1) j) a a

def signWire (m r : ℕ) : Wire ((m + 1) + r) (GridWidth m r) :=
  let a := assignment ((m + 1) + r) (m + 1)
  readWire (signMask m r) a a

def wires (m r : ℕ) : List (Wire ((m + 1) + r) (GridWidth m r)) :=
  let ds := directions ((m + 1) + r)
  ds.map (markerWire m r) ++ ds.flatMap (fun j => ds.map (addrWire m r j)) ++
    (List.finRange (m + 1)).map (predWire m r) ++ (List.finRange r).map (rowWire m r) ++ [signWire m r]

structure Connections {m r : ℕ} (a : Labeling m r) : Prop where
  markSteps : ∀ (j : Fin ((m + 1) + r) × Bool) (p : GridSites m r),
    a p (marker ((m + 1) + r) (m + 1)) = a (p + direction j.1 j.2) (marker ((m + 1) + r) (m + 1))
  addressSteps : ∀ (j i : Fin ((m + 1) + r) × Bool) (p : GridSites m r),
    a (p + direction j.1 j.2) (address (m + 1) i) =
      a p (address (m + 1) i) + bitAt (direction j.1 j.2) i * a p (marker ((m + 1) + r) (m + 1))
  copies : ∀ j p, a p (read ((m + 1) + r) j) = a (p + prefixMask r j) (seen ((m + 1) + r) (m + 1))
  rowSteps : ∀ j p, a p (assignment ((m + 1) + r) (m + 1)) =
    a (p + rowMask (m + 1) j) (assignment ((m + 1) + r) (m + 1))
  signSteps : ∀ p, a p (assignment ((m + 1) + r) (m + 1)) =
    a (p + signMask m r) (assignment ((m + 1) + r) (m + 1))

theorem wired_iff {m r : ℕ} (a : Labeling m r) : Wired (wires m r) a ↔ Connections a := by
  unfold Wired wires
  simp only [List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap, List.forall_mem_cons,
    mem_directions, List.mem_finRange, true_implies, and_assoc]
  simp only [markerWire, addrWire, predWire, rowWire, signWire, readWire, addressWire]
  have pair : ∀ a b : Bit, a + b = 0 ↔ a = b := by decide
  have aff : ∀ a b c : Bit, a + b + c = 0 ↔ b = a + c := by decide
  simp only [LinearMap.coe_mk, AddHom.coe_mk, aff]
  simp only [pair]
  exact ⟨fun all => ⟨all.1, all.2.1, all.2.2.1, all.2.2.2.1, all.2.2.2.2.1⟩,
    fun conn => ⟨conn.markSteps, conn.addressSteps, conn.copies, conn.rowSteps, conn.signSteps,
      fun _ member => by cases member⟩⟩

theorem pinned_addresses {m r : ℕ} (a : Labeling m r) (conn : Connections a)
    (markerAtZero : a 0 (marker ((m + 1) + r) (m + 1)) = 1)
    (addrAtZero : ∀ i, a 0 (address (m + 1) i) = 0) :
    ∀ p, a p (marker ((m + 1) + r) (m + 1)) = 1 ∧
      ∀ i, a p (address (m + 1) i) = bitAt p i :=
  address_propagation a _ _ markerAtZero addrAtZero
    (fun p j side => conn.markSteps (j, side) p) (fun p j side i => conn.addressSteps (j, side) i p)

end RSGPaper.EIGGridWiring

end

-- From Work_EIGGridLabeling
section

set_option autoImplicit false

namespace RSGPaper.EIGGridLabeling

open EIGAmbientLabel EIGCornerMasks EIGGridSemantics EIGSiteChecks EIGGridCircuit EIGGridWiring
open EIGSyndrome (Position Corner cornerPosition mark_ne_zero)

def raw {m r : ℕ} (a : Grid m r) (p : GridSites m r) : Bit :=
  if cornerOn p = 1 then fromBool (a (literalBits (readCorner p)) (rowBits (readCorner p))) else 0

theorem raw_corner {m r : ℕ} (a : Grid m r) (l : Word (m + 1)) (row : Word r) :
    raw a (cornerPosition (cornerParts l row)) = fromBool (a l row) := by
  have on := (cornerOn_iff (cornerPosition (cornerParts l row))).mpr ⟨cornerParts l row, rfl⟩
  simp [raw, on]

theorem raw_off {m r : ℕ} (a : Grid m r) (p : GridSites m r)
    (off : ¬ ∃ c, p = cornerPosition c) : raw a p = 0 := by
  simp [raw, cornerOn_off p off]

theorem raw_shift_off {m r : ℕ} (a : Grid m r) (p : GridSites m r) (mask : Corner ((m + 1) + r))
    (off : ¬ ∃ c, p = cornerPosition c) : raw a (p + diagonalMask mask) = 0 :=
  raw_off a _ (fun yes => off ((shifted_is_corner_iff p mask).mp yes))

def inputs {m r : ℕ} (a scan : Grid m r) (out : GridSites m r → Bit) (p : GridSites m r) : Input m r :=
  ⟨p, out p, raw a p, raw scan p, fun j => raw scan (p + prefixMask r j)⟩

def labels {m r : ℕ} (a scan : Grid m r) (out : GridSites m r → Bit) : Labeling m r :=
  fun p => evaluate (inputs a scan out p)

def StableRows {m r : ℕ} (a : Grid m r) : Prop :=
  ∀ l row j, a l (toggle row (singleSelection j)) = a l row

def StableSigns {m r : ℕ} (a : Grid m r) : Prop :=
  ∀ l row, a (toggle l (singleSelection 0)) row = a l row

theorem raw_row {m r : ℕ} (a : Grid m r) (stable : StableRows a) (j : Fin r) (p : GridSites m r) :
    raw a p = raw a (p + rowMask (m + 1) j) := by
  by_cases corner : ∃ c, p = cornerPosition c
  · obtain ⟨c, rfl⟩ := corner
    rw [← cornerParts_parts c, rowMask_corner, raw_corner, raw_corner, stable]
  · rw [raw_off a p corner]
    exact (raw_shift_off a p (cornerParts (fun _ => false) (singleSelection j)) corner).symm

theorem raw_sign {m r : ℕ} (a : Grid m r) (stable : StableSigns a) (p : GridSites m r) :
    raw a p = raw a (p + signMask m r) := by
  by_cases corner : ∃ c, p = cornerPosition c
  · obtain ⟨c, rfl⟩ := corner
    rw [← cornerParts_parts c, signMask_corner, raw_corner, raw_corner, stable]
  · rw [raw_off a p corner]
    exact (raw_shift_off a p (cornerParts (singleSelection (0 : Fin (m + 1))) (fun _ => false)) corner).symm

theorem labels_connected {m r : ℕ} (a scan : Grid m r) (out : GridSites m r → Bit)
    (rows : StableRows a) (signs : StableSigns a) : Connections (labels a scan out) := by
  constructor
  · intro j p
    simp only [labels, evaluate_marker]
  · intro j i p
    simp only [labels, evaluate_address, evaluate_marker, inputs, EIGAddressWires.bitAt_add, mul_one, add_comm]
  · intro j p
    simp only [labels, inputs, evaluate_read, evaluate_seen]
  · intro j p
    simpa only [labels, inputs, evaluate_assign] using raw_row a rows j p
  · intro p
    simpa only [labels, inputs, evaluate_assign] using raw_sign a signs p

def firstSite (m r : ℕ) : Fin ((m + 1) + r) := ⟨0, by omega⟩

theorem origin_not_corner (m r : ℕ) : ¬ ∃ c, (0 : GridSites m r) = cornerPosition c := by
  rintro ⟨c, isCorner⟩
  exact mark_ne_zero (c (firstSite m r)) (congrFun isCorner (firstSite m r)).symm

theorem origin_present_off (m r : ℕ) : presentOn (0 : GridSites m r) = 0 :=
  presentOn_off _ ⟨firstSite m r, rfl⟩

theorem labels_origin {m r : ℕ} (a scan : Grid m r) (out : GridSites m r → Bit) :
    labels a scan out 0 = evaluate (⟨0, out 0, 0, 0, 0⟩ : Input m r) := by
  unfold labels
  congr 1
  let off := origin_not_corner m r
  have copied : (fun j => raw scan (prefixMask r j)) = 0 := by
    funext j
    simpa only [zero_add, prefixMask, Pi.zero_apply] using
      raw_shift_off scan 0 (cornerParts (prefixSelection j) (fun _ => false)) off
  simp [inputs, raw_off a 0 off, raw_off scan 0 off, copied]

theorem origin_tests {m r : ℕ} (out a scan : Bit) (reads : Bits (m + 1)) :
    LocalTests (0 : GridSites m r) out a scan reads := by
  simp [LocalTests, origin_present_off, cornerOn_off _ (origin_not_corner m r)]

end RSGPaper.EIGGridLabeling

end

-- From Work_EIGGridLocal
section

set_option autoImplicit false

namespace RSGPaper.EIGGridLocal

open EIGAmbientLabel EIGCornerMasks EIGGateChains EIGGridSemantics EIGSiteChecks EIGGridCircuit EIGGridWiring
open EIGSyndrome (Position Pair Corner cornerPosition)

theorem last_bit_iff {m r : ℕ} (l : Word (m + 1)) (row : Word r) :
    prefixProduct (digits (cornerPosition (cornerParts l row))) (Fin.last (m + 1)) = 1 ↔ ∀ i, l i = true := by
  rw [prefixProduct_one_iff]
  constructor
  · intro all i
    have h := all i i.isLt
    rwa [digits_corner, fromBool_eq_one] at h
  · intro all i _
    rw [digits_corner, all i, fromBool_true]

theorem proposed_bool {m r : ℕ} (data a s : Grid m r) (l : Word (m + 1)) (row : Word r)
    (reads : Bits (m + 1)) (copied : ∀ j, reads j = fromBool (s (EIGBinaryAddress.flipPrefix l j) row)) :
    toBool (proposed (cornerPosition (cornerParts l row)) (fromBool (data l row)) (fromBool (a l row)) reads) =
      (previous s l row || hit data a l row) := by
  rw [proposed, previous_reads s l row reads copied, digits_corner]
  simp only [toBool_or, toBool_and, toBool_equal, toBool_fromBool, hit]
  exact Bool.or_comm _ _

theorem tests_corner_iff {m r : ℕ} (data a s : Grid m r) (l : Word (m + 1)) (row : Word r)
    (reads : Bits (m + 1)) (copied : ∀ j, reads j = fromBool (s (EIGBinaryAddress.flipPrefix l j) row)) :
    LocalTests (cornerPosition (cornerParts l row)) (fromBool (data l row)) (fromBool (a l row))
      (fromBool (s l row)) reads ↔
      s l row = (previous s l row || hit data a l row) ∧ ((∀ j, l j = true) → s l row = true) := by
  let p := cornerPosition (cornerParts l row)
  have corner : cornerOn p = 1 := (cornerOn_iff p).mpr ⟨cornerParts l row, rfl⟩
  have next : fromBool (s l row) = proposed p (fromBool (data l row)) (fromBool (a l row)) reads ↔
      s l row = (previous s l row || hit data a l row) := by
    rw [← toBool_injective.eq_iff, toBool_fromBool, proposed_bool data a s l row reads copied]
  have bit : ∀ a : Bit, 1 + a = 0 ↔ a = 1 := by decide
  change (_ * (1 + cornerOn p)) * _ = 0 ∧ cornerOn p * (_ + _) = 0 ∧
    (cornerOn p * prefixProduct (digits p) (Fin.last (m + 1))) * (1 + _) = 0 ↔ _
  simp only [corner, EIGSyndrome.bit_add_self, mul_zero, zero_mul, true_and, one_mul]
  rw [EIGQuadraticGates.add_eq_zero_iff, next, mul_eq_zero, bit, fromBool_eq_one]
  apply and_congr_right
  intro _
  have product : prefixProduct (digits p) (Fin.last (m + 1)) = 0 ↔ ¬ (∀ j, l j = true) := by
    constructor
    · intro off all
      exact zero_ne_one (off.symm.trans ((last_bit_iff l row).mpr all))
    · intro off
      rcases bit_zero_or_one (prefixProduct (digits p) (Fin.last (m + 1))) with zero | on
      · exact zero
      · exact (off ((last_bit_iff l row).mp on)).elim
  rw [product]
  classical
  constructor
  · rintro (no | yes) all
    · exact (no all).elim
    · exact yes
  · intro finish
    by_cases all : ∀ j, l j = true
    · exact Or.inr (finish all)
    · exact Or.inl all

theorem tests_off {m r : ℕ} (p : GridSites m r) (out a scan : Bit) (reads : Bits (m + 1))
    (off : ¬ ∃ c, p = cornerPosition c) (output_zero : (∀ j, p j ≠ 0) → out = 0) :
    LocalTests p out a scan reads := by
  simp only [LocalTests, cornerOn_off p off, add_zero, mul_one, zero_mul, and_true]
  rcases bit_zero_or_one (presentOn p) with zero | one
  · rw [zero, zero_mul]
  · rw [output_zero ((presentOn_iff p).mp one), mul_zero]

theorem tests_off_forces_zero {m r : ℕ} (p : GridSites m r) (out a scan : Bit) (reads : Bits (m + 1))
    (nonzero : ∀ j, p j ≠ 0) (off : ¬ ∃ c, p = cornerPosition c) (passes : LocalTests p out a scan reads) :
    out = 0 := by
  have h := passes.1
  rwa [(presentOn_iff p).mpr nonzero, cornerOn_off p off, add_zero, one_mul, one_mul] at h

end RSGPaper.EIGGridLocal

end

-- From Work_EIGTapLayout
section

set_option autoImplicit false

namespace RSGPaper.EIGTapLayout

open EIGKernel
open EIGSyndrome (Position Array direction syndrome syndrome_apply difference_apply)
open scoped BigOperators

def rectangleSlot (k : ℕ) : Fin (k * (2 * 2)) ≃ Fin k × (Fin 2 × Fin 2) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin k)) finProdFinEquiv.symm)

def rectangleOffset {k : ℕ} (slot : Fin k × (Fin 2 × Fin 2)) : Position k :=
  (if slot.2.1 = 0 then 0 else direction slot.1 false) +
    (if slot.2.2 = 0 then 0 else direction slot.1 true)

def offset (k : ℕ) : Fin (k * (2 * 2) + 1) → Position k :=
  Fin.cases 0 fun i => rectangleOffset (rectangleSlot k i)

def weight (k : ℕ) : Fin (k * (2 * 2) + 1) → EIGSyndrome.Bit := Fin.cases 0 (fun _ => 1)

theorem expands (k : ℕ) (a : Array k) (p : Position k) :
    syndrome k a p = ∑ i, weight k i * a (p + offset k i) := by
  rw [Fin.sum_univ_succ]
  simp only [weight, offset, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add, one_mul]
  rw [Equiv.sum_comp (rectangleSlot k) (fun slot => a (p + rectangleOffset slot))]
  rw [syndrome_apply, Finset.sum_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, difference_apply, rectangleOffset, ← add_assoc]

/-- The root and one slot for each occurrence of a rectangle term suffice. -/
def layout (k : ℕ) : TapLayout k (k * (2 * 2) + 1) where
  offset := offset k
  origin := 0
  origin_zero := rfl
  weight := weight k
  expands := expands k

end RSGPaper.EIGTapLayout

end

-- From Work_EIGGridReduction
section

set_option autoImplicit false

namespace RSGPaper.EIGGridReduction

open EIGAmbientLabel EIGKernel EIGCornerMasks EIGGridSemantics EIGSiteChecks EIGGridCircuit
open EIGGridWiring EIGGridLabeling EIGGridLocal EIGSourcePin
open EIGSyndrome (Corner cornerPosition expansion expansion_at_corner expansion_vanishes)

abbrev Data (m r : ℕ) := Fin (2 ^ r) → Fin (2 ^ m) → Bool → Bool

def values {m r : ℕ} (data : Data m r) (c : Corner ((m + 1) + r)) : Bit :=
  fromBool (dataGrid data (literalBits c) (rowBits c))

theorem values_parts {m r : ℕ} (data : Data m r) (l : Word (m + 1)) (row : Word r) :
    values data (cornerParts l row) = fromBool (dataGrid data l row) := by simp [values]

abbrev tapLayout (m r : ℕ) := EIGTapLayout.layout ((m + 1) + r)

def blank (m r : ℕ) : Grid m r := fun _ _ => false

def originInput {m r : ℕ} (data : Data m r) : Input m r := ⟨0, expansion (values data) 0, 0, 0, 0⟩

def defaultLabels {m r : ℕ} (data : Data m r) : Labeling m r :=
  labels (blank m r) (blank m r) (expansion (values data))

theorem default_wired {m r : ℕ} (data : Data m r) :
    EIGSourceConstraints.Wired (wires m r) (defaultLabels data) :=
  (wired_iff _).mpr (labels_connected _ _ _ (fun _ _ _ => rfl) (fun _ _ => rfl))

def pin {m r : ℕ} (data : Data m r) : Local (gridRule m r) (tapLayout m r) (wires m r) :=
  EIGSourceConstraints.rawPin (defaultLabels data) (default_wired data)

theorem pin_val {m r : ℕ} (data : Data m r) :
    (pin data).val = EIGSourceConstraints.rawLabel (gridRule m r) _ (evaluate (originInput data)) := by
  change EIGSourceConstraints.rawLabel _ _ (defaultLabels data 0) = _
  rw [defaultLabels, labels_origin]
  rfl

theorem evaluation_flags {m r : ℕ} (a : Input m r) (tests : LocalTests a.site a.out a.assign a.scan a.copies) :
    EIGSourceConstraints.flags (gridRule m r) (evaluate a) = 0 :=
  (flags_equiv (evaluate a) (evaluate_marker a)).mpr (evaluation_holds a tests)

theorem evaluation_output {m r : ℕ} (a : Input m r) :
    EIGSourceConstraints.output (gridRule m r) (evaluate a) = a.out := by
  change evaluate a (marker ((m + 1) + r) (m + 1)) * evaluate a (output ((m + 1) + r) (m + 1)) = _
  rw [evaluate_marker, evaluate_out, one_mul]

theorem pinned_fourth_grid {m r : ℕ} (data : Data m r) : PinnedWitness (values data) (pin data) 4 := by
  apply EIGSourceConstraints.pinned_has_fourth (values data) (pin data) (defaultLabels data) (default_wired data)
  · rfl
  · change EIGSourceConstraints.flags (gridRule m r) (labels (blank m r) (blank m r) (expansion (values data)) 0) = 0
    rw [labels_origin]
    exact evaluation_flags _ (origin_tests _ _ _ _)
  · change EIGSourceConstraints.output (gridRule m r) (labels (blank m r) (blank m r) (expansion (values data)) 0) = _
    rw [labels_origin, evaluation_output]

def extract {m r : ℕ} (a : Labeling m r) (slot : Fin (GridWidth m r)) : Grid m r :=
  fun l row => toBool (a (cornerPosition (cornerParts l row)) slot)

theorem accepts_of_fields {m r : ℕ} (data : Data m r) (a : Labeling m r) (conn : Connections a)
    (tests : ∀ p, LocalTests p (a p (output ((m + 1) + r) (m + 1))) (a p (assignment ((m + 1) + r) (m + 1)))
      (a p (seen ((m + 1) + r) (m + 1))) (fun j => a p (read ((m + 1) + r) j)))
    (recover : ∀ c, a (cornerPosition c) (output ((m + 1) + r) (m + 1)) = values data c) :
    EIGIncidence.Accepted data := by
  let k := (m + 1) + r
  let l := m + 1
  let aRaw := extract a (assignment k l)
  let scanRaw := extract a (seen k l)
  have atCorner (bits : Word l) (row : Word r) :
      scanRaw bits row = (previous scanRaw bits row || hit (dataGrid data) aRaw bits row) ∧
        ((∀ j, bits j = true) → scanRaw bits row = true) := by
    let p := cornerPosition (cornerParts bits row)
    have copied (j : Fin l) : a p (read k j) = fromBool (scanRaw (EIGBinaryAddress.flipPrefix bits j) row) := by
      rw [conn.copies, show p + prefixMask r j = _ from prefixMask_corner bits row j]
      exact (fromBool_toBool _).symm
    have t := tests p
    rw [show a p (output k l) = _ from (recover (cornerParts bits row)).trans (values_parts data bits row)] at t
    exact (tests_corner_iff (dataGrid data) aRaw scanRaw bits row _ copied).mp (by simpa [aRaw, scanRaw, extract] using t)
  apply (dataGrid_acceptance data).mp
  refine ⟨aRaw, scanRaw, ⟨?_, ?_, fun bits row => (atCorner bits row).1, fun bits row => (atCorner bits row).2⟩⟩
  · intro bits row j
    have step := conn.rowSteps j (cornerPosition (cornerParts bits row))
    rw [rowMask_corner] at step
    exact congrArg toBool step.symm
  · intro bits row
    have step := conn.signSteps (cornerPosition (cornerParts bits row))
    rw [signMask_corner] at step
    exact congrArg toBool step.symm

theorem grid_sound {m r : ℕ} (data : Data m r) (has : PinnedWitness (values data) (pin data) 2) :
    EIGIncidence.Accepted data := by
  let k := (m + 1) + r
  let l := m + 1
  obtain ⟨a, wired, atPin, flags, e, syndrome⟩ := EIGSourceConstraints.pinned_extract _ _ has
  have conn := (wired_iff a).mp wired
  have origin : a 0 = evaluate (originInput data) := by
    rw [atPin, pin_val]
    rfl
  have coordinates := pinned_addresses a conn
    (by rw [origin, evaluate_marker]) (fun i => by rw [origin, evaluate_address]; exact EIGAddressWires.bitAt_zero i)
  have diagonal (p : GridSites m r) : EIGSourceConstraints.output (gridRule m r) (a p) = a p (output k l) := by
    exact EIGQuadraticGates.output_eq _ _ _ _ (coordinates p).1
  have allTests (p : GridSites m r) := tests_of_gates (a p) p (coordinates p).1 (coordinates p).2
    ((flags_equiv (a p) (coordinates p).1).mp (flags p))
  have off (p : GridSites m r) (nonzero : ∀ i, p i ≠ 0) (notCorner : ¬ ∃ c, p = cornerPosition c) :
      EIGSourceConstraints.output (gridRule m r) (a p) = 0 := by
    rw [diagonal]
    exact tests_off_forces_zero _ _ _ _ _ nonzero notCorner (allTests p)
  apply accepts_of_fields data a conn allTests
  intro c
  rw [← diagonal]
  exact EIGSourceConstraints.input_from_syndrome _ a e off syndrome c

theorem complete_tests {m r : ℕ} (data : Data m r) (a s : Grid m r) (ok : Valid (dataGrid data) a s)
    (p : GridSites m r) :
    LocalTests p (expansion (values data) p) (raw a p) (raw s p) (fun j => raw s (p + prefixMask r j)) := by
  by_cases on : ∃ c, p = cornerPosition c
  · obtain ⟨c, rfl⟩ := on
    rw [← cornerParts_parts c]
    rw [expansion_at_corner, values_parts, raw_corner, raw_corner]
    apply (tests_corner_iff (dataGrid data) a s _ _ _ _).mpr
    · exact ⟨ok.step _ _, ok.terminal _ _⟩
    · intro j
      rw [prefixMask_corner, raw_corner]
  · exact tests_off _ _ _ _ _ on (fun nonzero => expansion_vanishes (values data) p nonzero on)

theorem grid_complete {m r : ℕ} (data : Data m r) (accepted : EIGIncidence.Accepted data) :
    PinnedWitness (values data) (pin data) 2 := by
  obtain ⟨a, s, ok⟩ := (dataGrid_acceptance data).mpr accepted
  let fields : Labeling m r := labels a s (expansion (values data))
  have wired := (wired_iff fields).mpr (labels_connected a s _ ok.sameRows ok.sameSigns)
  apply EIGSourceConstraints.pinned_complete (values data) (pin data) fields wired
  · rw [pin_val]
    change _ = EIGSourceConstraints.rawLabel _ _ (labels a s (expansion (values data)) 0)
    rw [labels_origin]
    rfl
  · intro p
    exact evaluation_flags _ (complete_tests data a s ok p)
  · intro p
    exact evaluation_output (inputs a s (expansion (values data)) p)

theorem pinned_grid_iff {m r : ℕ} (data : Data m r) :
    PinnedWitness (values data) (pin data) 2 ↔ EIGIncidence.Accepted data :=
  ⟨grid_sound data, grid_complete data⟩

end RSGPaper.EIGGridReduction

end

-- From Work_EIGCartesian
section

set_option autoImplicit false

namespace RSGPaper.EIGCartesian

open RSGRecognition SimpleGraph

def common {X : Type} (G : SimpleGraph X) (x y : X) : Set X :=
  {z | G.Adj x z ∧ G.Adj y z}

theorem common_card_map {X : Type} {G : SimpleGraph X} (f : GraphAut G) (x y : X) :
    (common G (f.val x) (f.val y)).ncard = (common G x y).ncard := by
  have same := Nat.card_congr (Equiv.subtypeEquiv f.val (p := common G x y)
    (q := common G (f.val x) (f.val y)) (fun _ => ((f.property _ _).and (f.property _ _)).symm))
  change Nat.card (↑(common G x y) : Type) = Nat.card (↑(common G (f.val x) (f.val y)) : Type) at same
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at same
  exact same.symm

theorem common_first_direction {X : Type} {G : SimpleGraph X} {a b c : X} (different : a ≠ b) :
    (common (G □ G) (a, c) (b, c)).ncard = (common G a b).ncard := by
  have view (z : X × X) :
      z ∈ common (G □ G) (a, c) (b, c) ↔ z.1 ∈ common G a b ∧ z.2 = c := by
    change _ ∧ _ ↔ (_ ∧ _) ∧ _
    simp only [SimpleGraph.boxProd_adj]
    constructor
    · rintro ⟨left | left, right | right⟩
      · exact ⟨⟨left.1, right.1⟩, left.2.symm⟩
      · exact (G.irrefl (by simpa only [← left.2] using right.1 : G.Adj c c)).elim
      · exact (G.irrefl (by simpa only [← right.2] using left.1 : G.Adj c c)).elim
      · exact (different (left.2.trans right.2.symm)).elim
    · rintro ⟨⟨first, second⟩, layer⟩
      exact ⟨Or.inl ⟨first, layer.symm⟩, Or.inl ⟨second, layer.symm⟩⟩
  let e : common (G □ G) (a, c) (b, c) ≃ common G a b :=
    { toFun := fun z => ⟨z.val.1, ((view z.val).mp z.property).1⟩
      invFun := fun z => ⟨(z.val, c), (view (z.val, c)).mpr ⟨z.property, rfl⟩⟩
      left_inv := fun z => Subtype.ext (Prod.ext rfl ((view z.val).mp z.property).2.symm)
      right_inv := fun _ => rfl }
  simpa only [Nat.card_coe_set_eq] using Nat.card_congr e

theorem common_second_direction {X : Type} {G : SimpleGraph X} {a b c : X} (different : a ≠ b) :
    (common (G □ G) (c, a) (c, b)).ncard = (common G a b).ncard := by
  let flip := SimpleGraph.boxProdComm G G
  let f : GraphAut (G □ G) := ⟨flip.toEquiv, fun _ _ => flip.map_rel_iff⟩
  exact (common_card_map f (c, a) (c, b)).symm.trans (common_first_direction different)

/-- Distinct incident Cartesian directions give exactly the two corners of a rectangle as common neighbors. -/
theorem common_different_directions {X : Type} {G : SimpleGraph X} {a b c d : X}
    (first : G.Adj a b) (second : G.Adj c d) :
    (common (G □ G) (b, c) (a, d)).ncard = 2 := by
  have firstDifferent := G.ne_of_adj first
  have secondDifferent := G.ne_of_adj second
  have description : common (G □ G) (b, c) (a, d) = {(a, c), (b, d)} := by
    ext z
    change ((G □ G).Adj (b, c) z ∧ (G □ G).Adj (a, d) z) ↔ z ∈ ({(a, c), (b, d)} : Set (X × X))
    simp only [SimpleGraph.boxProd_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨left | left, right | right⟩
      · exact (secondDifferent (left.2.trans right.2.symm)).elim
      · exact Or.inl (Prod.ext right.2.symm left.2.symm)
      · exact Or.inr (Prod.ext left.2.symm right.2.symm)
      · exact (firstDifferent (right.2.trans left.2.symm)).elim
    · rintro (rfl | rfl)
      · exact ⟨Or.inl ⟨first.symm, rfl⟩, Or.inr ⟨second.symm, rfl⟩⟩
      · exact ⟨Or.inr ⟨second, rfl⟩, Or.inl ⟨first, rfl⟩⟩
  rw [description]
  exact Set.ncard_pair (fun same => firstDifferent (congrArg Prod.fst same))

/-- The two edges have the same coordinate direction based on the second coordinates.
For actual edges, unchanged first and unchanged second are mutually exclusive. -/
def SameDirection {X : Type} (root x y : X × X) : Prop := (root.2 = x.2 ↔ root.2 = y.2)

theorem sameDirection_iff_common_ne_two {X : Type} {G : SimpleGraph X}
    (source : ∀ v a b, G.Adj v a → G.Adj v b → a ≠ b → (common G a b).ncard ≠ 2)
    {root x y : X × X} (first : (G □ G).Adj root x) (second : (G □ G).Adj root y) (distinct : x ≠ y) :
    SameDirection root x y ↔ (common (G □ G) x y).ncard ≠ 2 := by
  rcases root with ⟨u, v⟩
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  rcases (SimpleGraph.boxProd_adj.mp first) with ⟨first, sameB⟩ | ⟨first, sameA⟩ <;>
    rcases (SimpleGraph.boxProd_adj.mp second) with ⟨second, sameD⟩ | ⟨second, sameC⟩
  · change v = b at sameB
    change v = d at sameD
    subst b
    subst d
    have unequal : a ≠ c := fun h => distinct (Prod.ext h rfl)
    rw [common_first_direction unequal]
    exact ⟨fun _ => source u a c first second unequal, fun _ => Iff.rfl⟩
  · change v = b at sameB
    change u = c at sameC
    subst b
    subst c
    rw [common_different_directions first second]
    simp [SameDirection, G.ne_of_adj second]
  · change u = a at sameA
    change v = d at sameD
    subst a
    subst d
    have symmetry : common (G □ G) (u, b) (c, v) = common (G □ G) (c, v) (u, b) := by
      ext z
      exact and_comm
    rw [symmetry, common_different_directions second first]
    simp [SameDirection, G.ne_of_adj first]
  · change u = a at sameA
    change u = c at sameC
    subst a
    subst c
    have unequal : b ≠ d := fun h => distinct (Prod.ext rfl h)
    rw [common_second_direction unequal]
    refine ⟨fun _ => source v b d first second unequal, fun _ => ?_⟩
    simp [SameDirection, G.ne_of_adj first, G.ne_of_adj second]

theorem sameDirection_map_iff {X : Type} {G : SimpleGraph X}
    (source : ∀ v a b, G.Adj v a → G.Adj v b → a ≠ b → (common G a b).ncard ≠ 2)
    (f : GraphAut (G □ G)) {root x y : X × X} (first : (G □ G).Adj root x)
    (second : (G □ G).Adj root y) (distinct : x ≠ y) :
    SameDirection (f.val root) (f.val x) (f.val y) ↔ SameDirection root x y := by
  rw [sameDirection_iff_common_ne_two source ((f.property _ _).mpr first) ((f.property _ _).mpr second)
    (f.val.injective.ne distinct), common_card_map, ← sameDirection_iff_common_ne_two source first second distinct]

private def KeepsFirst {X : Type} {G : SimpleGraph X} (f : GraphAut (G □ G)) (root : X × X) : Prop :=
  ∃ x, (G □ G).Adj root x ∧ root.2 = x.2 ∧ (f.val root).2 = (f.val x).2

private theorem keeps_first_iff {X : Type} {G : SimpleGraph X}
    (source : ∀ v a b, G.Adj v a → G.Adj v b → a ≠ b → (common G a b).ncard ≠ 2)
    (f : GraphAut (G □ G)) {root x : X × X} (edge : (G □ G).Adj root x) (same : root.2 = x.2) :
    KeepsFirst f root ↔ (f.val root).2 = (f.val x).2 := by
  constructor
  · rintro ⟨a, aEdge, sameA, imageA⟩
    by_cases equal : a = x
    · simpa only [equal] using imageA
    · have sameDirection : SameDirection root a x := ⟨fun _ => same, fun _ => sameA⟩
      exact ((sameDirection_map_iff source f aEdge edge equal).mpr sameDirection).mp imageA
  · intro image
    exact ⟨x, edge, same, image⟩

private theorem keeps_second_iff {X : Type} {G : SimpleGraph X}
    (source : ∀ v a b, G.Adj v a → G.Adj v b → a ≠ b → (common G a b).ncard ≠ 2)
    (neighbor : ∀ x, ∃ y, G.Adj x y) (f : GraphAut (G □ G))
    {root x : X × X} (edge : (G □ G).Adj root x) (different : root.2 ≠ x.2) :
    KeepsFirst f root ↔ (f.val root).2 ≠ (f.val x).2 := by
  classical
  obtain ⟨p, gp⟩ := neighbor root.1
  let a := (p, root.2)
  have edgeA : (G □ G).Adj root a := Or.inl ⟨gp, rfl⟩
  have distinct : a ≠ x := by
    intro eq
    have sameSide : a.2 = x.2 := congrArg Prod.snd eq
    exact different sameSide
  have opposite : ¬ SameDirection root a x := fun same => different (same.mp rfl)
  have images := (sameDirection_map_iff source f edgeA edge distinct).not.mpr opposite
  rw [keeps_first_iff source f edgeA rfl]
  change ¬ ((f.val root).2 = (f.val a).2 ↔ (f.val root).2 = (f.val x).2) at images
  tauto

private theorem constantAlong {V C : Type} {G : SimpleGraph V}
    (p : V → C) (edge : ∀ x y, G.Adj x y → p x = p y) {x y : V} (path : G.Reachable x y) :
    p x = p y := by
  rw [SimpleGraph.reachable_eq_reflTransGen] at path
  induction path with
  | refl => rfl
  | tail _ next ih => exact ih.trans (edge _ _ next)

private theorem first_eq_of_second_ne {X : Type} {G : SimpleGraph X} {x y : X × X}
    (edge : (G □ G).Adj x y) (different : x.2 ≠ y.2) : x.1 = y.1 :=
  (edge.resolve_left (fun h => different h.2)).2

/-- An automorphism of a connected Cartesian square preserves both coordinate fibers
or exchanges the two coordinate fiber systems globally. -/
theorem coordinate_fibers {X : Type} [Nontrivial X] {G : SimpleGraph X}
    (connected : G.Connected)
    (source : ∀ v a b, G.Adj v a → G.Adj v b → a ≠ b → (common G a b).ncard ≠ 2)
    (f : GraphAut (G □ G)) :
    ((∀ x y : X × X, x.1 = y.1 → (f.val x).1 = (f.val y).1) ∧
      (∀ x y : X × X, x.2 = y.2 → (f.val x).2 = (f.val y).2)) ∨
    ((∀ x y : X × X, x.1 = y.1 → (f.val x).2 = (f.val y).2) ∧
      (∀ x y : X × X, x.2 = y.2 → (f.val x).1 = (f.val y).1)) := by
  classical
  have neighbors := connected.preconnected.exists_adj_of_nontrivial
  have edgeConstant (x y : X × X) (edge : (G □ G).Adj x y) : KeepsFirst f x = KeepsFirst f y := by
    apply propext
    by_cases same : x.2 = y.2
    · exact (keeps_first_iff source f edge same).trans
        (eq_comm.trans (keeps_first_iff source f edge.symm same.symm).symm)
    · have symmetric : ((f.val x).2 ≠ (f.val y).2) ↔ (f.val y).2 ≠ (f.val x).2 :=
        ⟨Ne.symm, Ne.symm⟩
      exact (keeps_second_iff source neighbors f edge same).trans
        (symmetric.trans (keeps_second_iff source neighbors f edge.symm (Ne.symm same)).symm)
  obtain ⟨root⟩ := connected.nonempty
  have constant (x : X × X) : KeepsFirst f x = KeepsFirst f (root, root) :=
    constantAlong (KeepsFirst f) edgeConstant ((connected.boxProd connected) x (root, root))
  by_cases keep : KeepsFirst f (root, root)
  · left
    have all (x : X × X) : KeepsFirst f x := (constant x).symm ▸ keep
    constructor
    · rintro ⟨p, a⟩ ⟨q, b⟩ (same : p = q)
      subst q
      apply constantAlong (fun z => (f.val (p, z)).1) _ (connected a b)
      intro i j edge
      have step : (G □ G).Adj (p, i) (p, j) := SimpleGraph.boxProd_adj_right.mpr edge
      have diff := (keeps_second_iff source neighbors f step (G.ne_of_adj edge)).mp (all (p, i))
      exact first_eq_of_second_ne ((f.property _ _).mpr step) diff
    · rintro ⟨a, p⟩ ⟨b, q⟩ (same : p = q)
      subst q
      apply constantAlong (fun z => (f.val (z, p)).2) _ (connected a b)
      intro i j edge
      have step : (G □ G).Adj (i, p) (j, p) := SimpleGraph.boxProd_adj_left.mpr edge
      exact (keeps_first_iff source f step rfl).mp (all (i, p))
  · right
    have none (x : X × X) : ¬ KeepsFirst f x := fun h => keep (constant x ▸ h)
    constructor
    · rintro ⟨p, a⟩ ⟨q, b⟩ (same : p = q)
      subst q
      apply constantAlong (fun z => (f.val (p, z)).2) _ (connected a b)
      intro i j edge
      have step : (G □ G).Adj (p, i) (p, j) := SimpleGraph.boxProd_adj_right.mpr edge
      by_contra unequal
      exact none (p, i) ((keeps_second_iff source neighbors f step (G.ne_of_adj edge)).mpr unequal)
    · rintro ⟨a, p⟩ ⟨b, q⟩ (same : p = q)
      subst q
      apply constantAlong (fun z => (f.val (z, p)).1) _ (connected a b)
      intro i j edge
      have step : (G □ G).Adj (i, p) (j, p) := SimpleGraph.boxProd_adj_left.mpr edge
      have diff : (f.val (i, p)).2 ≠ (f.val (j, p)).2 :=
        fun equality => none (i, p) ((keeps_first_iff source f step rfl).mpr equality)
      exact first_eq_of_second_ne ((f.property _ _).mpr step) diff

end RSGPaper.EIGCartesian

end

-- From Work_EIGReference
section

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

namespace RSGPaper.EIGReference

open RSGRecognition

abbrev Label := ZMod 13
abbrev Vertex := Label × Bool

def allowed (d : Label) : Prop := d = 0 ∨ d = 1 ∨ d = 3

instance (d : Label) : Decidable (allowed d) := inferInstanceAs (Decidable (d = 0 ∨ d = 1 ∨ d = 3))

def adjacency (x y : Vertex) : Prop :=
  (x.2 = false ∧ y.2 = true ∧ allowed (y.1 - x.1)) ∨
    (x.2 = true ∧ y.2 = false ∧ allowed (x.1 - y.1))

/-- The bipartite circulant on 26 vertices that distinguishes the two orientations. -/
def graph : SimpleGraph Vertex where
  Adj := adjacency
  symm := ⟨by
    intro x y h
    rcases h with ⟨a, b, edge⟩ | ⟨a, b, edge⟩
    · exact Or.inr ⟨b, a, edge⟩
    · exact Or.inl ⟨b, a, edge⟩⟩
  loopless := ⟨by
    intro x
    rintro (⟨a, b, _⟩ | ⟨a, b, _⟩)
    · exact Bool.false_ne_true (a.symm.trans b)
    · exact Bool.false_ne_true (b.symm.trans a)⟩

theorem opposite {x y : Vertex} (edge : graph.Adj x y) : x.2 ≠ y.2 := by
  rcases edge with ⟨a, b, _⟩ | ⟨a, b, _⟩
  · rw [a, b]
    decide
  · rw [a, b]
    decide

@[simp] theorem adj_false_true (i j : Label) : graph.Adj (i, false) (j, true) ↔ allowed (j - i) := by
  change adjacency (i, false) (j, true) ↔ _
  simp [adjacency]

@[simp] theorem adj_true_false (i j : Label) : graph.Adj (i, true) (j, false) ↔ allowed (i - j) := by
  change adjacency (i, true) (j, false) ↔ _
  simp [adjacency]

private theorem neighbor_chain (x : Label) : graph.Reachable (x, false) (x + 1, false) := by
  have first : graph.Adj (x, false) (x + 1, true) := by
    rw [adj_false_true, show x + 1 - x = 1 by ring]
    exact Or.inr (Or.inl rfl)
  have second : graph.Adj (x + 1, true) (x + 1, false) := by
    rw [adj_true_false, sub_self]
    exact Or.inl rfl
  exact first.reachable.trans second.reachable

theorem connected : graph.Connected := by
  have reachesNat (n : ℕ) : graph.Reachable (0, false) ((n : Label), false) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.cast_succ]
      exact ih.trans (neighbor_chain (n : Label))
  have reachesLeft (i : Label) : graph.Reachable (0, false) (i, false) := by
    simpa only [ZMod.natCast_zmod_val] using reachesNat i.val
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨(0, false), ?_⟩
  rintro ⟨x, b⟩
  cases b
  · exact reachesLeft x
  · have edge : graph.Adj (x, false) (x, true) := by
      rw [adj_false_true, sub_self]
      exact Or.inl rfl
    exact (reachesLeft x).trans edge.reachable

def translate (d : Label) : GraphAut graph := by
  let e : Equiv.Perm Vertex :=
    { toFun := fun a => (a.1 + d, a.2)
      invFun := fun a => (a.1 - d, a.2)
      left_inv := fun a => Prod.ext (by simp) rfl
      right_inv := fun a => Prod.ext (by simp) rfl }
  refine ⟨e, fun a b => ?_⟩
  change adjacency (a.1 + d, a.2) (b.1 + d, b.2) ↔ adjacency a b
  simp [adjacency]

def cross (d : Label) : Vertex → Vertex := fun x => (d - x.1, !x.2)

theorem cross_twice (d : Label) : Function.Involutive (cross d) := by
  intro a
  apply Prod.ext
  · change d - (d - a.1) = a.1
    ring
  · simp [cross]

def reflected (d : Label) : GraphAut graph := by
  refine ⟨⟨cross d, cross d, cross_twice d, cross_twice d⟩, fun a b => ?_⟩
  change adjacency (cross d a) (cross d b) ↔ adjacency a b
  have forward : (d - a.1) - (d - b.1) = b.1 - a.1 := by ring
  have backward : (d - b.1) - (d - a.1) = a.1 - b.1 := by ring
  rcases a with ⟨a, ba⟩
  rcases b with ⟨b, bb⟩
  cases ba <;> cases bb <;> simp [cross, adjacency, forward, backward]

theorem reflected_square (d : Label) : reflected d * reflected d = 1 :=
  Subtype.ext (Equiv.ext (cross_twice d))

theorem vertexTransitive : IsVertexTransitive graph := by
  rintro ⟨x, b⟩ ⟨y, c⟩
  by_cases same : b = c
  · refine ⟨translate (y - x), ?_⟩
    change (x + (y - x), b) = (y, c)
    exact Prod.ext (by ring) same
  · refine ⟨reflected (x + y), ?_⟩
    change (x + y - x, !b) = (y, c)
    exact Prod.ext (by ring) (by cases b <;> cases c <;> simp_all)

theorem reverse_edge (x y : Vertex) (edge : graph.Adj x y) :
    ∃ f : GraphAut graph, f * f = 1 ∧ f.val x = y ∧ f.val y = x := by
  have different := opposite edge
  have flip (b c : Bool) (h : b ≠ c) : (!b) = c := by cases b <;> cases c <;> simp_all
  refine ⟨reflected (x.1 + y.1), reflected_square _, ?_, ?_⟩
  · change (x.1 + y.1 - x.1, !x.2) = y
    exact Prod.ext (by ring) (flip _ _ different)
  · change (x.1 + y.1 - y.1, !y.2) = x
    exact Prod.ext (by ring) (flip _ _ different.symm)

private theorem distinct_neighbor_left : ∀ u v i j : Label, u ≠ v → i ≠ j →
    allowed (i - u) → allowed (i - v) → allowed (j - u) → ¬ allowed (j - v) := by decide

private theorem distinct_neighbor_right : ∀ u v i j : Label, u ≠ v → i ≠ j →
    allowed (u - i) → allowed (v - i) → allowed (u - j) → ¬ allowed (v - j) := by decide

/-- Distinct neighbors of a vertex do not have a second common neighbor. -/
theorem unique_common_of_adj (a b x y : Vertex)
    (different : a ≠ b) (ax : graph.Adj a x) (bx : graph.Adj b x)
    (ay : graph.Adj a y) (by' : graph.Adj b y) : x = y := by
  rcases a with ⟨a, ba⟩
  rcases b with ⟨b, bb⟩
  rcases x with ⟨x, bx'⟩
  rcases y with ⟨y, by''⟩
  have dx := opposite ax
  have db := opposite bx
  have dy := opposite ay
  cases ba <;> cases bb <;> cases bx' <;> cases by'' <;> simp_all
  · by_contra distinct
    exact distinct_neighbor_left a b x y different distinct ax bx ay by'
  · by_contra distinct
    exact distinct_neighbor_right a b x y different distinct ax bx ay by'

private theorem left_step (x : Label) : graph.Adj (x, false) (x + 1, true) := by
  rw [adj_false_true, show x + 1 - x = 1 by ring]
  exact Or.inr (Or.inl rfl)

private theorem direct_edge (x : Label) : graph.Adj (x, false) (x, true) := by
  rw [adj_false_true, sub_self]
  exact Or.inl rfl

private theorem preserves_sides (f : GraphAut graph) (atZero : (f.val (0, false)).2 = false) (x : Vertex) :
    (f.val x).2 = x.2 := by
  have sidesNat (n : ℕ) : (f.val ((n : Label), false)).2 = false := by
    induction n with
    | zero => exact atZero
    | succ n ih =>
      rw [Nat.cast_succ]
      have one := opposite ((f.property _ _).mpr (left_step (n : Label)))
      have two := opposite ((f.property _ _).mpr (direct_edge ((n : Label) + 1)))
      rw [ih] at one
      generalize s : (f.val ((n : Label) + 1, true)).2 = a at one two
      generalize t : (f.val ((n : Label) + 1, false)).2 = b at two ⊢
      cases a <;> cases b <;> simp_all
  have left (n : Label) : (f.val (n, false)).2 = false := by
    simpa only [ZMod.natCast_zmod_val] using sidesNat n.val
  rcases x with ⟨n, s⟩
  cases s
  · exact left n
  · have edge := opposite ((f.property _ _).mpr (direct_edge n))
    rw [left] at edge
    generalize h : (f.val (n, true)).2 = a at edge ⊢
    cases a <;> simp_all

private def leftAction (f : GraphAut graph) (sides : ∀ x : Vertex, (f.val x).2 = x.2) : Equiv.Perm Label where
  toFun x := (f.val (x, false)).1
  invFun x := (f.val.symm (x, false)).1
  left_inv x := by
    have image : ((f.val (x, false)).1, false) = f.val (x, false) := Prod.ext rfl (sides (x, false)).symm
    change (f.val.symm ((f.val (x, false)).1, false)).1 = x
    rw [image, Equiv.symm_apply_apply]
  right_inv x := by
    have side : (f.val.symm (x, false)).2 = false := by
      have h := sides (f.val.symm (x, false))
      rw [Equiv.apply_symm_apply] at h
      exact h.symm
    have image : ((f.val.symm (x, false)).1, false) = f.val.symm (x, false) := Prod.ext rfl side.symm
    change (f.val ((f.val.symm (x, false)).1, false)).1 = x
    rw [image, Equiv.apply_symm_apply]

private def near (a b : Label) : Prop :=
  b - a = 1 ∨ b - a = 2 ∨ b - a = 3 ∨ b - a = -1 ∨ b - a = -2 ∨ b - a = -3

private instance (a b : Label) : Decidable (near a b) := inferInstanceAs
  (Decidable (b - a = 1 ∨ b - a = 2 ∨ b - a = 3 ∨ b - a = -1 ∨ b - a = -2 ∨ b - a = -3))

private theorem near_iff : ∀ a b : Label, near a b ↔
    a ≠ b ∧ ∃ i : Label, allowed (i - a) ∧ allowed (i - b) := by decide

private def nearCount (a b : Label) : ℕ :=
  (Finset.univ.filter (fun i : Label => near a i ∧ near b i)).card

private theorem step_iff_count : ∀ a b : Label, a ≠ b →
    ((b - a = 1 ∨ b - a = -1) ↔ nearCount a b = 4) := by decide

private theorem near_action (f : GraphAut graph) (sides : ∀ x : Vertex, (f.val x).2 = x.2)
    (a b : Label) : near (leftAction f sides a) (leftAction f sides b) ↔ near a b := by
  let e := leftAction f sides
  have image (x : Label) : f.val (x, false) = (e x, false) := Prod.ext rfl (sides _)
  have right (i : Label) : (f.val (i, true)).2 = true := sides _
  have liftForward (x i : Label) : allowed (i - x) → allowed ((f.val (i, true)).1 - e x) := by
    intro h
    have mapped := (f.property (x, false) (i, true)).mpr ((adj_false_true x i).mpr h)
    have rightImage : f.val (i, true) = ((f.val (i, true)).1, true) := Prod.ext rfl (right i)
    rw [image x, rightImage] at mapped
    exact (adj_false_true _ _).mp mapped
  constructor
  · intro h
    obtain ⟨different, i, ai, bi⟩ := (near_iff _ _).mp h
    have inverseSide : (f.val.symm (i, true)).2 = true := by
      have same := sides (f.val.symm (i, true))
      rw [Equiv.apply_symm_apply] at same
      exact same.symm
    let j := (f.val.symm (i, true)).1
    have inverse : f.val.symm (i, true) = (j, true) := Prod.ext rfl inverseSide
    have sends : f.val (j, true) = (i, true) := by rw [← inverse, Equiv.apply_symm_apply]
    have transfer (x : Label) (edge : allowed (i - e x)) : allowed (j - x) := by
      apply (adj_false_true x j).mp
      apply (f.property _ _).mp
      rw [image, sends]
      exact (adj_false_true _ _).mpr edge
    exact (near_iff _ _).mpr ⟨fun same => different (congrArg e same), j, transfer a ai, transfer b bi⟩
  · intro h
    obtain ⟨different, i, ai, bi⟩ := (near_iff _ _).mp h
    exact (near_iff _ _).mpr ⟨e.injective.ne different, _, liftForward a i ai, liftForward b i bi⟩

private theorem left_preserves_step (f : GraphAut graph) (sides : ∀ x : Vertex, (f.val x).2 = x.2)
    (a b : Label) (step : b - a = 1 ∨ b - a = -1) :
    leftAction f sides b - leftAction f sides a = 1 ∨ leftAction f sides b - leftAction f sides a = -1 := by
  let e := leftAction f sides
  have different : a ≠ b := by
    intro same
    subst b
    simp only [sub_self] at step
    exact (by decide : ¬ ((0 : Label) = 1 ∨ (0 : Label) = -1)) step
  have countEq : nearCount a b = nearCount (e a) (e b) := by
    have h := Nat.card_congr (Equiv.subtypeEquiv e (p := fun i => near a i ∧ near b i)
      (q := fun i => near (e a) i ∧ near (e b) i) (fun i =>
        (near_action f sides a i).symm.and (near_action f sides b i).symm))
    simpa only [nearCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using h
  exact (step_iff_count _ _ (e.injective.ne different)).mpr
    (countEq.symm.trans ((step_iff_count a b different).mp step))

private theorem no_reflected_neighborhood : ∀ j : Label, ∃ x : Label,
    allowed (0 - x) ∧ ¬ allowed (j - (1 - x)) := by decide

/-- The ordered orbit of the pair is disjoint from its transpose. -/
theorem cannot_exchange_reference_pair (f : GraphAut graph) :
    ¬ (f.val (0, false) = (1, false) ∧ f.val (1, false) = (0, false)) := by
  rintro ⟨forward, backward⟩
  have sides := preserves_sides f (congrArg Prod.snd forward)
  let e := leftAction f sides
  have zero : e 0 = 1 := congrArg Prod.fst forward
  have one : e 1 = 0 := congrArg Prod.fst backward
  have reflectedNat (n : ℕ) : e (n : Label) = 1 - (n : Label) := by
    induction n using Nat.twoStepInduction with
    | zero => simpa using zero
    | one => simpa using one
    | more n ih next =>
      have step : ((n + 2 : ℕ) : Label) - ((n + 1 : ℕ) : Label) = 1 := by
        push_cast
        ring
      have action := left_preserves_step f sides _ _ (Or.inl step)
      change e (((n + 2 : ℕ) : Label)) - e (((n + 1 : ℕ) : Label)) = 1 ∨
        e (((n + 2 : ℕ) : Label)) - e (((n + 1 : ℕ) : Label)) = -1 at action
      rcases action with inc | dec
      · rw [next] at inc
        have same : e (((n + 2 : ℕ) : Label)) = e (n : Label) := by
          rw [ih]
          push_cast at inc ⊢
          linear_combination inc
        have equal := e.injective same
        have impossible : (2 : Label) = 0 := by
          push_cast at equal
          linear_combination equal
        exact (by decide : (2 : Label) ≠ 0) impossible |>.elim
      · rw [next] at dec
        push_cast at dec ⊢
        linear_combination dec
  have reflectedAll (x : Label) : e x = 1 - x := by
    simpa only [ZMod.natCast_zmod_val] using reflectedNat x.val
  let j := (f.val (0, true)).1
  obtain ⟨x, source, impossible⟩ := no_reflected_neighborhood j
  have a : f.val (x, false) = (1 - x, false) := Prod.ext (reflectedAll x) (sides _)
  have b : f.val (0, true) = (j, true) := Prod.ext rfl (sides _)
  have adj := (f.property _ _).mpr ((adj_false_true x 0).mpr source)
  rw [a, b] at adj
  exact impossible ((adj_false_true _ _).mp adj)

def orientation (x y : Vertex) : Prop :=
  ∃ f : GraphAut graph, f.val (0, false) = x ∧ f.val (1, false) = y

theorem orientation_preserved (f : GraphAut graph) (x y : Vertex) :
    orientation (f.val x) (f.val y) ↔ orientation x y := by
  constructor
  · rintro ⟨g, gx, gy⟩
    refine ⟨f⁻¹ * g, ?_, ?_⟩
    · change f.val.symm (g.val (0, false)) = x
      rw [gx, Equiv.symm_apply_apply]
    · change f.val.symm (g.val (1, false)) = y
      rw [gy, Equiv.symm_apply_apply]
  · rintro ⟨g, gx, gy⟩
    exact ⟨f * g, congrArg f.val gx, congrArg f.val gy⟩

theorem orientation_asymmetric {x y : Vertex} (forward : orientation x y) : ¬ orientation y x := by
  obtain ⟨f, fx, fy⟩ := forward
  rintro ⟨g, gy, gx⟩
  apply cannot_exchange_reference_pair (f⁻¹ * g)
  constructor
  · change f.val.symm (g.val (0, false)) = (1, false)
    rw [gy, ← fy, Equiv.symm_apply_apply]
  · change f.val.symm (g.val (1, false)) = (0, false)
    rw [gx, ← fx, Equiv.symm_apply_apply]

private theorem orientation_left_direction (f : GraphAut graph) (a b : Label)
    (first : f.val (0, false) = (a, false)) (second : f.val (1, false) = (b, false)) :
    b - a = 1 := by
  have sides := preserves_sides f (congrArg Prod.snd first)
  have direction := left_preserves_step f sides 0 1 (Or.inl (by simp))
  have atZero : leftAction f sides 0 = a := congrArg Prod.fst first
  have atOne : leftAction f sides 1 = b := congrArg Prod.fst second
  rw [atZero, atOne] at direction
  rcases direction with positive | negative
  · exact positive
  · let g := translate (1 - a) * f
    have contradiction := cannot_exchange_reference_pair g
    exfalso
    apply contradiction
    constructor
    · change (translate (1 - a)).val (f.val (0, false)) = (1, false)
      rw [first]
      exact Prod.ext (by change a + (1 - a) = 1; ring) rfl
    · change (translate (1 - a)).val (f.val (1, false)) = (0, false)
      rw [second]
      exact Prod.ext (by change b + (1 - a) = 0; linear_combination negative) rfl

/-- A direct test for the reference orbital used by the graph reduction. -/
theorem orientation_iff (x y : Vertex) :
    orientation x y ↔ x.2 = y.2 ∧
      (if x.2 then y.1 - x.1 = -1 else y.1 - x.1 = 1) := by
  rcases x with ⟨a, sideA⟩
  rcases y with ⟨b, sideB⟩
  constructor
  · rintro ⟨f, first, second⟩
    cases sideA
    · have sides := preserves_sides f (congrArg Prod.snd first)
      have side : sideB = false := (congrArg Prod.snd second).symm.trans (sides (1, false))
      subst sideB
      exact ⟨rfl, orientation_left_direction f a b first second⟩
    · let g := reflected 0 * f
      have first' : g.val (0, false) = (0 - a, false) := by
        change (reflected 0).val (f.val (0, false)) = _
        rw [first]
        rfl
      have sides := preserves_sides g (congrArg Prod.snd first')
      have second' : g.val (1, false) = (0 - b, !sideB) := by
        change (reflected 0).val (f.val (1, false)) = _
        rw [second]
        rfl
      have side : (!sideB) = false := (congrArg Prod.snd second').symm.trans (sides (1, false))
      have eqSide : sideB = true := by cases sideB <;> simp_all
      subst sideB
      have direction := orientation_left_direction g (0 - a) (0 - b) first' second'
      refine ⟨rfl, ?_⟩
      change b - a = -1
      linear_combination -direction
  · rintro ⟨h, direction⟩
    change sideA = sideB at h
    subst sideB
    cases sideA
    · change b - a = 1 at direction
      refine ⟨translate a, ?_, ?_⟩
      · exact Prod.ext (by change 0 + a = a; simp) rfl
      · exact Prod.ext (by change 1 + a = b; linear_combination -direction) rfl
    · change b - a = -1 at direction
      refine ⟨reflected a, ?_, ?_⟩
      · exact Prod.ext (by change a - 0 = a; simp) rfl
      · exact Prod.ext (by change a - 1 = b; linear_combination -direction) rfl

end RSGPaper.EIGReference

end

-- From Work_EIGWreath
section

set_option autoImplicit false

namespace RSGPaper.EIGWreath

open RSGPaper.EIGOrderedClosure

def blockMap {X : Type} (sides : Equiv.Perm Bool) (actions : Bool → Equiv.Perm X) :
    Equiv.Perm (X × Bool) where
  toFun p := (actions p.2 p.1, sides p.2)
  invFun p := ((actions (sides.symm p.2)).symm p.1, sides.symm p.2)
  left_inv p := by
    apply Prod.ext <;> simp
  right_inv p := by
    apply Prod.ext <;> simp

@[simp] theorem blockMap_apply {X : Type} (sides : Equiv.Perm Bool)
    (actions : Bool → Equiv.Perm X) (p : X × Bool) :
    blockMap sides actions p = (actions p.2 p.1, sides p.2) := rfl

/-- Two independent copies of the label action and a permutation of the two copies. -/
def group {X : Type} (A : Subgroup (Equiv.Perm X)) : Subgroup (Equiv.Perm (X × Bool)) where
  carrier := {f | ∃ (sides : Equiv.Perm Bool) (actions : Bool → Equiv.Perm X),
    (∀ s, actions s ∈ A) ∧ f = blockMap sides actions}
  one_mem' := by
    refine ⟨1, fun _ => 1, fun _ => A.one_mem, ?_⟩
    apply Equiv.ext
    intro p
    rfl
  mul_mem' := by
    rintro f g ⟨t, a, inA, rfl⟩ ⟨u, b, inB, rfl⟩
    refine ⟨t * u, fun s => a (u s) * b s, fun s => A.mul_mem (inA _) (inB _), ?_⟩
    apply Equiv.ext
    intro p
    rfl
  inv_mem' := by
    rintro f ⟨t, a, inA, rfl⟩
    refine ⟨t.symm, fun s => (a (t.symm s))⁻¹, fun s => A.inv_mem (inA _), ?_⟩
    apply Equiv.ext
    intro p
    rfl

theorem blockMap_mem {X : Type} {A : Subgroup (Equiv.Perm X)} (sides : Equiv.Perm Bool)
    (actions : Bool → Equiv.Perm X) (inA : ∀ s, actions s ∈ A) : blockMap sides actions ∈ group A :=
  ⟨sides, actions, inA, rfl⟩

theorem same_copy_pair {X : Type} (A : Subgroup (Equiv.Perm X)) (s t : Bool) (a b c d : X) :
    (∃ f ∈ group A, f (a, s) = (c, t) ∧ f (b, s) = (d, t)) ↔
    ∃ f ∈ A, f a = c ∧ f b = d := by
  constructor
  · rintro ⟨f, ⟨sides, actions, members, rfl⟩, first, second⟩
    exact ⟨actions s, members s, congrArg Prod.fst first, congrArg Prod.fst second⟩
  · rintro ⟨f, mem, first, second⟩
    refine ⟨blockMap (Equiv.swap s t) (fun _ => f), blockMap_mem _ _ (fun _ => mem), ?_, ?_⟩
    · exact Prod.ext first (Equiv.swap_apply_left s t)
    · exact Prod.ext second (Equiv.swap_apply_left s t)

theorem cross_copy_pair {X : Type} (A : Subgroup (Equiv.Perm X))
    (transitive : ∀ a b : X, ∃ f ∈ A, f a = b)
    {a b c d : X × Bool} (cross : a.2 ≠ b.2) (cross' : c.2 ≠ d.2) :
    ∃ f ∈ group A, f a = c ∧ f b = d := by
  obtain ⟨g, inG, left⟩ := transitive a.1 c.1
  obtain ⟨h, inH, right⟩ := transitive b.1 d.1
  let side := Equiv.swap a.2 c.2
  have target : side a.2 = c.2 := Equiv.swap_apply_left _ _
  have rightSide : side b.2 = d.2 := by
    have different : side b.2 ≠ c.2 := by rw [← target]; exact side.injective.ne cross.symm
    generalize cEq : c.2 = C at different cross'
    generalize dEq : d.2 = D at cross' ⊢
    generalize sEq : side b.2 = B at different ⊢
    cases B <;> cases C <;> cases D <;> simp_all
  let action (s : Bool) := if s = a.2 then g else h
  refine ⟨blockMap side action, blockMap_mem _ _ (fun s => ?_), ?_, ?_⟩
  · by_cases sSame : s = a.2
    · simpa [action, sSame] using inG
    · simpa [action, sSame] using inH
  · exact Prod.ext (by simpa [action] using left) target
  · exact Prod.ext (by simpa [action, cross.symm] using right) rightSide

private theorem same_copy_preserved {X : Type} {A : Subgroup (Equiv.Perm X)}
    {f : Equiv.Perm (X × Bool)} (closed : f ∈ closure (group A)) (p q : X × Bool) :
    (f p).2 = (f q).2 ↔ p.2 = q.2 := by
  obtain ⟨g, ⟨sides, actions, _, rfl⟩, gp, gq⟩ := closed p q
  rw [← gp, ← gq]
  change sides p.2 = sides q.2 ↔ p.2 = q.2
  exact sides.injective.eq_iff

private def layerPerm {X : Type} (f : Equiv.Perm (X × Bool)) (sides : Equiv.Perm Bool)
    (projects : ∀ p, (f p).2 = sides p.2) (s : Bool) : Equiv.Perm X where
  toFun x := (f (x, s)).1
  invFun y := (f.symm (y, sides s)).1
  left_inv x := by
    have q : ((f (x, s)).1, sides s) = f (x, s) := Prod.ext rfl (projects (x, s)).symm
    change (f.symm ((f (x, s)).1, sides s)).1 = x
    rw [q, Equiv.symm_apply_apply]
  right_inv y := by
    let p := f.symm (y, sides s)
    have side : p.2 = s := by
      apply sides.injective
      rw [← projects p]
      exact congrArg Prod.snd (f.apply_symm_apply (y, sides s))
    change (f (p.1, s)).1 = y
    have q : (p.1, s) = p := Prod.ext rfl side.symm
    rw [q]
    exact congrArg Prod.fst (f.apply_symm_apply (y, sides s))

private theorem side_perm {X : Type} [Nonempty X] {A : Subgroup (Equiv.Perm X)}
    {f : Equiv.Perm (X × Bool)} (closed : f ∈ closure (group A)) :
    ∃ sides : Equiv.Perm Bool, ∀ p, (f p).2 = sides p.2 := by
  obtain ⟨root⟩ := (inferInstance : Nonempty X)
  let image (s : Bool) := (f (root, s)).2
  have injective : Function.Injective image := fun b c h => (same_copy_preserved closed (root, b) (root, c)).mp h
  let sides : Equiv.Perm Bool := Equiv.ofBijective image (⟨injective, Finite.surjective_of_injective injective⟩)
  refine ⟨sides, ?_⟩
  intro p
  exact (same_copy_preserved closed p (root, p.2)).mpr rfl

/-- Taking the ordered-pair closure commutes with making the two-copy wreath action. -/
theorem closure_group_eq {X : Type} [Nonempty X] (A : Subgroup (Equiv.Perm X)) :
    closure (group A) = group (closure A) := by
  ext f
  constructor
  · intro closed
    obtain ⟨sides, projects⟩ := side_perm closed
    let layer := layerPerm f sides projects
    have inLayer (b : Bool) : layer b ∈ closure A := by
      intro x y
      obtain ⟨g, ⟨otherSides, actions, members, rfl⟩, first, second⟩ := closed (x, b) (y, b)
      exact ⟨actions b, members b, congrArg Prod.fst first, congrArg Prod.fst second⟩
    refine ⟨sides, layer, inLayer, ?_⟩
    apply Equiv.ext
    intro p
    exact Prod.ext rfl (projects p)
  · rintro ⟨sides, actions, inClosure, rfl⟩ p q
    by_cases same : p.2 = q.2
    · obtain ⟨a, member, fp, fq⟩ := inClosure p.2 p.1 q.1
      refine ⟨blockMap sides (fun _ => a), blockMap_mem _ _ (fun _ => member), ?_, ?_⟩
      · exact Prod.ext fp rfl
      · change (a q.1, sides q.2) = (actions q.2 q.1, sides q.2)
        rw [← same]
        exact Prod.ext fq rfl
    · obtain ⟨a, inA, fp, _⟩ := inClosure p.2 p.1 p.1
      obtain ⟨b, inB, fq, _⟩ := inClosure q.2 q.1 q.1
      let action (s : Bool) := if s = p.2 then a else b
      refine ⟨blockMap sides action, blockMap_mem _ _ (fun s => ?_), ?_, ?_⟩
      · by_cases h : s = p.2
        · simpa [action, h] using inA
        · simpa [action, h] using inB
      · exact Prod.ext (by simpa [action] using fp) rfl
      · exact Prod.ext (by simpa [action, Ne.symm same] using fq) rfl

end RSGPaper.EIGWreath

end

-- From Work_EIGCartesianInstances
section

set_option autoImplicit false

namespace RSGPaper.EIGCartesian

open RSGRecognition RSGPaper.EIGWreath

theorem reference_common_ne_two (v a b : EIGReference.Vertex)
    (first : EIGReference.graph.Adj v a) (second : EIGReference.graph.Adj v b) (different : a ≠ b) :
    (common EIGReference.graph a b).ncard ≠ 2 := by
  have single : common EIGReference.graph a b = {v} := by
    ext x
    change EIGReference.graph.Adj a x ∧ EIGReference.graph.Adj b x ↔ x = v
    exact ⟨fun h => EIGReference.unique_common_of_adj a b x v different h.1 h.2 first.symm second.symm,
      fun eq => eq.symm ▸ ⟨first.symm, second.symm⟩⟩
  rw [single, Set.ncard_singleton]
  decide

def double {X : Type} : SimpleGraph (X × Bool) where
  Adj p q := p.2 ≠ q.2
  symm := ⟨by intro a b h; exact Ne.symm h⟩
  loopless := ⟨by intro a; exact fun h => h rfl⟩

private theorem bool_opposite_same {a b c : Bool} (first : a ≠ c) (second : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem bool_ne_not (b : Bool) : b ≠ !b := by cases b <;> decide

theorem double_connected {X : Type} [Nonempty X] : (double (X := X)).Connected := by
  obtain ⟨r⟩ := (inferInstance : Nonempty X)
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨(r, false), ?_⟩
  rintro ⟨p, side⟩
  cases side
  · have first : (double (X := X)).Adj (r, false) (r, true) := Bool.false_ne_true
    have second : (double (X := X)).Adj (r, true) (p, false) := Ne.symm Bool.false_ne_true
    exact first.reachable.trans second.reachable
  · have edge : (double (X := X)).Adj (r, false) (p, true) := Bool.false_ne_true
    exact edge.reachable

theorem double_common_card {X : Type} {v a b : X × Bool}
    (first : (double (X := X)).Adj v a) (second : (double (X := X)).Adj v b) :
    (common (double (X := X)) a b).ncard = Nat.card X := by
  have sameSide : a.2 = b.2 := bool_opposite_same (Ne.symm first) (Ne.symm second)
  let e : common (double (X := X)) a b ≃ X :=
    { toFun := fun x => x.val.1
      invFun := fun x => ⟨(x, !a.2), bool_ne_not a.2, fun h => bool_ne_not a.2 (sameSide.trans h)⟩
      left_inv := fun x => by
        apply Subtype.ext
        have same : (!a.2) = x.val.2 :=
          bool_opposite_same (Ne.symm (bool_ne_not a.2)) (Ne.symm x.property.1)
        exact Prod.ext rfl same
      right_inv := fun _ => rfl }
  simpa only [Nat.card_coe_set_eq] using Nat.card_congr e

theorem double_common_ne_two {X : Type} (large : 3 ≤ Nat.card X) (v a b : X × Bool)
    (first : (double (X := X)).Adj v a) (second : (double (X := X)).Adj v b) (_ : a ≠ b) :
    (common (double (X := X)) a b).ncard ≠ 2 := by
  rw [double_common_card first second]
  omega

theorem double_adj_iff_of_mem {X : Type} {A : Subgroup (Equiv.Perm X)} {f : Equiv.Perm (X × Bool)}
    (member : f ∈ group A) (x y : X × Bool) :
    (double (X := X)).Adj (f x) (f y) ↔ (double (X := X)).Adj x y := by
  obtain ⟨side, action, _, rfl⟩ := member
  change side x.2 ≠ side y.2 ↔ x.2 ≠ y.2
  exact not_congr side.injective.eq_iff

/-- The geometry graph on two copies already has a reversing involution in the wreath action at every edge. -/
theorem double_reverse_edge {X : Type} (A : Subgroup (Equiv.Perm X))
    (transitive : ∀ x y : X, ∃ f ∈ A, f x = y) (x y : X × Bool)
    (edge : (double (X := X)).Adj x y) :
    ∃ f ∈ group A, f * f = 1 ∧ f x = y ∧ f y = x := by
  obtain ⟨a, member, label⟩ := transitive x.1 y.1
  have inverse : a.symm y.1 = x.1 := a.symm_apply_eq.mpr label.symm
  let side := Equiv.swap x.2 y.2
  let actions (b : Bool) : Equiv.Perm X := if b = x.2 then a else a⁻¹
  let f := blockMap side actions
  have sideDiff : x.2 ≠ y.2 := edge
  have inA (b : Bool) : actions b ∈ A := by
    by_cases same : b = x.2
    · simpa [actions, same] using member
    · simpa [actions, same] using A.inv_mem member
  have sendsX : f x = y := Prod.ext (by simpa [f, actions] using label) (Equiv.swap_apply_left _ _)
  have sendsY : f y = x := Prod.ext (by simpa [f, actions, Ne.symm sideDiff] using inverse) (Equiv.swap_apply_right _ _)
  refine ⟨f, blockMap_mem _ _ inA, ?_, sendsX, sendsY⟩
  apply Equiv.ext
  rintro ⟨z, b⟩
  have choices : b = x.2 ∨ b = y.2 := by
    by_cases eq : b = x.2
    · exact Or.inl eq
    · exact Or.inr (bool_opposite_same eq (Ne.symm sideDiff))
  change f (f (z, b)) = (z, b)
  rcases choices with rfl | rfl
  · simp [f, side, actions, Ne.symm sideDiff]
  · simp [f, side, actions, Ne.symm sideDiff]

end RSGPaper.EIGCartesian

end

-- From Work_EIGProductGeometry
section

set_option autoImplicit false

namespace RSGPaper.EIGProductGeometry

open RSGRecognition SimpleGraph

def leftGeometry {X Y : Type} (G : SimpleGraph X) (p q : X × Y) : Prop :=
  G.Adj p.1 q.1 ∧ p.2 = q.2

def rightGeometry {X Y : Type} (H : SimpleGraph Y) (p q : X × Y) : Prop :=
  H.Adj p.2 q.2 ∧ p.1 = q.1

theorem split_of_constancy {X Y : Type} [Nonempty X] [Nonempty Y] (f : Equiv.Perm (X × Y))
    (left : ∀ p q, p.1 = q.1 → (f p).1 = (f q).1)
    (right : ∀ p q, p.2 = q.2 → (f p).2 = (f q).2) :
    ∃ (a : Equiv.Perm X) (b : Equiv.Perm Y), ∀ p : X × Y, f p = (a p.1, b p.2) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  let a (x : X) := (f (x, y₀)).1
  let b (y : Y) := (f (x₀, y)).2
  have aImage (p : X × Y) : (f p).1 = a p.1 := left p (p.1, y₀) rfl
  have bImage (p : X × Y) : (f p).2 = b p.2 := right p (x₀, p.2) rfl
  have aBij : Function.Bijective a := by
    constructor
    · intro x y equal
      have sides : (f (x, y₀)).2 = (f (y, y₀)).2 := right _ _ rfl
      exact congrArg Prod.fst (f.injective (Prod.ext equal sides))
    · intro x
      obtain ⟨p, target⟩ := f.surjective (x, y₀)
      exact ⟨p.1, (aImage p).symm.trans (congrArg Prod.fst target)⟩
  have bBij : Function.Bijective b := by
    constructor
    · intro x y equal
      have sides : (f (x₀, x)).1 = (f (x₀, y)).1 := left _ _ rfl
      exact congrArg Prod.snd (f.injective (Prod.ext sides equal))
    · intro y
      obtain ⟨p, target⟩ := f.surjective (x₀, y)
      exact ⟨p.2, (bImage p).symm.trans (congrArg Prod.snd target)⟩
  exact ⟨Equiv.ofBijective a aBij, Equiv.ofBijective b bBij,
    fun p => Prod.ext (aImage p) (bImage p)⟩

private theorem constant_on_walk {X Y : Type} {G : SimpleGraph X} (image : X → Y)
    (preserves : ∀ x y, G.Adj x y → image x = image y) {x y : X} (path : G.Reachable x y) :
    image x = image y := by
  rw [SimpleGraph.reachable_eq_reflTransGen] at path
  induction path with
  | refl => rfl
  | tail _ edge ih => exact ih.trans (preserves _ _ edge)

/-- The two geometry colors recover the factors of the product. -/
theorem split_geometry {X Y : Type} {G : SimpleGraph X} {H : SimpleGraph Y}
    (connectedG : G.Connected) (connectedH : H.Connected) (f : Equiv.Perm (X × Y))
    (left : ∀ p q, leftGeometry G (f p) (f q) ↔ leftGeometry G p q)
    (right : ∀ p q, rightGeometry H (f p) (f q) ↔ rightGeometry H p q) :
    ∃ (a : GraphAut G) (b : GraphAut H), ∀ p : X × Y, f p = (a.val p.1, b.val p.2) := by
  letI : Nonempty X := connectedG.nonempty
  letI : Nonempty Y := connectedH.nonempty
  have constLeft (p q : X × Y) (same : p.1 = q.1) : (f p).1 = (f q).1 := by
    rcases p with ⟨x, p⟩
    rcases q with ⟨y, q⟩
    change x = y at same
    subst y
    exact constant_on_walk (fun i => (f (x, i)).1)
      (fun i j edge => ((right (x, i) (x, j)).mpr ⟨edge, rfl⟩).2) (connectedH p q)
  have constRight (p q : X × Y) (same : p.2 = q.2) : (f p).2 = (f q).2 := by
    rcases p with ⟨p, x⟩
    rcases q with ⟨q, y⟩
    change x = y at same
    subst y
    exact constant_on_walk (fun i => (f (i, x)).2)
      (fun i j edge => ((left (i, x) (j, x)).mpr ⟨edge, rfl⟩).2) (connectedG p q)
  obtain ⟨a, b, product⟩ := split_of_constancy f constLeft constRight
  obtain ⟨x₀⟩ := connectedG.nonempty
  obtain ⟨y₀⟩ := connectedH.nonempty
  have leftAut (x y : X) : G.Adj (a x) (a y) ↔ G.Adj x y := by
    have e := left (x, y₀) (y, y₀)
    rw [product, product] at e
    exact ⟨fun h => (e.mp ⟨h, rfl⟩).1, fun h => (e.mpr ⟨h, rfl⟩).1⟩
  have rightAut (x y : Y) : H.Adj (b x) (b y) ↔ H.Adj x y := by
    have e := right (x₀, x) (x₀, y)
    rw [product, product] at e
    exact ⟨fun h => (e.mp ⟨h, rfl⟩).1, fun h => (e.mpr ⟨h, rfl⟩).1⟩
  exact ⟨⟨a, leftAut⟩, ⟨b, rightAut⟩, product⟩

/-- Recover the actions on the two directions when an automorphism preserves coordinate fibers. -/
theorem split_cartesian {X : Type} [Nonempty X] {G : SimpleGraph X} (f : GraphAut (G □ G))
    (left : ∀ p q, p.1 = q.1 → (f.val p).1 = (f.val q).1)
    (right : ∀ p q, p.2 = q.2 → (f.val p).2 = (f.val q).2) :
    ∃ (a b : GraphAut G), ∀ p : X × X, f.val p = (a.val p.1, b.val p.2) := by
  obtain ⟨a, b, product⟩ := split_of_constancy f.val left right
  obtain ⟨root⟩ := (inferInstance : Nonempty X)
  have leftAut (x y : X) : G.Adj (a x) (a y) ↔ G.Adj x y := by
    have e := f.property (x, root) (y, root)
    rw [product, product, SimpleGraph.boxProd_adj_left, SimpleGraph.boxProd_adj_left] at e
    exact e
  have rightAut (x y : X) : G.Adj (b x) (b y) ↔ G.Adj x y := by
    have e := f.property (root, x) (root, y)
    rw [product, product, SimpleGraph.boxProd_adj_right, SimpleGraph.boxProd_adj_right] at e
    exact e
  exact ⟨⟨a, leftAut⟩, ⟨b, rightAut⟩, product⟩

end RSGPaper.EIGProductGeometry

end

-- From Work_EIGTransporterGraph
section

set_option autoImplicit false

namespace RSGPaper.EIGTransporterGraph

open RSGRecognition SimpleGraph RSGPaper.EIGOrderedClosure RSGPaper.EIGProductGeometry

abbrev Side (X : Type) := X × Bool
abbrev Ref := EIGReference.Vertex
abbrev Vertex (X : Type) := (Side X × Side X) × (Ref × Ref)

def pairOrbit {X : Type} (A : Subgroup (Equiv.Perm X)) (p q : X × X) : Prop :=
  ∃ g ∈ A, g p.1 = q.1 ∧ g p.2 = q.2

theorem pairOrbit_refl {X : Type} (A : Subgroup (Equiv.Perm X)) (p : X × X) : pairOrbit A p p :=
  ⟨1, A.one_mem, rfl, rfl⟩

theorem pairOrbit_symm {X : Type} {A : Subgroup (Equiv.Perm X)} {p q : X × X}
    (h : pairOrbit A p q) : pairOrbit A q p := by
  obtain ⟨g, member, a, b⟩ := h
  exact ⟨g⁻¹, A.inv_mem member, g.symm_apply_eq.mpr a.symm, g.symm_apply_eq.mpr b.symm⟩

theorem pairOrbit_trans {X : Type} {A : Subgroup (Equiv.Perm X)} {p q r : X × X}
    (first : pairOrbit A p q) (second : pairOrbit A q r) : pairOrbit A p r := by
  obtain ⟨g, inG, a, b⟩ := first
  obtain ⟨h, inH, c, d⟩ := second
  exact ⟨h * g, A.mul_mem inH inG, (congrArg h a).trans c, (congrArg h b).trans d⟩

theorem pairOrbit_distinct {X : Type} {A : Subgroup (Equiv.Perm X)} {p q : X × X}
    (h : pairOrbit A p q) (distinct : p.1 ≠ p.2) : q.1 ≠ q.2 := by
  obtain ⟨g, _, a, b⟩ := h
  exact fun same => distinct (g.injective (a.trans (same.trans b.symm)))

theorem orbit_action {X : Type} {A : Subgroup (Equiv.Perm X)}
    {g : Equiv.Perm X} (inClosure : g ∈ closure A) (r : X × X) (x y : X) :
    pairOrbit A r (g x, g y) ↔ pairOrbit A r (x, y) := by
  have steps : pairOrbit A (x, y) (g x, g y) := inClosure x y
  exact ⟨fun h => pairOrbit_trans h (pairOrbit_symm steps), fun h => pairOrbit_trans h steps⟩

theorem orientation_ne {x y : Ref} (h : EIGReference.orientation x y) : x ≠ y := by
  obtain ⟨f, first, second⟩ := h
  intro equal
  have same : ((0 : EIGReference.Label), false) = (1, false) :=
    f.val.injective (first.trans (equal.trans second.symm))
  exact (by decide : (0 : EIGReference.Label) ≠ 1) (congrArg Prod.fst same)

def designatedPair {X : Type} (A : Subgroup (Equiv.Perm X)) (u v : X) (x y : Side X) : Prop :=
  pairOrbit (EIGWreath.group A) ((u, false), (v, false)) (x, y) ∨
    pairOrbit (EIGWreath.group A) ((u, false), (v, false)) (y, x)

theorem designatedPair_symm {X : Type} {A : Subgroup (Equiv.Perm X)} {u v : X} {x y : Side X}
    (h : designatedPair A u v x y) : designatedPair A u v y x := h.symm

theorem designatedPair_ne {X : Type} {A : Subgroup (Equiv.Perm X)} {u v : X} {x y : Side X}
    (different : u ≠ v) (h : designatedPair A u v x y) : x ≠ y := by
  have pair : ((u, false) : Side X) ≠ (v, false) := fun same => different (congrArg Prod.fst same)
  exact h.elim (fun h => pairOrbit_distinct h pair) (fun h => Ne.symm (pairOrbit_distinct h pair))

def movesOne {X : Type} (r : X → X → Prop) (x y : X × X) : Prop :=
  (r x.1 y.1 ∧ x.2 = y.2) ∨ (r x.2 y.2 ∧ x.1 = y.1)

theorem movesOne_symm {X : Type} {r : X → X → Prop} (symmetric : ∀ x y, r x y → r y x)
    {x y : X × X} (h : movesOne r x y) : movesOne r y x :=
  h.imp (fun a => ⟨symmetric _ _ a.1, a.2.symm⟩) (fun a => ⟨symmetric _ _ a.1, a.2.symm⟩)

theorem movesOne_ne {X : Type} {r : X → X → Prop} (distinct : ∀ x y, r x y → x ≠ y)
    {x y : X × X} (h : movesOne r x y) : x ≠ y :=
  fun same => h.elim (fun h => distinct _ _ h.1 (congrArg Prod.fst same))
    (fun h => distinct _ _ h.1 (congrArg Prod.snd same))

def baseGeometry {X : Type} (x y : Vertex X) : Prop :=
  leftGeometry (EIGCartesian.double □ EIGCartesian.double) x y

def referenceGeometry {X : Type} (x y : Vertex X) : Prop :=
  rightGeometry (EIGReference.graph □ EIGReference.graph) x y

def orderedPattern {X : Type} (A : Subgroup (Equiv.Perm X)) (r : Side X × Side X)
    (x y : Vertex X) : Prop :=
  pairOrbit (EIGWreath.group A) r (x.1.1, y.1.1) ∧
    pairOrbit (EIGWreath.group A) r (y.1.2, x.1.2) ∧
    EIGReference.orientation x.2.1 y.2.1 ∧ EIGReference.orientation y.2.2 x.2.2

def orbital {X : Type} (A : Subgroup (Equiv.Perm X)) (r : Side X × Side X)
    (x y : Vertex X) : Prop :=
  orderedPattern A r x y ∨ orderedPattern A r y x

def designated {X : Type} (A : Subgroup (Equiv.Perm X)) (u v : X) (x y : Vertex X) : Prop :=
  movesOne (designatedPair A u v) x.1 y.1 ∧ movesOne EIGReference.graph.Adj x.2 y.2

/-- The simple graph obtained by forgetting the geometry, orbital, and designated edge colors. -/
def graph {X : Type} (A : Subgroup (Equiv.Perm X)) (u v : X) : SimpleGraph (Vertex X) where
  Adj x y := baseGeometry x y ∨ referenceGeometry x y ∨
    (∃ r : Side X × Side X, r.1 ≠ r.2 ∧ orbital A r x y) ∨ designated A u v x y
  symm := ⟨by
    intro x y edge
    rcases edge with base | ref | ⟨r, different, orbit⟩ | desig
    · exact Or.inl ⟨base.1.symm, base.2.symm⟩
    · exact Or.inr (Or.inl ⟨ref.1.symm, ref.2.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨r, different, orbit.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨movesOne_symm (fun _ _ h => designatedPair_symm h) desig.1,
        movesOne_symm (fun _ _ h => h.symm) desig.2⟩))⟩
  loopless := ⟨by
    intro x edge
    rcases edge with base | ref | ⟨r, _, orbit⟩ | desig
    · exact (EIGCartesian.double □ EIGCartesian.double).irrefl base.1
    · exact (EIGReference.graph □ EIGReference.graph).irrefl ref.1
    · rcases orbit with form | form <;> exact (orientation_ne form.2.2.1) rfl
    · exact movesOne_ne (fun _ _ h => EIGReference.graph.ne_of_adj h) desig.2 rfl⟩

structure Respects {X : Type} (A : Subgroup (Equiv.Perm X)) (u v : X) (f : Equiv.Perm (Vertex X)) : Prop where
  base : ∀ x y, baseGeometry (f x) (f y) ↔ baseGeometry x y
  reference : ∀ x y, referenceGeometry (f x) (f y) ↔ referenceGeometry x y
  orbits : ∀ r, r.1 ≠ r.2 → ∀ x y, orbital A r (f x) (f y) ↔ orbital A r x y
  designated : ∀ x y, designated A u v (f x) (f y) ↔ designated A u v x y

def automorphism {X : Type} {A : Subgroup (Equiv.Perm X)} {u v : X} {f : Equiv.Perm (Vertex X)}
    (preserves : Respects A u v f) : GraphAut (graph A u v) := by
  refine ⟨f, fun x y => ?_⟩
  simp only [graph, preserves.base x y, preserves.reference x y, preserves.designated x y]
  have orbit : (∃ r : Side X × Side X, r.1 ≠ r.2 ∧ orbital A r (f x) (f y)) ↔
      ∃ r : Side X × Side X, r.1 ≠ r.2 ∧ orbital A r x y := by
    exact ⟨fun ⟨r, h, a⟩ => ⟨r, h, (preserves.orbits r h x y).mp a⟩,
      fun ⟨r, h, a⟩ => ⟨r, h, (preserves.orbits r h x y).mpr a⟩⟩
  rw [orbit]

theorem connected {X : Type} [Nonempty X] (A : Subgroup (Equiv.Perm X)) (u v : X) :
    (graph A u v).Connected := by
  let base : SimpleGraph (Side X × Side X) := EIGCartesian.double □ EIGCartesian.double
  let ref : SimpleGraph (Ref × Ref) := EIGReference.graph □ EIGReference.graph
  have baseConnected : base.Connected := EIGCartesian.double_connected.boxProd EIGCartesian.double_connected
  have refConnected : ref.Connected := EIGReference.connected.boxProd EIGReference.connected
  have paths := baseConnected.boxProd refConnected
  have containment : base.boxProd ref ≤ graph A u v := by
    intro x y edge
    rcases edge with left | right
    · exact Or.inl left
    · exact Or.inr (Or.inl right)
  exact SimpleGraph.Connected.mono containment paths

end RSGPaper.EIGTransporterGraph

end

-- From Work_EIGTransporterActions
section

set_option autoImplicit false

namespace RSGPaper.EIGTransporterGraph

open RSGRecognition SimpleGraph RSGPaper.EIGOrderedClosure RSGPaper.EIGProductGeometry

theorem Respects.mul {X : Type} {A : Subgroup (Equiv.Perm X)} {u v : X} {f g : Equiv.Perm (Vertex X)}
    (left : Respects A u v f) (right : Respects A u v g) : Respects A u v (f * g) :=
  ⟨fun x y => (left.base (g x) (g y)).trans (right.base x y),
    fun x y => (left.reference (g x) (g y)).trans (right.reference x y),
    fun r distinct x y => (left.orbits r distinct (g x) (g y)).trans (right.orbits r distinct x y),
    fun x y => (left.designated (g x) (g y)).trans (right.designated x y)⟩

theorem double_adj_iff_of_closure {X : Type} {A : Subgroup (Equiv.Perm X)} {f : Equiv.Perm (Side X)}
    (member : f ∈ closure (EIGWreath.group A)) (x y : Side X) :
    (EIGCartesian.double (X := X)).Adj (f x) (f y) ↔ (EIGCartesian.double (X := X)).Adj x y := by
  obtain ⟨g, inG, left, right⟩ := member x y
  rw [← left, ← right]
  exact EIGCartesian.double_adj_iff_of_mem inG x y

theorem designatedPair_action {X : Type} {A : Subgroup (Equiv.Perm X)} {f : Equiv.Perm (Side X)}
    (member : f ∈ closure (EIGWreath.group A)) (u v : X) (x y : Side X) :
    designatedPair A u v (f x) (f y) ↔ designatedPair A u v x y :=
  (orbit_action member _ x y).or (orbit_action member _ y x)

theorem movesOne_action {X : Type} {r : X → X → Prop} (a b : Equiv.Perm X)
    (keepsA : ∀ x y, r (a x) (a y) ↔ r x y) (keepsB : ∀ x y, r (b x) (b y) ↔ r x y)
    (x y : X × X) : movesOne r (a x.1, b x.2) (a y.1, b y.2) ↔ movesOne r x y := by
  simp only [movesOne, keepsA x.1 y.1, keepsB x.2 y.2, a.injective.eq_iff, b.injective.eq_iff]

abbrev CoordinateActions (X : Type) :=
  (Equiv.Perm (Side X) × Equiv.Perm (Side X)) × (GraphAut EIGReference.graph × GraphAut EIGReference.graph)

def coordinateHom (X : Type) : CoordinateActions X →* Equiv.Perm (Vertex X) where
  toFun p := (p.1.1.prodCongr p.1.2).prodCongr (p.2.1.val.prodCongr p.2.2.val)
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

def coordinateMap {X : Type} (a b : Equiv.Perm (Side X)) (p q : GraphAut EIGReference.graph) :
    Equiv.Perm (Vertex X) := coordinateHom X ((a, b), (p, q))

@[simp] theorem coordinateMap_apply {X : Type} (a b : Equiv.Perm (Side X))
    (p q : GraphAut EIGReference.graph) (x : Vertex X) :
    coordinateMap a b p q x = ((a x.1.1, b x.1.2), (p.val x.2.1, q.val x.2.2)) := rfl

theorem coordinateMap_respects {X : Type} (A : Subgroup (Equiv.Perm X)) (u v : X)
    (a b : Equiv.Perm (Side X)) (p q : GraphAut EIGReference.graph)
    (inA : a ∈ closure (EIGWreath.group A)) (inB : b ∈ closure (EIGWreath.group A)) :
    Respects A u v (coordinateMap a b p q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    simp only [baseGeometry, leftGeometry, coordinateMap_apply, SimpleGraph.boxProd_adj,
      double_adj_iff_of_closure inA, double_adj_iff_of_closure inB, Prod.mk.injEq,
      a.injective.eq_iff, b.injective.eq_iff, p.val.injective.eq_iff, q.val.injective.eq_iff]
    simp only [Prod.ext_iff]
  · intro x y
    simp only [referenceGeometry, rightGeometry, coordinateMap_apply, SimpleGraph.boxProd_adj,
      p.property x.2.1 y.2.1, q.property x.2.2 y.2.2, Prod.mk.injEq,
      a.injective.eq_iff, b.injective.eq_iff, p.val.injective.eq_iff, q.val.injective.eq_iff]
    simp only [Prod.ext_iff]
  · intro r _ x y
    simp only [orbital, orderedPattern, coordinateMap_apply, orbit_action inA, orbit_action inB,
      EIGReference.orientation_preserved p, EIGReference.orientation_preserved q]
  · intro x y
    simp only [designated, coordinateMap_apply]
    exact (movesOne_action a b (designatedPair_action inA u v) (designatedPair_action inB u v) x.1 y.1).and
      (movesOne_action p.val q.val p.property q.property x.2 y.2)

theorem coordinateMap_pow {X : Type} {a b : Equiv.Perm (Side X)} {p q : GraphAut EIGReference.graph}
    {m : ℕ} (pa : a ^ m = 1) (pb : b ^ m = 1) (pp : p ^ m = 1) (pq : q ^ m = 1) :
    coordinateMap a b p q ^ m = 1 := by
  unfold coordinateMap
  rw [← map_pow, show (((a, b), (p, q)) : CoordinateActions X) ^ m = 1 from
    Prod.ext (Prod.ext pa pb) (Prod.ext pp pq), map_one]

def swapBoth (X : Type) : Equiv.Perm (Vertex X) :=
  (Equiv.prodComm (Side X) (Side X)).prodCongr (Equiv.prodComm Ref Ref)

@[simp] theorem swapBoth_apply {X : Type} (x : Vertex X) :
    swapBoth X x = ((x.1.2, x.1.1), (x.2.2, x.2.1)) := rfl

theorem swapBoth_respects {X : Type} (A : Subgroup (Equiv.Perm X)) (u v : X) :
    Respects A u v (swapBoth X) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    simp only [baseGeometry, leftGeometry, swapBoth_apply, SimpleGraph.boxProd_adj, Prod.mk.injEq, Prod.ext_iff]
    tauto
  · intro x y
    simp only [referenceGeometry, rightGeometry, swapBoth_apply, SimpleGraph.boxProd_adj, Prod.mk.injEq,
      Prod.ext_iff]
    tauto
  · intro r _ x y
    simp only [orbital, orderedPattern, swapBoth_apply]
    tauto
  · intro x y
    simp only [designated, movesOne, swapBoth_apply]
    tauto

theorem colored_transitive {X : Type} (A : Subgroup (Equiv.Perm X)) (u v : X)
    (transitive : ∀ a b : X, ∃ f ∈ A, f a = b) (x y : Vertex X) :
    ∃ f : Equiv.Perm (Vertex X), Respects A u v f ∧ f x = y := by
  have together (a b : Side X) : ∃ f ∈ EIGWreath.group A, f a = b := by
    obtain ⟨h, inH, sends⟩ := transitive a.1 b.1
    let f := EIGWreath.blockMap (Equiv.swap a.2 b.2) (fun _ => h)
    exact ⟨f, EIGWreath.blockMap_mem _ _ (fun _ => inH), Prod.ext sends (Equiv.swap_apply_left _ _)⟩
  obtain ⟨f, inF, a⟩ := together x.1.1 y.1.1
  obtain ⟨g, inG, b⟩ := together x.1.2 y.1.2
  obtain ⟨r, c⟩ := EIGReference.vertexTransitive x.2.1 y.2.1
  obtain ⟨s, d⟩ := EIGReference.vertexTransitive x.2.2 y.2.2
  exact ⟨coordinateMap f g r s, coordinateMap_respects A u v f g r s
    (le_closure _ inF) (le_closure _ inG), Prod.ext (Prod.ext a b) (Prod.ext c d)⟩

end RSGPaper.EIGTransporterGraph

end

-- From Work_EIGTransporterRecover
section

set_option autoImplicit false

namespace RSGPaper.EIGTransporterGraph

open RSGRecognition SimpleGraph RSGPaper.EIGOrderedClosure RSGPaper.EIGProductGeometry

def pinnedStart {X : Type} (u : X) : Vertex X :=
  (((u, false), (u, false)), ((0, false), (0, false)))

def pinnedEnd {X : Type} (u v : X) : Vertex X :=
  (((v, false), (u, false)), ((0, true), (0, false)))

theorem pinned_designated {X : Type} (A : Subgroup (Equiv.Perm X)) (u v : X) :
    designated A u v (pinnedStart u) (pinnedEnd u v) := by
  refine ⟨Or.inl ⟨Or.inl (pairOrbit_refl _ _), rfl⟩, Or.inl ⟨?_, rfl⟩⟩
  exact (EIGReference.adj_false_true 0 0).mpr (Or.inl (sub_self 0))

theorem pinned_adjacent {X : Type} (A : Subgroup (Equiv.Perm X)) (u v : X) :
    (graph A u v).Adj (pinnedStart u) (pinnedEnd u v) :=
  Or.inr (Or.inr (Or.inr (pinned_designated A u v)))

private theorem recover_independent {X : Type} [Nonempty X] {A : Subgroup (Equiv.Perm X)} {u v : X}
    (large : 3 ≤ Nat.card X) (distinct : u ≠ v) (f : Equiv.Perm (Vertex X)) (respects : Respects A u v f)
    (sends : f (pinnedStart u) = pinnedEnd u v) (returns : f (pinnedEnd u v) = pinnedStart u) :
    ∃ (a b : GraphAut (EIGCartesian.double (X := X))) (p q : GraphAut EIGReference.graph),
      ∀ x, f x = ((a.val x.1.1, b.val x.1.2), (p.val x.2.1, q.val x.2.2)) := by
  have base := (EIGCartesian.double_connected (X := X)).boxProd (EIGCartesian.double_connected (X := X))
  have ref := EIGReference.connected.boxProd EIGReference.connected
  obtain ⟨g, h, product⟩ := split_geometry base ref f respects.base respects.reference
  have gSends : g.val (pinnedStart u).1 = (pinnedEnd u v).1 :=
    congrArg Prod.fst ((product _).symm.trans sends)
  have gReturns : g.val (pinnedEnd u v).1 = (pinnedStart u).1 :=
    congrArg Prod.fst ((product _).symm.trans returns)
  have hSends : h.val (pinnedStart u).2 = (pinnedEnd u v).2 :=
    congrArg Prod.snd ((product _).symm.trans sends)
  have hReturns : h.val (pinnedEnd u v).2 = (pinnedStart u).2 :=
    congrArg Prod.snd ((product _).symm.trans returns)
  have baseDirection := EIGCartesian.coordinate_fibers EIGCartesian.double_connected
    (EIGCartesian.double_common_ne_two large) g
  have refDirection := EIGCartesian.coordinate_fibers EIGReference.connected
    EIGCartesian.reference_common_ne_two h
  rcases baseDirection with ⟨g1, g2⟩ | swaps
  · rcases refDirection with ⟨h1, h2⟩ | refSwaps
    · obtain ⟨a, b, baseProduct⟩ := split_cartesian g g1 g2
      obtain ⟨p, q, refProduct⟩ := split_cartesian h h1 h2
      refine ⟨a, b, p, q, fun x => ?_⟩
      rw [product x, baseProduct, refProduct]
    · have contradiction := refSwaps.2 (pinnedStart u).2 (pinnedEnd u v).2 rfl
      rw [hSends, hReturns] at contradiction
      have sides : true = false := congrArg Prod.snd contradiction
      exact (Bool.false_ne_true sides.symm).elim
  · have contradiction := swaps.2 (pinnedStart u).1 (pinnedEnd u v).1 rfl
    rw [gSends, gReturns] at contradiction
    have same : v = u := congrArg Prod.fst contradiction
    exact (distinct same.symm).elim

private theorem first_action_preserves_orbits {X : Type} {A : Subgroup (Equiv.Perm X)} {u v : X}
    (transitive : ∀ x y : X, ∃ g ∈ A, g x = y)
    (f : Equiv.Perm (Vertex X)) (respects : Respects A u v f)
    (a b : GraphAut (EIGCartesian.double (X := X))) (p q : GraphAut EIGReference.graph)
    (product : ∀ x, f x = ((a.val x.1.1, b.val x.1.2), (p.val x.2.1, q.val x.2.2))) :
    a.val ∈ closure (EIGWreath.group A) := by
  intro x y
  by_cases same : x = y
  · subst y
    obtain ⟨g, inG, sends⟩ := transitive x.1 (a.val x).1
    exact (EIGWreath.same_copy_pair A x.2 (a.val x).2 x.1 x.1 (a.val x).1 (a.val x).1).mpr
      ⟨g, inG, sends, sends⟩
  · let left : Vertex X := ((x, y), ((0, false), (1, false)))
    let right : Vertex X := ((y, x), ((1, false), (0, false)))
    have ref : EIGReference.orientation (0, false) (1, false) := ⟨1, rfl, rfl⟩
    have pattern : orderedPattern A (x, y) left right :=
      ⟨pairOrbit_refl _ _, pairOrbit_refl _ _, ref, ref⟩
    have result := (respects.orbits (x, y) same left right).mpr (Or.inl pattern)
    rcases result with forward | reversed
    · have h := forward.1
      rw [product left, product right] at h
      exact h
    · have h := reversed.2.2.1
      rw [product right, product left] at h
      have oriented := (EIGReference.orientation_preserved p (0, false) (1, false)).mpr ref
      exact (EIGReference.orientation_asymmetric oriented h).elim

/-- Recover the pinned involution from any color-preserving reversal of the chosen edge. -/
theorem recover_transporter {X : Type} [Nonempty X] {A : Subgroup (Equiv.Perm X)} {u v : X}
    (large : 3 ≤ Nat.card X) (distinct : u ≠ v)
    (transitive : ∀ x y : X, ∃ g ∈ A, g x = y)
    (f : Equiv.Perm (Vertex X)) (respects : Respects A u v f) (square : f * f = 1)
    (sends : f (pinnedStart u) = pinnedEnd u v) (returns : f (pinnedEnd u v) = pinnedStart u) :
    ∃ g ∈ closure A, g * g = 1 ∧ g u = v ∧ g v = u := by
  obtain ⟨a, b, p, q, product⟩ := recover_independent large distinct f respects sends returns
  have inClosed := first_action_preserves_orbits transitive f respects a b p q product
  have aSends : a.val (u, false) = (v, false) :=
    congrArg (fun x : Vertex X => x.1.1) ((product _).symm.trans sends)
  have aReturns : a.val (v, false) = (u, false) :=
    congrArg (fun x : Vertex X => x.1.1) ((product _).symm.trans returns)
  have aInvolutive (x : Side X) : a.val (a.val x) = x := by
    let site : Vertex X := ((x, (u, false)), ((0, false), (0, false)))
    have twice : f (f site) = site := congrArg (fun g : Equiv.Perm (Vertex X) => g site) square
    have h := congrArg (fun x : Vertex X => x.1.1) twice
    rw [product (f site), product site] at h
    exact h
  rw [EIGWreath.closure_group_eq A] at inClosed
  obtain ⟨side, actions, members, aEq⟩ := inClosed
  rw [aEq] at aSends aReturns aInvolutive
  have fixedSide : side false = false := congrArg Prod.snd aSends
  refine ⟨actions false, members false, ?_, congrArg Prod.fst aSends, congrArg Prod.fst aReturns⟩
  apply Equiv.ext
  intro x
  have h := congrArg Prod.fst (aInvolutive (x, false))
  change (actions false) ((actions false) x) = x
  simpa only [EIGWreath.blockMap_apply, fixedSide] using h

end RSGPaper.EIGTransporterGraph

end

-- From Work_EIGTransporterForward
section

set_option autoImplicit false

namespace RSGPaper.EIGTransporterGraph

open RSGRecognition SimpleGraph RSGPaper.EIGOrderedClosure

def ColoredExchange {X : Type} (A : Subgroup (Equiv.Perm X)) (u v : X) (power : ℕ)
    (x y : Vertex X) : Prop :=
  ∃ f : Equiv.Perm (Vertex X), Respects A u v f ∧ f ^ power = 1 ∧ f x = y ∧ f y = x

private theorem power_of_square {K : Type} [Monoid K] {f : K} (square : f * f = 1) (n : ℕ) :
    f ^ (2 * n) = 1 := by rw [pow_mul, pow_two, square, one_pow]

private theorem paired_exchange {X K : Type} [Monoid K] {r : X → X → Prop}
    (act : K → X → X) (identity : ∀ x, act 1 x = x) (m : ℕ)
    (witness : ∀ x y, r x y → ∃ f : K, f ^ m = 1 ∧ act f x = y ∧ act f y = x)
    (x y : X × X) (edge : movesOne r x y) :
    ∃ a b : K, a ^ m = 1 ∧ b ^ m = 1 ∧ (act a x.1, act b x.2) = y ∧ (act a y.1, act b y.2) = x := by
  rcases edge with ⟨first, same⟩ | ⟨second, same⟩
  · obtain ⟨a, pow, forward, backward⟩ := witness _ _ first
    exact ⟨a, 1, pow, one_pow _,
      Prod.ext forward ((identity _).trans same), Prod.ext backward ((identity _).trans same.symm)⟩
  · obtain ⟨b, pow, forward, backward⟩ := witness _ _ second
    exact ⟨1, b, one_pow _, pow,
      Prod.ext ((identity _).trans same) forward, Prod.ext ((identity _).trans same.symm) backward⟩

private theorem combine {X : Type} (A : Subgroup (Equiv.Perm X)) (u v : X) (m : ℕ) (x y : Vertex X)
    (a b : closure (EIGWreath.group A)) (p q : GraphAut EIGReference.graph)
    (pa : a ^ m = 1) (pb : b ^ m = 1) (pp : p ^ m = 1) (pq : q ^ m = 1)
    (base : (a.val x.1.1, b.val x.1.2) = y.1) (baseBack : (a.val y.1.1, b.val y.1.2) = x.1)
    (ref : (p.val x.2.1, q.val x.2.2) = y.2) (refBack : (p.val y.2.1, q.val y.2.2) = x.2) :
    ColoredExchange A u v m x y := by
  let coercion := (closure (EIGWreath.group A)).subtype
  have aPower : a.val ^ m = 1 := by
    have h := congrArg coercion pa
    rw [map_pow, map_one] at h
    exact h
  have bPower : b.val ^ m = 1 := by
    have h := congrArg coercion pb
    rw [map_pow, map_one] at h
    exact h
  exact ⟨coordinateMap a.val b.val p q, coordinateMap_respects A u v a.val b.val p q a.property b.property,
    coordinateMap_pow aPower bPower pp pq, Prod.ext base ref, Prod.ext baseBack refBack⟩

private theorem base_geometry_witness {X : Type} (A : Subgroup (Equiv.Perm X))
    (transitive : ∀ x y : X, ∃ f ∈ A, f x = y) (m : ℕ) (x y : Side X)
    (edge : (EIGCartesian.double (X := X)).Adj x y) :
    ∃ f : closure (EIGWreath.group A), f ^ (2 * m) = 1 ∧ f.val x = y ∧ f.val y = x := by
  obtain ⟨f, member, square, forward, backward⟩ := EIGCartesian.double_reverse_edge A transitive x y edge
  refine ⟨⟨f, le_closure _ member⟩, ?_, forward, backward⟩
  exact Subtype.ext (power_of_square square m)

private theorem ref_geometry_witness (m : ℕ) (x y : Ref) (edge : EIGReference.graph.Adj x y) :
    ∃ f : GraphAut EIGReference.graph, f ^ (2 * m) = 1 ∧ f.val x = y ∧ f.val y = x := by
  obtain ⟨f, square, forward, backward⟩ := EIGReference.reverse_edge x y edge
  exact ⟨f, power_of_square square m, forward, backward⟩

private theorem reverse_base_geometry {X : Type} (A : Subgroup (Equiv.Perm X)) (u v : X)
    (transitive : ∀ x y : X, ∃ f ∈ A, f x = y) (m : ℕ) (x y : Vertex X)
    (edge : baseGeometry x y) : ColoredExchange A u v (2 * m) x y := by
  obtain ⟨a, b, pa, pb, forward, backward⟩ :=
    paired_exchange (fun (f : closure (EIGWreath.group A)) p => f.val p) (fun _ => rfl)
      (2 * m) (base_geometry_witness A transitive m) x.1 y.1 edge.1
  exact combine A u v (2 * m) x y a b 1 1 pa pb (one_pow _) (one_pow _) forward backward
    edge.2 edge.2.symm

private theorem reverse_ref_geometry {X : Type} (A : Subgroup (Equiv.Perm X)) (u v : X)
    (m : ℕ) (x y : Vertex X) (edge : referenceGeometry x y) :
    ColoredExchange A u v (2 * m) x y := by
  obtain ⟨a, b, pa, pb, forward, backward⟩ :=
    paired_exchange (fun (f : GraphAut EIGReference.graph) p => f.val p) (fun _ => rfl)
      (2 * m) (ref_geometry_witness m) x.2 y.2 edge.1
  exact combine A u v (2 * m) x y 1 1 a b (one_pow _) (one_pow _) pa pb
    edge.2 edge.2.symm forward backward

private theorem reverse_ordered_pattern {X : Type} (A : Subgroup (Equiv.Perm X)) (u v : X)
    (m : ℕ) (x y : Vertex X) (r : Side X × Side X) (edge : orderedPattern A r x y) :
    ColoredExchange A u v (2 * m) x y := by
  obtain ⟨a, inA, b1, b2⟩ := pairOrbit_trans (pairOrbit_symm edge.2.1) edge.1
  obtain ⟨refL, left1, left2⟩ := edge.2.2.1
  obtain ⟨refR, right1, right2⟩ := edge.2.2.2
  let b := refL * refR⁻¹
  have c1 : b.val y.2.2 = x.2.1 := by
    change refL.val (refR.val.symm y.2.2) = x.2.1
    rw [← right1, Equiv.symm_apply_apply, left1]
  have c2 : b.val x.2.2 = y.2.1 := by
    change refL.val (refR.val.symm x.2.2) = y.2.1
    rw [← right2, Equiv.symm_apply_apply, left2]
  let f := (twistedSwap a).prodCongr (twistedSwap b.val)
  have representation : f = coordinateMap a a⁻¹ b b⁻¹ * swapBoth X := Equiv.ext fun _ => rfl
  have respects : Respects A u v f := by
    rw [representation]
    exact (coordinateMap_respects A u v a a⁻¹ b b⁻¹ (le_closure _ inA)
      (le_closure _ ((EIGWreath.group A).inv_mem inA))).mul (swapBoth_respects A u v)
  have square : f * f = 1 := by
    apply Equiv.ext
    intro site
    exact Prod.ext ((twistedSwap a).left_inv site.1) ((twistedSwap b.val).left_inv site.2)
  obtain ⟨base, baseBack⟩ := twistedSwap_exchanges a (a := x.1) (b := y.1) b1 b2
  obtain ⟨ref, refBack⟩ := twistedSwap_exchanges b.val (a := x.2) (b := y.2) c1 c2
  exact ⟨f, respects, power_of_square square m, Prod.ext base ref, Prod.ext baseBack refBack⟩

private def blockActions (X : Type) : (Bool → Equiv.Perm X) →* Equiv.Perm (Side X) where
  toFun actions := EIGWreath.blockMap 1 actions
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

private theorem designated_pair_witness {X : Type} [Nonempty X] (A : Subgroup (Equiv.Perm X))
    (u v : X) (m : ℕ) (g : Equiv.Perm X) (inG : g ∈ closure A)
    (power : g ^ m = 1) (sends : g u = v) (returns : g v = u) (x y : Side X)
    (edge : designatedPair A u v x y) :
    ∃ f : closure (EIGWreath.group A), f ^ m = 1 ∧ f.val x = y ∧ f.val y = x := by
  let actions (s : Bool) : Equiv.Perm X := if s then 1 else g
  let lifted := blockActions X actions
  have membership : lifted ∈ closure (EIGWreath.group A) := by
    rw [EIGWreath.closure_group_eq]
    apply EIGWreath.blockMap_mem
    intro s
    cases s
    · exact inG
    · exact (closure A).one_mem
  have liftPow : lifted ^ m = 1 := by
    change (blockActions X actions) ^ m = 1
    have powers : actions ^ m = 1 := by
      funext s
      change (actions s) ^ m = 1
      cases s
      · exact power
      · exact one_pow _
    rw [← map_pow, powers, map_one]
  have liftForward : lifted (u, false) = (v, false) := Prod.ext sends rfl
  have liftBack : lifted (v, false) = (u, false) := Prod.ext returns rfl
  have orbit_has_exchange (a b : Side X) (orbit : pairOrbit (EIGWreath.group A) ((u, false), (v, false)) (a, b)) :
      ∃ f : closure (EIGWreath.group A), f ^ m = 1 ∧ f.val a = b ∧ f.val b = a := by
    obtain ⟨h, inH, hA, hB⟩ := orbit
    change h (u, false) = a at hA
    change h (v, false) = b at hB
    let f := h * lifted * h⁻¹
    have hClosed := le_closure (EIGWreath.group A) inH
    have mem := (closure (EIGWreath.group A)).mul_mem
      ((closure (EIGWreath.group A)).mul_mem hClosed membership)
      ((closure (EIGWreath.group A)).inv_mem hClosed)
    have fPow : f ^ m = 1 := by
      change (MulAut.conj h lifted) ^ m = 1
      rw [← map_pow, liftPow, map_one]
    refine ⟨⟨f, mem⟩, Subtype.ext fPow, ?_, ?_⟩
    · change h (lifted (h.symm a)) = b
      rw [← hA, Equiv.symm_apply_apply, liftForward, hB]
    · change h (lifted (h.symm b)) = a
      rw [← hB, Equiv.symm_apply_apply, liftBack, hA]
  rcases edge with forward | backward
  · exact orbit_has_exchange x y forward
  · obtain ⟨f, pow, send, back⟩ := orbit_has_exchange y x backward
    exact ⟨f, pow, back, send⟩

theorem every_colored_edge_exchange {X : Type} [Nonempty X] (A : Subgroup (Equiv.Perm X))
    (u v : X) (transitive : ∀ x y : X, ∃ f ∈ A, f x = y) (m : ℕ)
    (pinned : ∃ g ∈ closure A, g ^ (2 * m) = 1 ∧ g u = v ∧ g v = u)
    (x y : Vertex X) (edge : (graph A u v).Adj x y) : ColoredExchange A u v (2 * m) x y := by
  rcases edge with base | ref | ⟨r, _, orbitalEdge⟩ | desig
  · exact reverse_base_geometry A u v transitive m x y base
  · exact reverse_ref_geometry A u v m x y ref
  · rcases orbitalEdge with forward | backward
    · exact reverse_ordered_pattern A u v m x y r forward
    · obtain ⟨f, respect, pow, fwd, back⟩ := reverse_ordered_pattern A u v m y x r backward
      exact ⟨f, respect, pow, back, fwd⟩
  · obtain ⟨g, member, pow, fwd, back⟩ := pinned
    obtain ⟨a, b, pa, pb, first, firstBack⟩ :=
      paired_exchange (fun (f : closure (EIGWreath.group A)) p => f.val p) (fun _ => rfl)
        (2 * m) (designated_pair_witness A u v (2 * m) g member pow fwd back) x.1 y.1 desig.1
    obtain ⟨p, q, pp, pq, second, secondBack⟩ :=
      paired_exchange (fun (f : GraphAut EIGReference.graph) p => f.val p) (fun _ => rfl)
        (2 * m) (ref_geometry_witness m) x.2 y.2 desig.2
    exact combine A u v (2 * m) x y a b p q pa pb pp pq first firstBack second secondBack

theorem colored_eig_iff {X : Type} [Nonempty X] (A : Subgroup (Equiv.Perm X)) (u v : X)
    (large : 3 ≤ Nat.card X) (distinct : u ≠ v) (transitive : ∀ x y : X, ∃ f ∈ A, f x = y) :
    (∀ x y, (graph A u v).Adj x y → ColoredExchange A u v 2 x y) ↔
      ∃ g ∈ closure A, g * g = 1 ∧ g u = v ∧ g v = u := by
  constructor
  · intro all
    obtain ⟨f, respects, square, forward, backward⟩ :=
      all _ _ (pinned_adjacent A u v)
    exact recover_transporter large distinct transitive f respects (by simpa only [pow_two] using square)
      forward backward
  · rintro ⟨g, member, square, forward, backward⟩ x y edge
    exact every_colored_edge_exchange A u v transitive 1
      ⟨g, member, power_of_square square 1, forward, backward⟩ x y edge

end RSGPaper.EIGTransporterGraph

end

-- From Work_EIGColorLift
section

set_option autoImplicit false

namespace RSGPaper.EIGColorLift

open RSGRecognition

structure Palette (V : Type) (s : ℕ) where
  color : V → V → Option (Fin s)
  symm : ∀ a b, color a b = color b a
  loopless : ∀ a, color a a = none

def baseGraph {V : Type} {s : ℕ} (palette : Palette V s) : SimpleGraph V where
  Adj a b := ∃ c, palette.color a b = some c
  symm := ⟨by
    rintro a b ⟨c, edge⟩
    exact ⟨c, (palette.symm b a).trans edge⟩⟩
  loopless := ⟨by
    rintro a ⟨c, edge⟩
    rw [palette.loopless a] at edge
    cases edge⟩

def Band (q c : ℕ) (difference : ZMod q) : Prop :=
  ∃ i : Fin (2 * c + 1), (i.val : ZMod q) - (c : ZMod q) = difference

theorem band_zero (q c : ℕ) : Band q c 0 :=
  ⟨⟨c, by omega⟩, sub_self _⟩

theorem band_neg {q c : ℕ} {difference : ZMod q} (seen : Band q c difference) :
    Band q c (-difference) := by
  obtain ⟨i, equation⟩ := seen
  have hi : i.val ≤ 2 * c := by have := i.isLt; omega
  refine ⟨⟨2 * c - i.val, by omega⟩, ?_⟩
  change ((2 * c - i.val : ℕ) : ZMod q) - (c : ZMod q) = -difference
  rw [Nat.cast_sub hi, ← equation]
  push_cast
  ring

theorem band_mono {q a b : ℕ} (radius : a ≤ b) {difference : ZMod q} (seen : Band q a difference) :
    Band q b difference := by
  obtain ⟨i, equation⟩ := seen
  refine ⟨⟨i.val + (b - a), by have := i.isLt; omega⟩, ?_⟩
  change ((i.val + (b - a) : ℕ) : ZMod q) - (b : ZMod q) = difference
  rw [Nat.cast_add, Nat.cast_sub radius, ← equation]
  ring

abbrev Vertex (V : Type) (q : ℕ) := V × ZMod q

def adjacency {V : Type} {s q : ℕ} (palette : Palette V s) (x y : Vertex V q) : Prop :=
  (x.1 = y.1 ∧ x.2 ≠ y.2) ∨
    ∃ c, palette.color x.1 y.1 = some c ∧ Band q (c.val + 1) (y.2 - x.2)

/-- Replace each vertex by a clique of cyclic labels and each colored edge by a band of label pairs. -/
def graph {V : Type} {s : ℕ} (palette : Palette V s) (q : ℕ) : SimpleGraph (Vertex V q) where
  Adj := adjacency palette
  symm := ⟨by
    intro a b edge
    rcases edge with ⟨same, diff⟩ | ⟨c, color, band⟩
    · exact Or.inl ⟨same.symm, Ne.symm diff⟩
    · exact Or.inr ⟨c, (palette.symm b.1 a.1).trans color, by simpa only [neg_sub] using band_neg band⟩⟩
  loopless := ⟨by
    rintro a (⟨_, different⟩ | ⟨_, color, _⟩)
    · exact different rfl
    · rw [palette.loopless] at color
      cases color⟩

theorem connected {V : Type} {s q : ℕ} {palette : Palette V s} (h : (baseGraph palette).Connected) :
    (graph palette q).Connected := by
  let embed : baseGraph palette →g graph palette q :=
    ⟨fun u => (u, 0), by
      rintro a b ⟨c, color⟩
      exact Or.inr ⟨c, color, by simpa only [sub_self] using band_zero q (c.val + 1)⟩⟩
  obtain ⟨root⟩ := h.nonempty
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨embed root, ?_⟩
  rintro ⟨u, label⟩
  have path : (graph palette q).Reachable (embed root) (u, 0) := (h root u).map embed
  by_cases same : label = 0
  · simpa only [same] using path
  · have edge : (graph palette q).Adj (u, 0) (u, label) := Or.inl ⟨rfl, Ne.symm same⟩
    exact path.trans edge.reachable

def translate {q : ℕ} (k : ZMod q) : Equiv.Perm (ZMod q) where
  toFun x := x + k
  invFun x := x - k
  left_inv x := by simp
  right_inv x := by simp

def reflect {q : ℕ} (k : ZMod q) : Equiv.Perm (ZMod q) where
  toFun x := k - x
  invFun x := k - x
  left_inv x := by ring
  right_inv x := by ring

theorem reflect_square {q : ℕ} (k : ZMod q) : reflect k * reflect k = 1 :=
  Equiv.ext fun x => (reflect k).left_inv x

theorem translate_preserves_band {q : ℕ} (k : ZMod q) (c : ℕ) (i j : ZMod q) :
    Band q c (translate k j - translate k i) ↔ Band q c (j - i) := by
  change Band q c (j + k - (i + k)) ↔ Band q c (j - i)
  rw [show j + k - (i + k) = j - i by ring]

theorem reflect_preserves_band {q : ℕ} (k : ZMod q) (c : ℕ) (i j : ZMod q) :
    Band q c (reflect k j - reflect k i) ↔ Band q c (j - i) := by
  change Band q c (k - j - (k - i)) ↔ Band q c (j - i)
  rw [show k - j - (k - i) = -(j - i) by ring]
  exact ⟨fun h => by simpa only [neg_neg] using band_neg h, band_neg⟩

def lift {V : Type} {s q : ℕ} {palette : Palette V s}
    (base : Equiv.Perm V) (label : Equiv.Perm (ZMod q))
    (keepsColor : ∀ u v, palette.color (base u) (base v) = palette.color u v)
    (keepsBand : ∀ c i j, Band q c (label j - label i) ↔ Band q c (j - i)) :
    GraphAut (graph palette q) := by
  refine ⟨base.prodCongr label, fun x y => ?_⟩
  change ((base x.1 = base y.1 ∧ label x.2 ≠ label y.2) ∨
    ∃ c, palette.color (base x.1) (base y.1) = some c ∧ Band q (c.val + 1) (label y.2 - label x.2)) ↔
      ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ ∃ c, palette.color x.1 y.1 = some c ∧ Band q (c.val + 1) (y.2 - x.2))
  simp only [base.injective.eq_iff, ne_eq, label.injective.eq_iff, keepsColor x.1 y.1, keepsBand]

@[simp] theorem lift_apply {V : Type} {s q : ℕ} {palette : Palette V s}
    (base : Equiv.Perm V) (label : Equiv.Perm (ZMod q))
    (keepsColor : ∀ u v, palette.color (base u) (base v) = palette.color u v)
    (keepsBand : ∀ c i j, Band q c (label j - label i) ↔ Band q c (j - i)) (x : Vertex V q) :
    (lift base label keepsColor keepsBand).val x = (base x.1, label x.2) := rfl

theorem vertexTransitive {V : Type} {s q : ℕ} {palette : Palette V s}
    (base : ∀ x y : V, ∃ f : Equiv.Perm V, (∀ u v, palette.color (f u) (f v) = palette.color u v) ∧ f x = y) :
    IsVertexTransitive (graph palette q) := by
  intro x y
  obtain ⟨f, color, sends⟩ := base x.1 y.1
  let shift := y.2 - x.2
  refine ⟨lift f (translate shift) color (translate_preserves_band shift), Prod.ext sends ?_⟩
  change x.2 + (y.2 - x.2) = y.2
  ring

end RSGPaper.EIGColorLift

end

-- From Work_EIGPalette
section

set_option autoImplicit false

namespace RSGPaper.EIGColorLift

private noncomputable def pick {V C : Type} {s : ℕ} (index : C ↪ Fin s) (R : C → V → V → Prop)
    (x y : V) : Option (Fin s) := by
  classical
  exact if h : ∃ c, R c x y then some (index (Classical.choose h)) else none

private theorem pick_eq_some {V C : Type} {s : ℕ} (index : C ↪ Fin s) {R : C → V → V → Prop}
    (unique : ∀ x y c d, R c x y → R d x y → c = d) (c : C) (x y : V) :
    pick index R x y = some (index c) ↔ R c x y := by
  unfold pick
  split
  · rename_i has
    constructor
    · intro equals
      have e : Classical.choose has = c := index.injective (Option.some.inj equals)
      exact e ▸ Classical.choose_spec has
    · intro yes
      have e := unique x y (Classical.choose has) c (Classical.choose_spec has) yes
      rw [e]
  · rename_i absent
    constructor
    · intro impossible
      cases impossible
    · intro yes
      exact (absent ⟨c, yes⟩).elim

private theorem pick_preserves {V C : Type} {s : ℕ} (index : C ↪ Fin s) {R : C → V → V → Prop}
    (unique : ∀ x y c d, R c x y → R d x y → c = d) {x y u v : V}
    (same : ∀ c, R c x y ↔ R c u v) : pick index R x y = pick index R u v := by
  classical
  by_cases existsColor : ∃ c, R c x y
  · obtain ⟨c, selected⟩ := existsColor
    rw [(pick_eq_some index unique c x y).mpr selected, (pick_eq_some index unique c u v).mpr ((same c).mp selected)]
  · have absent : ¬ ∃ c, R c u v := fun ⟨c, h⟩ => existsColor ⟨c, (same c).mpr h⟩
    simp [pick, existsColor, absent]

/-- Number pairwise disjoint symmetric relations to obtain an edge palette. -/
noncomputable def paletteOfRelations {V C : Type} {s : ℕ} (index : C ↪ Fin s) (R : C → V → V → Prop)
    (symmetric : ∀ c x y, R c x y ↔ R c y x) (loopless : ∀ c x, ¬ R c x x)
    (unique : ∀ x y c d, R c x y → R d x y → c = d) : Palette V s where
  color := pick index R
  symm := fun x y => pick_preserves index unique (fun c => symmetric c x y)
  loopless := by
    intro x
    have h : ¬ ∃ c, R c x x := fun ⟨c, edge⟩ => loopless c x edge
    simp [pick, h]

section Properties

variable {V C : Type} {s : ℕ} (index : C ↪ Fin s) {R : C → V → V → Prop}
  (symmetric : ∀ c x y, R c x y ↔ R c y x) (loopless : ∀ c x, ¬ R c x x)
  (unique : ∀ x y c d, R c x y → R d x y → c = d)

theorem paletteOfRelations_color (x y : V) (c : C) :
    (paletteOfRelations index R symmetric loopless unique).color x y = some (index c) ↔ R c x y :=
  pick_eq_some index unique c x y

theorem paletteOfRelations_adj (x y : V) :
    (baseGraph (paletteOfRelations index R symmetric loopless unique)).Adj x y ↔ ∃ c, R c x y := by
  classical
  constructor
  · rintro ⟨n, edge⟩
    by_contra h
    change pick index R x y = some n at edge
    simp [pick, h] at edge
  · rintro ⟨c, edge⟩
    exact ⟨index c, (paletteOfRelations_color index symmetric loopless unique x y c).mpr edge⟩

theorem paletteOfRelations_preserve (f : Equiv.Perm V) :
    (∀ x y, (paletteOfRelations index R symmetric loopless unique).color (f x) (f y) =
      (paletteOfRelations index R symmetric loopless unique).color x y) ↔
    ∀ c x y, R c (f x) (f y) ↔ R c x y := by
  constructor
  · intro preserve c x y
    rw [← paletteOfRelations_color index symmetric loopless unique (f x) (f y) c,
      ← paletteOfRelations_color index symmetric loopless unique x y c, preserve x y]
  · intro preserve x y
    exact pick_preserves index unique (fun c => preserve c x y)

end Properties

end RSGPaper.EIGColorLift

end

-- From Work_EIGTransporterColors
section

set_option autoImplicit false

namespace RSGPaper.EIGTransporterGraph

open RSGRecognition SimpleGraph RSGPaper.EIGOrderedClosure

abbrev Offdiag (X : Type) := {r : Side X × Side X // r.1 ≠ r.2}

def orbitalSetoid {X : Type} (A : Subgroup (Equiv.Perm X)) : Setoid (Offdiag X) where
  r a b := pairOrbit (EIGWreath.group A) a.val b.val
  iseqv :=
    ⟨fun a => pairOrbit_refl _ a.val, fun h => pairOrbit_symm h, fun h g => pairOrbit_trans h g⟩

abbrev Orbit {X : Type} (A : Subgroup (Equiv.Perm X)) := Quotient (orbitalSetoid A)

inductive Color {X : Type} (A : Subgroup (Equiv.Perm X)) where
  | base
  | reference
  | designated
  | orbit (r : Orbit A)

private theorem orbital_invariant {X : Type} {A : Subgroup (Equiv.Perm X)} {a b : Side X × Side X}
    (same : pairOrbit (EIGWreath.group A) a b) (x y : Vertex X) :
    orbital A a x y ↔ orbital A b x y := by
  have samePairs (p : Side X × Side X) : pairOrbit (EIGWreath.group A) a p ↔
      pairOrbit (EIGWreath.group A) b p :=
    ⟨fun h => pairOrbit_trans (pairOrbit_symm same) h, fun h => pairOrbit_trans same h⟩
  simp only [orbital, orderedPattern, samePairs]

def orbitalColor {X : Type} (A : Subgroup (Equiv.Perm X)) (r : Orbit A) (x y : Vertex X) : Prop :=
  Quotient.liftOn r (fun a => orbital A a.val x y) (fun _ _ same => propext (orbital_invariant same x y))

def hasColor {X : Type} {A : Subgroup (Equiv.Perm X)} (u v : X) (c : Color A) (x y : Vertex X) : Prop :=
  match c with
  | .base => baseGeometry x y
  | .reference => referenceGeometry x y
  | .designated => designated A u v x y
  | .orbit r => orbitalColor A r x y

theorem matches_symm {X : Type} {A : Subgroup (Equiv.Perm X)} (u v : X) (c : Color A) (x y : Vertex X) :
    hasColor u v c x y ↔ hasColor u v c y x := by
  have baseFlip (p q : Vertex X) (h : baseGeometry p q) : baseGeometry q p := ⟨h.1.symm, h.2.symm⟩
  have refFlip (p q : Vertex X) (h : referenceGeometry p q) : referenceGeometry q p := ⟨h.1.symm, h.2.symm⟩
  have desigFlip (p q : Vertex X) (h : designated A u v p q) : designated A u v q p :=
    ⟨movesOne_symm (fun _ _ h => designatedPair_symm h) h.1, movesOne_symm (fun _ _ h => h.symm) h.2⟩
  cases c with
  | base => exact ⟨baseFlip x y, baseFlip y x⟩
  | reference => exact ⟨refFlip x y, refFlip y x⟩
  | designated => exact ⟨desigFlip x y, desigFlip y x⟩
  | orbit r =>
    refine Quotient.inductionOn r fun a => ?_
    exact or_comm

theorem exists_matches_iff_adj {X : Type} (A : Subgroup (Equiv.Perm X)) (u v : X) (x y : Vertex X) :
    (∃ c : Color A, hasColor u v c x y) ↔ (graph A u v).Adj x y := by
  constructor
  · rintro ⟨c, edge⟩
    cases c with
    | base => exact Or.inl edge
    | reference => exact Or.inr (Or.inl edge)
    | designated => exact Or.inr (Or.inr (Or.inr edge))
    | orbit r =>
      revert edge
      refine Quotient.inductionOn r fun a edge => ?_
      exact Or.inr (Or.inr (Or.inl ⟨a.val, a.property, edge⟩))
  · rintro (base | ref | ⟨r, different, orbit⟩ | desig)
    · exact ⟨.base, base⟩
    · exact ⟨.reference, ref⟩
    · exact ⟨.orbit (Quotient.mk _ ⟨r, different⟩), orbit⟩
    · exact ⟨.designated, desig⟩

theorem matches_loopless {X : Type} {A : Subgroup (Equiv.Perm X)} (u v : X) (c : Color A) (x : Vertex X) :
    ¬ hasColor u v c x x :=
  fun h => (graph A u v).irrefl ((exists_matches_iff_adj A u v x x).mp ⟨c, h⟩)

private theorem orbital_id_equal {X : Type} {A : Subgroup (Equiv.Perm X)} {r s : Orbit A}
    (x y : Vertex X) (h : orbitalColor A r x y) (k : orbitalColor A s x y) : r = s := by
  revert h k
  refine Quotient.inductionOn₂ r s fun a b h k => ?_
  change orbital A a.val x y at h
  change orbital A b.val x y at k
  apply Quotient.sound
  rcases h with first | first <;> rcases k with second | second
  · exact pairOrbit_trans first.1 (pairOrbit_symm second.1)
  · exact (EIGReference.orientation_asymmetric first.2.2.1 second.2.2.1).elim
  · exact (EIGReference.orientation_asymmetric first.2.2.1 second.2.2.1).elim
  · exact pairOrbit_trans first.1 (pairOrbit_symm second.1)

private def shape {X : Type} {A : Subgroup (Equiv.Perm X)} (c : Color A) (x y : Vertex X) : Prop :=
  match c with
  | .base => x.1 ≠ y.1 ∧ x.2 = y.2
  | .reference => x.1 = y.1 ∧ x.2 ≠ y.2
  | .designated => x.1 ≠ y.1 ∧ x.2 ≠ y.2 ∧ (x.1.1 = y.1.1 ∨ x.1.2 = y.1.2)
  | .orbit _ => x.1 ≠ y.1 ∧ x.2 ≠ y.2 ∧ x.1.1 ≠ y.1.1 ∧ x.1.2 ≠ y.1.2

private theorem matches_shape {X : Type} {A : Subgroup (Equiv.Perm X)} {u v : X} (distinct : u ≠ v)
    (c : Color A) (x y : Vertex X) (h : hasColor u v c x y) : shape c x y := by
  cases c with
  | base => exact ⟨(EIGCartesian.double □ EIGCartesian.double).ne_of_adj h.1, h.2⟩
  | reference => exact ⟨h.2, (EIGReference.graph □ EIGReference.graph).ne_of_adj h.1⟩
  | designated =>
    have base := movesOne_ne (fun _ _ edge => designatedPair_ne distinct edge) h.1
    have ref := movesOne_ne (fun _ _ edge => EIGReference.graph.ne_of_adj edge) h.2
    exact ⟨base, ref, h.1.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)⟩
  | orbit r =>
    revert h
    refine Quotient.inductionOn r fun a h => ?_
    change orbital A a.val x y at h
    have coordinates : x.1.1 ≠ y.1.1 ∧ x.1.2 ≠ y.1.2 ∧ x.2.1 ≠ y.2.1 := by
      rcases h with forward | backward
      · exact ⟨pairOrbit_distinct forward.1 a.property, Ne.symm (pairOrbit_distinct forward.2.1 a.property),
          orientation_ne forward.2.2.1⟩
      · exact ⟨Ne.symm (pairOrbit_distinct backward.1 a.property), pairOrbit_distinct backward.2.1 a.property,
          Ne.symm (orientation_ne backward.2.2.1)⟩
    exact ⟨fun e => coordinates.1 (congrArg Prod.fst e), fun e => coordinates.2.2 (congrArg Prod.fst e),
      coordinates.1, coordinates.2.1⟩

theorem matches_unique {X : Type} {A : Subgroup (Equiv.Perm X)} {u v : X} (distinct : u ≠ v)
    (x y : Vertex X) (c d : Color A) (first : hasColor u v c x y) (second : hasColor u v d x y) : c = d := by
  have left := matches_shape distinct c x y first
  have right := matches_shape distinct d x y second
  cases c <;> cases d
  all_goals try rfl
  all_goals simp only [shape] at left right
  all_goals try (exfalso; tauto)
  exact congrArg Color.orbit (orbital_id_equal x y first second)

theorem respects_iff_matches {X : Type} {A : Subgroup (Equiv.Perm X)} (u v : X) (f : Equiv.Perm (Vertex X)) :
    Respects A u v f ↔ ∀ c : Color A, ∀ x y, hasColor u v c (f x) (f y) ↔ hasColor u v c x y := by
  constructor
  · intro respects c x y
    cases c with
    | base => exact respects.base x y
    | reference => exact respects.reference x y
    | designated => exact respects.designated x y
    | orbit r =>
      refine Quotient.inductionOn r (fun a => ?_)
      exact respects.orbits a.val a.property x y
  · intro matchesAll
    exact ⟨matchesAll .base, matchesAll .reference,
      fun r distinct => matchesAll (.orbit (Quotient.mk _ ⟨r, distinct⟩)), matchesAll .designated⟩

end RSGPaper.EIGTransporterGraph

end

-- From Work_EIGColorLiftProjection
section

set_option autoImplicit false

namespace RSGPaper.EIGColorLift

open RSGRecognition

/-- A clique on all cyclic labels must stay within one fiber. Across fibers its vertices
inject into the original vertex set times the widest band. -/
theorem clique_roots_equal {V : Type} [Finite V] {s q : ℕ} [NeZero q] {palette : Palette V s}
    (large : Nat.card V * (2 * s + 1) < q) (vertices : ZMod q → Vertex V q)
    (injective : Function.Injective vertices)
    (clique : ∀ i j, i ≠ j → (graph palette q).Adj (vertices i) (vertices j)) :
    ∀ i j, (vertices i).1 = (vertices j).1 := by
  classical
  intro i j
  by_contra different
  let outside (v : V) := if (vertices i).1 = v then j else i
  have differentRoot (v : V) : (vertices (outside v)).1 ≠ v := by
    by_cases same : (vertices i).1 = v
    · rw [show outside v = j by simp [outside, same], ← same]
      exact Ne.symm different
    · simpa [outside, same] using same
  have band (k : ZMod q) :
      Band q s ((vertices k).2 - (vertices (outside (vertices k).1)).2) := by
    have other := differentRoot (vertices k).1
    have unequal : outside (vertices k).1 ≠ k := fun equal => other (congrArg (fun t => (vertices t).1) equal)
    rcases clique _ _ unequal with same | ⟨color, _, band⟩
    · exact (other same.1).elim
    · exact band_mono (by have := color.isLt; omega) band
  let index (k : ZMod q) := Classical.choose (band k)
  have indexEq (k : ZMod q) :
      ((index k).val : ZMod q) - (s : ZMod q) =
        (vertices k).2 - (vertices (outside (vertices k).1)).2 := Classical.choose_spec (band k)
  let encode (k : ZMod q) : V × Fin (2 * s + 1) := ((vertices k).1, index k)
  have codes : Function.Injective encode := by
    intro a b same
    change ((vertices a).1, index a) = ((vertices b).1, index b) at same
    have root : (vertices a).1 = (vertices b).1 := congrArg (fun p : V × Fin (2 * s + 1) => p.1) same
    have entry : index a = index b := congrArg (fun p : V × Fin (2 * s + 1) => p.2) same
    have first := indexEq a
    have second := indexEq b
    rw [← root, ← entry] at second
    have labels : (vertices a).2 = (vertices b).2 := sub_left_inj.mp (first.symm.trans second)
    exact injective (Prod.ext root labels)
  have bound := Nat.card_le_card_of_injective encode codes
  have order : Nat.card (ZMod q) = q := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [order, Nat.card_prod, Nat.card_fin] at bound
  exact (not_le_of_gt large) bound

theorem maps_fiber {V : Type} [Finite V] {s q : ℕ} [NeZero q] {palette : Palette V s}
    (large : Nat.card V * (2 * s + 1) < q) (f : GraphAut (graph palette q))
    (v : V) (i j : ZMod q) : (f.val (v, i)).1 = (f.val (v, j)).1 := by
  let vertices : ZMod q → Vertex V q := fun a => f.val (v, a)
  have injective : Function.Injective vertices := fun _ _ h =>
    congrArg Prod.snd (f.val.injective h)
  have clique (a b : ZMod q) (different : a ≠ b) : (graph palette q).Adj (vertices a) (vertices b) :=
    (f.property _ _).mpr (Or.inl ⟨rfl, different⟩)
  exact clique_roots_equal large vertices injective clique i j

section Projection

variable {V : Type} [Finite V] {s q : ℕ} [NeZero q] {palette : Palette V s}
variable (large : Nat.card V * (2 * s + 1) < q)

private def projected (f : GraphAut (graph palette q)) (v : V) : V := (f.val (v, 0)).1

include large

private theorem projected_apply (f : GraphAut (graph palette q)) (x : Vertex V q) :
    (f.val x).1 = projected f x.1 :=
  maps_fiber large f x.1 x.2 0

private theorem projected_left_inv (f : GraphAut (graph palette q)) :
    Function.LeftInverse (projected (f⁻¹)) (projected f) := by
  intro v
  have mapped := projected_apply large (f⁻¹) (f.val (v, 0))
  change (f.val.symm (f.val (v, 0))).1 = projected (f⁻¹) (projected f v) at mapped
  rw [Equiv.symm_apply_apply] at mapped
  exact mapped.symm

private theorem projected_right_inv (f : GraphAut (graph palette q)) :
    Function.RightInverse (projected (f⁻¹)) (projected f) := by
  intro v
  have mapped := projected_left_inv large (f⁻¹) v
  rwa [inv_inv] at mapped

/-- Every automorphism of the lifted graph permutes its fibers. -/
def project : GraphAut (graph palette q) →* Equiv.Perm V where
  toFun f := ⟨projected f, projected (f⁻¹), projected_left_inv large f, projected_right_inv large f⟩
  map_one' := Equiv.ext fun _ => rfl
  map_mul' f g := by
    apply Equiv.ext
    intro v
    change (f.val (g.val (v, 0))).1 = projected f (projected g v)
    exact projected_apply large f (g.val (v, 0))

theorem project_apply (f : GraphAut (graph palette q)) (x : Vertex V q) :
    project large f x.1 = (f.val x).1 :=
  (projected_apply large f x).symm

private def labelAction (f : GraphAut (graph palette q)) (v : V) : Equiv.Perm (ZMod q) where
  toFun i := (f.val (v, i)).2
  invFun i := (f.val.symm (project large f v, i)).2
  left_inv i := by
    have equal : (project large f v, (f.val (v, i)).2) = f.val (v, i) :=
      Prod.ext (project_apply large f (v, i)) rfl
    change (f.val.symm (project large f v, (f.val (v, i)).2)).2 = i
    rw [equal, Equiv.symm_apply_apply]
  right_inv i := by
    let prev := f.val.symm (project large f v, i)
    have mapped := project_apply large (f⁻¹) (project large f v, i)
    have loc : prev.1 = v := mapped.symm.trans (projected_left_inv large f v)
    have equal : (v, prev.2) = prev := Prod.ext loc.symm rfl
    change (f.val (v, prev.2)).2 = i
    rw [equal]
    exact congrArg Prod.snd (f.val.apply_symm_apply (project large f v, i))

theorem fiber_action (f : GraphAut (graph palette q)) (v : V) :
    ∃ g : Equiv.Perm (ZMod q), ∀ i, f.val (v, i) = (project large f v, g i) :=
  ⟨labelAction large f v, fun i => Prod.ext (project_apply large f (v, i)).symm rfl⟩

end Projection

end RSGPaper.EIGColorLift

end

-- From Work_EIGColorLiftWitness
section

set_option autoImplicit false

namespace RSGPaper.EIGColorLift

open RSGRecognition

def bandSize {s : ℕ} (o : Option (Fin s)) : ℕ :=
  match o with
  | none => 0
  | some c => 2 * (c.val + 1) + 1

theorem bandSize_injective {s : ℕ} : Function.Injective (bandSize (s := s)) := by
  intro a b equal
  rcases a with (_ | a) <;> rcases b with (_ | b)
  · rfl
  · simp [bandSize] at equal
  · simp [bandSize] at equal
  · apply congrArg Option.some
    apply Fin.ext
    simp only [bandSize] at equal
    omega

private abbrev NeighborLabels {V : Type} {s q : ℕ} (palette : Palette V s) (u v : V) (i : ZMod q) :=
  {j : ZMod q // (graph palette q).Adj (u, i) (v, j)}

private theorem neighborLabels_card {V : Type} {s q : ℕ} [NeZero q] {palette : Palette V s}
    (large : 2 * s + 1 ≤ q) {u v : V} (different : u ≠ v) (i : ZMod q) :
    Nat.card (NeighborLabels palette u v i) = bandSize (palette.color u v) := by
  cases colorCase : palette.color u v with
  | none =>
    have empty : IsEmpty (NeighborLabels palette u v i) := by
      refine ⟨fun j => ?_⟩
      rcases j.property with h | ⟨c, edge, _⟩
      · exact different h.1
      · change palette.color u v = some c at edge
        rw [colorCase] at edge
        cases edge
    exact Nat.card_eq_zero.mpr (Or.inl empty)
  | some c =>
    let r := c.val + 1
    have radius : 2 * r + 1 ≤ q := by
      have h := c.isLt
      dsimp [r]
      omega
    let label (j : Fin (2 * r + 1)) : NeighborLabels palette u v i :=
      ⟨i + (j.val : ZMod q) - (r : ZMod q),
        Or.inr ⟨c, colorCase, j, by ring⟩⟩
    have injective : Function.Injective label := by
      intro a b equal
      have h : i + (a.val : ZMod q) - (r : ZMod q) = i + (b.val : ZMod q) - (r : ZMod q) :=
        congrArg Subtype.val equal
      have casts : (a.val : ZMod q) = (b.val : ZMod q) := add_left_cancel (sub_left_inj.mp h)
      have values := congrArg ZMod.val casts
      rw [ZMod.val_natCast_of_lt (a.isLt.trans_le radius), ZMod.val_natCast_of_lt (b.isLt.trans_le radius)] at values
      exact Fin.ext values
    have surjective : Function.Surjective label := by
      intro j
      rcases j.property with same | ⟨color, edge, band⟩
      · exact (different same.1).elim
      · change palette.color u v = some color at edge
        have equal : color = c := Option.some.inj (edge.symm.trans colorCase)
        subst color
        obtain ⟨k, h⟩ := band
        refine ⟨k, Subtype.ext ?_⟩
        change i + (k.val : ZMod q) - (r : ZMod q) = j.val
        change (k.val : ZMod q) - (r : ZMod q) = j.val - i at h
        linear_combination h
    have count := Nat.card_congr (Equiv.ofBijective label ⟨injective, surjective⟩).symm
    rw [Nat.card_fin] at count
    exact count

/-- The number of neighbors in another fiber recovers the original edge color. -/
theorem project_keepsColor {V : Type} [Finite V] {s q : ℕ} [NeZero q] {palette : Palette V s}
    (large : Nat.card V * (2 * s + 1) < q) (f : GraphAut (graph palette q)) (u v : V) :
    palette.color (project large f u) (project large f v) = palette.color u v := by
  by_cases same : u = v
  · subst v
    simp only [palette.loopless]
  haveI : Nonempty V := ⟨u⟩
  have positive : 1 ≤ Nat.card V := Nat.card_pos
  have bound : 2 * s + 1 ≤ q := by
    have le := Nat.mul_le_mul_right (2 * s + 1) positive
    omega
  obtain ⟨g, atU⟩ := fiber_action large f u
  obtain ⟨h, atV⟩ := fiber_action large f v
  let moved := project large f
  have preserved (i : ZMod q) : (graph palette q).Adj (u, 0) (v, i) ↔
      (graph palette q).Adj (moved u, g 0) (moved v, h i) := by
    have edge := (f.property (u, 0) (v, i)).symm
    rw [atU, atV] at edge
    exact edge
  have sizes := Nat.card_congr (Equiv.subtypeEquiv h
    (p := fun i => (graph palette q).Adj (u, 0) (v, i))
    (q := fun i => (graph palette q).Adj (moved u, g 0) (moved v, i)) preserved)
  have colorSize := neighborLabels_card (palette := palette) bound same (0 : ZMod q)
  have imageSize := neighborLabels_card (palette := palette) bound (moved.injective.ne same) (g 0)
  change Nat.card (NeighborLabels palette u v 0) =
    Nat.card (NeighborLabels palette (moved u) (moved v) (g 0)) at sizes
  exact bandSize_injective (imageSize.symm.trans (sizes.symm.trans colorSize))

private def pairing (V W : Type) : Equiv.Perm V × Equiv.Perm W →* Equiv.Perm (V × W) where
  toFun p := p.1.prodCongr p.2
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

private theorem lift_power_of {V : Type} {s q : ℕ} {palette : Palette V s}
    (base : Equiv.Perm V) (label : Equiv.Perm (ZMod q))
    (colors : ∀ u v, palette.color (base u) (base v) = palette.color u v)
    (band : ∀ c i j, Band q c (label j - label i) ↔ Band q c (j - i))
    (m : ℕ) (basePower : base ^ m = 1) (labelPower : label ^ m = 1) :
    (lift base label colors band) ^ m = 1 := by
  apply Subtype.ext
  change pairing V (ZMod q) (base, label) ^ m = 1
  rw [← map_pow, show (base, label) ^ m = 1 from Prod.ext basePower labelPower, map_one]

def ColorExchanges {V : Type} {s : ℕ} (palette : Palette V s) (m : ℕ) : Prop :=
  ∀ u v, (baseGraph palette).Adj u v →
    ∃ f : Equiv.Perm V, (∀ x y, palette.color (f x) (f y) = palette.color x y) ∧
      f ^ m = 1 ∧ f u = v ∧ f v = u

def Exchanges {V : Type} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ u v, G.Adj u v → ∃ f : GraphAut G, f ^ m = 1 ∧ f.val u = v ∧ f.val v = u

theorem lift_exchanges {V : Type} {s q : ℕ} {palette : Palette V s} (m : ℕ)
    (source : ColorExchanges palette (2 * m)) : Exchanges (graph palette q) (2 * m) := by
  intro u v edge
  let k := u.2 + v.2
  have sends : reflect k u.2 = v.2 := by change u.2 + v.2 - u.2 = v.2; ring
  have returns : reflect k v.2 = u.2 := by change u.2 + v.2 - v.2 = u.2; ring
  have order : reflect k ^ (2 * m) = 1 := by rw [pow_mul, pow_two, reflect_square, one_pow]
  have withBase (f : Equiv.Perm V) (colors : ∀ x y, palette.color (f x) (f y) = palette.color x y)
      (power : f ^ (2 * m) = 1) (forward : f u.1 = v.1) (backward : f v.1 = u.1) :
      ∃ a : GraphAut (graph palette q), a ^ (2 * m) = 1 ∧ a.val u = v ∧ a.val v = u :=
    ⟨lift f (reflect k) colors (reflect_preserves_band k),
      lift_power_of f (reflect k) colors (reflect_preserves_band k) _ power order,
      Prod.ext forward sends, Prod.ext backward returns⟩
  rcases edge with ⟨same, _⟩ | ⟨c, color, _⟩
  · exact withBase 1 (fun _ _ => rfl) (one_pow _) same same.symm
  · obtain ⟨f, colors, power, forward, backward⟩ := source u.1 v.1 ⟨c, color⟩
    exact withBase f colors power forward backward

theorem project_exchanges {V : Type} [Finite V] {s q : ℕ} [NeZero q] {palette : Palette V s}
    (large : Nat.card V * (2 * s + 1) < q) (m : ℕ)
    (source : Exchanges (graph palette q) m) : ColorExchanges palette m := by
  intro u v edge
  obtain ⟨c, color⟩ := edge
  have lifted : (graph palette q).Adj (u, 0) (v, 0) :=
    Or.inr ⟨c, color, by simpa only [sub_self] using band_zero q (c.val + 1)⟩
  obtain ⟨f, power, forward, backward⟩ := source _ _ lifted
  refine ⟨project large f, project_keepsColor large f, ?_, ?_, ?_⟩
  · rw [← map_pow, power, map_one]
  · change project large f ((u, 0) : Vertex V q).1 = ((v, 0) : Vertex V q).1
    rw [project_apply, forward]
  · change project large f ((v, 0) : Vertex V q).1 = ((u, 0) : Vertex V q).1
    rw [project_apply, backward]

end RSGPaper.EIGColorLift

end

-- From Work_EIGBipartite
section

namespace RSGPaper.EIGBipartite
open RSGRecognition

theorem edge_exchange_iff {A : Type} (H : SimpleGraph A) :
    IsEIG H ↔ ∀ x y, H.Adj x y →
      ∃ f : GraphAut H, f * f = 1 ∧ f.val x = y ∧ f.val y = x := by
  constructor
  · intro eig x y edge
    obtain ⟨f, square, _, exchanges⟩ := eig ⟨s(x, y), edge⟩
    exact ⟨f, square, exchanges x y rfl⟩
  · intro exchanges a
    obtain ⟨x, y, rep⟩ : ∃ x y, a.val = s(x, y) :=
      a.val.inductionOn fun x y => ⟨x, y, rfl⟩
    have edge : H.Adj x y := by
      have h := a.property
      rwa [rep] at h
    obtain ⟨f, square, forward, backward⟩ := exchanges x y edge
    refine ⟨f, square, ?_, ?_⟩
    · intro identity
      have fixed := congrArg (fun g : GraphAut H => g.val x) identity
      exact (H.ne_of_adj edge) (fixed.symm.trans forward)
    · intro u v same
      rw [rep] at same
      rcases Sym2.eq_iff.mp same with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨forward, backward⟩
      · exact ⟨backward, forward⟩

end RSGPaper.EIGBipartite

end

-- From Work_EIGTransporterAssembly
section

set_option autoImplicit false

namespace RSGPaper.EIGTransporterGraph

open RSGRecognition RSGPaper.EIGOrderedClosure

noncomputable def palette {X : Type} {A : Subgroup (Equiv.Perm X)} {s : ℕ}
    (index : Color A ↪ Fin s) {u v : X} (distinct : u ≠ v) : EIGColorLift.Palette (Vertex X) s :=
  EIGColorLift.paletteOfRelations index (hasColor u v) (matches_symm u v) (matches_loopless u v)
    (matches_unique distinct)

theorem palette_baseGraph {X : Type} {A : Subgroup (Equiv.Perm X)} {s : ℕ}
    (index : Color A ↪ Fin s) {u v : X} (distinct : u ≠ v) :
    EIGColorLift.baseGraph (palette index distinct) = graph A u v := by
  ext x y
  exact (EIGColorLift.paletteOfRelations_adj index (matches_symm u v) (matches_loopless u v)
    (matches_unique distinct) x y).trans (exists_matches_iff_adj A u v x y)

theorem palette_colors_iff {X : Type} {A : Subgroup (Equiv.Perm X)} {s : ℕ}
    (index : Color A ↪ Fin s) {u v : X} (distinct : u ≠ v) (f : Equiv.Perm (Vertex X)) :
    (∀ x y, (palette index distinct).color (f x) (f y) = (palette index distinct).color x y) ↔ Respects A u v f :=
  (EIGColorLift.paletteOfRelations_preserve index (matches_symm u v) (matches_loopless u v)
    (matches_unique distinct) f).trans (respects_iff_matches u v f).symm

theorem palette_exchanges_iff {X : Type} {A : Subgroup (Equiv.Perm X)} {s : ℕ}
    (index : Color A ↪ Fin s) {u v : X} (distinct : u ≠ v) (m : ℕ) :
    EIGColorLift.ColorExchanges (palette index distinct) m ↔
      ∀ x y, (graph A u v).Adj x y → ColoredExchange A u v m x y := by
  unfold EIGColorLift.ColorExchanges
  rw [palette_baseGraph index distinct]
  constructor
  · intro all x y edge
    obtain ⟨f, colors, pow, forward, backward⟩ := all x y edge
    exact ⟨f, (palette_colors_iff index distinct f).mp colors, pow, forward, backward⟩
  · intro all x y edge
    obtain ⟨f, respects, pow, forward, backward⟩ := all x y edge
    exact ⟨f, (palette_colors_iff index distinct f).mpr respects, pow, forward, backward⟩

noncomputable def cliqueWidth (X : Type) (s : ℕ) : ℕ := 2 * (Nat.card (Vertex X) * (2 * s + 1)) + 1

private theorem cliqueWidth_large (X : Type) (s : ℕ) :
    Nat.card (Vertex X) * (2 * s + 1) < cliqueWidth X s := by
  unfold cliqueWidth
  omega

instance (X : Type) (s : ℕ) : NeZero (cliqueWidth X s) :=
  ⟨(Nat.zero_lt_of_lt (cliqueWidth_large X s)).ne'⟩

abbrev UncoloredVertex (X : Type) (s : ℕ) := EIGColorLift.Vertex (Vertex X) (cliqueWidth X s)

noncomputable def uncolored {X : Type} {A : Subgroup (Equiv.Perm X)} {s : ℕ}
    (index : Color A ↪ Fin s) {u v : X} (distinct : u ≠ v) : SimpleGraph (UncoloredVertex X s) :=
  EIGColorLift.graph (palette index distinct) (cliqueWidth X s)

theorem eig_iff_exchanges {X : Type} (G : SimpleGraph X) : IsEIG G ↔ EIGColorLift.Exchanges G 2 := by
  simpa only [EIGColorLift.Exchanges, pow_two] using EIGBipartite.edge_exchange_iff G

abbrev Pinned {X : Type} (A : Subgroup (Equiv.Perm X)) (u v : X) (m : ℕ) :=
  ∃ g ∈ closure A, g ^ m = 1 ∧ g u = v ∧ g v = u

theorem uncolored_spec {X : Type} [Finite X] [Nonempty X] {A : Subgroup (Equiv.Perm X)} {s : ℕ}
    (index : Color A ↪ Fin s) {u v : X} (distinct : u ≠ v) (large : 3 ≤ Nat.card X)
    (transitive : ∀ x y : X, ∃ g ∈ A, g x = y) :
    (uncolored index distinct).Connected ∧ IsVertexTransitive (uncolored index distinct) ∧
      (IsEIG (uncolored index distinct) ↔ Pinned A u v 2) ∧
      (Pinned A u v 4 → EIGColorLift.Exchanges (uncolored index distinct) 4) := by
  have baseConnected : (EIGColorLift.baseGraph (palette index distinct)).Connected :=
    (palette_baseGraph index distinct).symm ▸ connected A u v
  refine ⟨EIGColorLift.connected baseConnected, ?_, ?_, ?_⟩
  · apply EIGColorLift.vertexTransitive
    intro x y
    obtain ⟨f, respects, sends⟩ := colored_transitive A u v transitive x y
    exact ⟨f, (palette_colors_iff index distinct f).mpr respects, sends⟩
  · rw [eig_iff_exchanges]
    have liftEquivalence : EIGColorLift.Exchanges (uncolored index distinct) 2 ↔
        EIGColorLift.ColorExchanges (palette index distinct) 2 :=
      ⟨EIGColorLift.project_exchanges (cliqueWidth_large X s) 2, EIGColorLift.lift_exchanges 1⟩
    refine liftEquivalence.trans ((palette_exchanges_iff index distinct 2).trans ?_)
    simpa only [Pinned, pow_two] using colored_eig_iff A u v large distinct transitive
  · intro pinned
    exact EIGColorLift.lift_exchanges 2 ((palette_exchanges_iff index distinct 4).mpr
      (every_colored_edge_exchange A u v transitive 2 pinned))

abbrev OutputVertex (X : Type) (s : ℕ) :=
  EIGBipartite.Vertex (UncoloredVertex X s) (Nat.card (UncoloredVertex X s) + 1)

noncomputable def outputGraph {X : Type} {A : Subgroup (Equiv.Perm X)} {s : ℕ}
    (index : Color A ↪ Fin s) {u v : X} (distinct : u ≠ v) : SimpleGraph (OutputVertex X s) :=
  EIGBipartite.graph (uncolored index distinct) (Nat.card (UncoloredVertex X s) + 1)

/-- The graph part of the EIG reduction, including all promises in Theorem 4.2. -/
theorem output_spec {X : Type} [Finite X] [Nonempty X] {A : Subgroup (Equiv.Perm X)} {s : ℕ}
    (index : Color A ↪ Fin s) {u v : X} (distinct : u ≠ v) (large : 3 ≤ Nat.card X)
    (transitive : ∀ x y : X, ∃ g ∈ A, g x = y) :
    (outputGraph index distinct).Connected ∧ IsVertexTransitive (outputGraph index distinct) ∧
      (outputGraph index distinct).IsBipartite ∧ NoNontrivialModule (outputGraph index distinct) ∧
      (IsEIG (outputGraph index distinct) ↔ Pinned A u v 2) ∧
      (Pinned A u v 4 → EIGColorLift.Exchanges (outputGraph index distinct) 4) := by
  letI : Nontrivial (UncoloredVertex X s) :=
    ⟨⟨(pinnedStart u, 0), (pinnedEnd u v, 0),
      fun h => distinct (congrArg (fun x : UncoloredVertex X s => x.1.1.1.1) h)⟩⟩
  obtain ⟨connected, trans, eig, power⟩ := uncolored_spec index distinct large transitive
  obtain ⟨conn, bipartite, modules, liftsTrans, liftsEig, liftsPower⟩ := EIGBipartite.lift_spec connected
  refine ⟨conn, liftsTrans trans, bipartite, modules, liftsEig.trans eig, ?_⟩
  intro pinned x y edge
  have source (x y : UncoloredVertex X s) (edge : (uncolored index distinct).Adj x y) :
      ∃ f : GraphAut (uncolored index distinct), f.val x = y ∧ f.val y = x ∧ f ^ 4 = 1 := by
    obtain ⟨f, pow, forward, backward⟩ := power pinned x y edge
    exact ⟨f, forward, backward, pow⟩
  obtain ⟨f, forward, backward, pow⟩ := liftsPower source x y edge
  exact ⟨f, pow, forward, backward⟩

end RSGPaper.EIGTransporterGraph

end

-- From Work_EIGSourceGraph
section

set_option autoImplicit false

namespace RSGPaper.EIGSourceGraph

open RSGRecognition
open EIGAmbientLabel EIGKernel EIGShiftAction EIGSourceLifts EIGSourcePin EIGSourceConstraints
open EIGSyndrome (Corner Position direction mark mark_ne_zero)

variable {k w z d : ℕ} {R : Rule w z} {T : TapLayout k d} {wires : List (Wire k w)}

instance : Finite (Label R d) :=
  Finite.of_injective (fun a : Label R d => (a.bits, a.tap, a.y, a.flags)) (by
    intro a b eq
    exact Label.ext (congrArg Prod.fst eq) (congrArg (fun x => x.2.1) eq)
      (congrArg (fun x => x.2.2.1) eq) (congrArg (fun x => x.2.2.2) eq))

theorem points_large (j : Fin k) : 3 ≤ Nat.card (Points R T wires) := by
  let f (i : Fin 3) : Points R T wires :=
    ((if i.val = 2 then direction j false else 0, if i.val = 1 then 1 else 0), 1)
  have dir_ne : direction j false ≠ 0 := by
    intro eq
    have here := congrFun eq j
    exact mark_ne_zero false (by simpa [direction] using here)
  have inj : Function.Injective f := by
    intro a b same
    have base := congrArg (fun x : Points R T wires => x.1.1) same
    have half := congrArg (fun x : Points R T wires => x.1.2) same
    fin_cases a <;> fin_cases b <;> simp_all [f, Ne.symm dir_ne]
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f inj

theorem source_graph_spec (j : Fin k) (values : Corner k → Bit) (pin : Local R T wires) {s : ℕ}
    (colors : EIGTransporterGraph.Color (sourceAction T wires values) ↪ Fin s) :
    let G := EIGTransporterGraph.outputGraph colors (start_ne_finish pin)
    G.Connected ∧ IsVertexTransitive G ∧ G.IsBipartite ∧ NoNontrivialModule G ∧
      (IsEIG G ↔ PinnedWitness values pin 2) ∧ (PinnedWitness values pin 4 → EIGColorLift.Exchanges G 4) :=
  EIGTransporterGraph.output_spec colors (start_ne_finish pin) (points_large j) (sourceAction_transitive values)

end RSGPaper.EIGSourceGraph

end

-- From Work_EIGFormulaGraph
section

set_option autoImplicit false

namespace RSGPaper.EIGFormulaGraph

open RSGRecognition EIGFormulaData EIGGridReduction EIGGridLabeling EIGGridWiring EIGGridCircuit
open EIGShiftAction EIGSourceLifts EIGSourceGraph EIGSourcePin EIGTransporterGraph

variable {X : Type}

instance [Finite X] (A : Subgroup (Equiv.Perm X)) : Finite (Color A) := by
  let code : Color A → Fin 3 ⊕ Orbit A
    | .base => .inl 0
    | .reference => .inl 1
    | .designated => .inl 2
    | .orbit r => .inr r
  apply Finite.of_injective code
  intro c d eq
  cases c <;> cases d <;> simp_all [code]

abbrev Source (F : Formula) := Points (gridRule (variableBits F) (rowBits F))
  (tapLayout (variableBits F) (rowBits F)) (wires (variableBits F) (rowBits F))

abbrev group (F : Formula) : Subgroup (Equiv.Perm (Source F)) :=
  sourceAction (tapLayout (variableBits F) (rowBits F)) (wires (variableBits F) (rowBits F)) (values (data F))

theorem graph_spec (F : Formula) {s : ℕ} (colors : Color (group F) ↪ Fin s) :
    let G := outputGraph colors (start_ne_finish (pin (data F)))
    G.Connected ∧ IsVertexTransitive G ∧ G.IsBipartite ∧ NoNontrivialModule G ∧
      (IsEIG G ↔ Satisfiable F) ∧ EIGColorLift.Exchanges G 4 := by
  obtain ⟨conn, trans, bip, prime, correctness, power⟩ :=
    source_graph_spec (firstSite (variableBits F) (rowBits F)) (values (data F)) (pin (data F)) colors
  exact ⟨conn, trans, bip, prime, correctness.trans ((pinned_grid_iff (data F)).trans (data_correct F)),
    power (pinned_fourth_grid (data F))⟩

/-- The graph-theoretic and satisfiability claims of the reduction, before word serialization. -/
theorem semantic_reduction (F : Formula) :
    ∃ (V : Type) (G : SimpleGraph V), Finite V ∧ G.Connected ∧ IsVertexTransitive G ∧ G.IsBipartite ∧
      NoNontrivialModule G ∧ (IsEIG G ↔ Satisfiable F) ∧
      (∀ u v, G.Adj u v → ∃ f : GraphAut G, f.val u = v ∧ f.val v = u ∧ f ^ 4 = 1) := by
  classical
  letI : Fintype (Color (group F)) := Fintype.ofFinite _
  let colors := (Fintype.equivFin (Color (group F))).toEmbedding
  let G := outputGraph colors (start_ne_finish (pin (data F)))
  obtain ⟨conn, trans, bip, prime, correct, power⟩ := graph_spec F colors
  refine ⟨_, G, inferInstance, conn, trans, bip, prime, correct, ?_⟩
  intro u v h
  obtain ⟨f, ord, fw, bw⟩ := power u v h
  exact ⟨f, fw, bw, ord⟩

end RSGPaper.EIGFormulaGraph

end

-- From Work_EIGConstructiveLifts
section

set_option autoImplicit false

namespace RSGPaper.EIGConstructiveLifts

open EIGAmbientLabel EIGKernel EIGShiftConditions EIGSourceLifts
open EIGSyndrome (Position Array Corner syndrome expansion chosenBit difference direction
  selectedDirection basisTaps shift)
open scoped BigOperators

abbrev PathEntry (k : ℕ) := Position k × Array k

def join {k : ℕ} (a b : PathEntry k) : PathEntry k := (a.1 + b.1, b.2 + shift b.1 a.2)

def Legal {k : ℕ} (v : Array k) (x : PathEntry k) : Prop := syndrome k x.2 = difference x.1 v

theorem legal_zero {k : ℕ} (v : Array k) : Legal v 0 := by
  change syndrome k 0 = difference 0 v
  rw [map_zero]
  funext p
  simp [EIGSyndrome.bit_add_self]

theorem legal_join {k : ℕ} (v : Array k) {a b : PathEntry k} (left : Legal v a) (right : Legal v b) :
    Legal v (join a b) := by
  change syndrome k a.2 = difference a.1 v at left
  change syndrome k b.2 = difference b.1 v at right
  change syndrome k (b.2 + shift b.1 a.2) = difference (a.1 + b.1) v
  rw [map_add, ← EIGSyndrome.shift_syndrome, left, right, EIGSyndrome.difference_add_position]

theorem legal_fold {k : ℕ} (v : Array k) (l : List (PathEntry k)) (acc : PathEntry k)
    (start : Legal v acc) (each : ∀ x ∈ l, Legal v x) : Legal v (l.foldl join acc) := by
  induction l generalizing acc with
  | nil => exact start
  | cons entry more ih =>
    exact ih (join acc entry) (legal_join v start (each entry (List.mem_cons_self)))
      (fun x member => each x (List.mem_cons_of_mem _ member))

theorem fold_shift {k : ℕ} (l : List (PathEntry k)) (acc : PathEntry k) :
    (l.foldl join acc).1 = acc.1 + (l.map Prod.fst).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ih => simp [ih, join, add_assoc]

def picked {k : ℕ} (values : Corner k → Bit) (a : Position k) (b : Bool) (j : Fin k) : PathEntry k :=
  if chosenBit b (a j) = 1 then (direction j b, basisTaps values j b) else 0

theorem picked_position {k : ℕ} (values : Corner k → Bit) (a : Position k) (b : Bool) (j : Fin k) :
    (picked values a b j).1 = selectedDirection a b j := by
  unfold picked selectedDirection
  split <;> rfl

theorem picked_legal {k : ℕ} (values : Corner k → Bit) (a : Position k) (b : Bool) (j : Fin k) :
    Legal (expansion values) (picked values a b j) := by
  unfold picked
  split
  · exact EIGSyndrome.syndrome_basisTaps values j b
  · exact legal_zero _

def path {k : ℕ} (values : Corner k → Bit) (a : Position k) : List (PathEntry k) :=
  List.ofFn (picked values a false) ++ List.ofFn (picked values a true)

def taps {k : ℕ} (values : Corner k → Bit) (a : Position k) : Array k :=
  ((path values a).foldl join 0).2

theorem taps_correct {k : ℕ} (values : Corner k → Bit) (a : Position k) :
    syndrome k (taps values a) = difference a (expansion values) := by
  have allowed : ∀ x ∈ path values a, Legal (expansion values) x := by
    intro x mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp mem
      exact picked_legal values a false j
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp mem
      exact picked_legal values a true j
  have ok := legal_fold (expansion values) (path values a) 0 (legal_zero _) allowed
  change syndrome k (taps values a) = difference (((path values a).foldl join 0).1) (expansion values) at ok
  rw [fold_shift] at ok
  have projection : ((path values a).map Prod.fst).sum = a := by
    simp only [path, List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn, Function.comp_apply, picked_position]
    exact (EIGSyndrome.selected_directions_sum a).symm
  simpa only [Prod.fst_zero, zero_add, projection] using ok

variable {k w z d : ℕ} {R : Rule w z} {T : TapLayout k d} {wires : List (Wire k w)}

def baseLabels (T : TapLayout k d) (wires : List (Wire k w)) (values : Corner k → Bit) (a : Position k) :
    Site k → Local R T wires :=
  halfLift T wires (taps values a) (shiftHeight values a) (shiftHeight_aligned values a _ (taps_correct values a))

def correctionLabels (T : TapLayout k d) (wires : List (Wire k w)) (values : Corner k → Bit) (a : Site k)
    (i : Site k) : Local R T wires :=
  if a.2 = 0 then baseLabels T wires values a.1 i
  else swapLabels T wires values (i + (a.1, 0)) * baseLabels T wires values a.1 i

theorem correctionLabels_legal (values : Corner k → Bit) (a : Site k) :
    Permits T wires (encoded values) a (forgetLocal T wires (correctionLabels (R := R) T wires values a)) := by
  obtain ⟨p, h⟩ := a
  have base := base_with_taps_legal (R := R) (T := T) (wires := wires) values p (taps values p) (taps_correct values p)
  change Permits T wires (encoded values) (p, 0) (forgetLocal T wires (baseLabels T wires values p)) at base
  rcases half_zero_or_one h with rfl | rfl
  · have same : correctionLabels (R := R) T wires values (p, 0) = baseLabels T wires values p := by
      funext i
      simp [correctionLabels]
    rwa [same]
  · have combined := (swapLabels_permits (R := R) (T := T) (wires := wires) values).compose base
    have sum : (p, (0 : Bit)) + (0, 1) = (p, 1) := by simp
    rw [sum] at combined
    simpa [correctionLabels, forgetLocal] using combined

end RSGPaper.EIGConstructiveLifts

end

-- From Work_EIGLabelBits
section

set_option autoImplicit false

namespace RSGPaper.EIGLabelBits

open EIGAmbientLabel EIGSourceLifts

def highBit (y : ZMod 4) : Bit := (y.val / 2 : ℕ)

def combine (low high : Bit) : ZMod 4 := bitLift low + twiceBit high

@[simp] theorem combine_parity (low high : Bit) : parity (combine low high) = low := by
  simp [combine]

@[simp] theorem combine_high (low high : Bit) : highBit (combine low high) = high := by
  revert low high
  decide

@[simp] theorem combine_split (y : ZMod 4) : combine (parity y) (highBit y) = y := by
  revert y
  decide

abbrev Field (w d z : ℕ) := Fin w ⊕ Fin d ⊕ Bool ⊕ Fin z

abbrev bitField {w d z : ℕ} (i : Fin w) : Field w d z := .inl i
abbrev tapField {w d z : ℕ} (i : Fin d) : Field w d z := .inr (.inl i)
abbrev lowField {w d z : ℕ} : Field w d z := .inr (.inr (.inl false))
abbrev highField {w d z : ℕ} : Field w d z := .inr (.inr (.inl true))
abbrev flagField {w d z : ℕ} (i : Fin z) : Field w d z := .inr (.inr (.inr i))

def read {w d z : ℕ} {R : Rule w z} (a : Label R d) : Field w d z → Bit
  | .inl i => a.bits i
  | .inr (.inl i) => a.tap i
  | .inr (.inr (.inl false)) => parity a.y
  | .inr (.inr (.inl true)) => highBit a.y
  | .inr (.inr (.inr i)) => a.flags i

def write {w d z : ℕ} (R : Rule w z) (a : Field w d z → Bit) : Label R d where
  bits i := a (bitField i)
  tap i := a (tapField i)
  y := combine (a lowField) (a highField)
  flags i := a (flagField i)

theorem read_write {w d z : ℕ} (R : Rule w z) (a : Field w d z → Bit) : read (write R a) = a := by
  funext i
  rcases i with i | i | i | i
  · rfl
  · rfl
  · cases i <;> simp [read, write]
  · rfl

theorem write_read {w d z : ℕ} {R : Rule w z} (a : Label R d) : write R (read a) = a := by
  apply Label.ext
  · rfl
  · rfl
  · exact combine_split a.y
  · rfl

theorem read_injective {w d z : ℕ} {R : Rule w z} : Function.Injective (read (d := d) (R := R)) :=
  fun _ _ eq => (write_read _).symm.trans ((congrArg (write R) eq).trans (write_read _))

end RSGPaper.EIGLabelBits

end

-- From Work_EIGFiniteIndices
section

set_option autoImplicit false

namespace RSGPaper.EIGFiniteIndices

open EIGAmbientLabel EIGKernel EIGLabelBits EIGCornerMasks EIGSiteChecks
open EIGSyndrome (Position)

def bitBool : Bit ≃ Bool where
  toFun := toBool
  invFun := fromBool
  left_inv := fromBool_toBool
  right_inv := toBool_fromBool

def boolFin : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun b := decide (b = 1)
  left_inv := by decide
  right_inv := by decide

def positionBits (k : ℕ) : Position k ≃ (Fin (k + k) → Bool) where
  toFun p := cornerParts (fun i => toBool (p i).1) (fun i => toBool (p i).2)
  invFun f i := (fromBool (literalBits f i), fromBool (rowBits f i))
  left_inv p := by
    funext i
    simp
  right_inv f := by
    simp

def positionIndex (k : ℕ) : Position k ≃ Fin (2 ^ (k + k)) :=
  (positionBits k).trans (EIGBinaryAddress.equiv (k + k))

abbrev SiteCount (k : ℕ) := (2 ^ (k + k)) * 2

def siteIndex (k : ℕ) : Site k ≃ Fin (SiteCount k) :=
  (Equiv.prodCongr (positionIndex k) (bitBool.trans boolFin)).trans finProdFinEquiv

abbrev FieldCount (w d z : ℕ) := w + (d + (2 + z))

def fieldIndex (w d z : ℕ) : Field w d z ≃ Fin (FieldCount w d z) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr boolFin (Equiv.refl _)).trans finSumFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv

abbrev KernelSize (k w d z : ℕ) := SiteCount k * FieldCount w d z

def kernelIndex (k w d z : ℕ) : Site k × Field w d z ≃ Fin (KernelSize k w d z) :=
  (Equiv.prodCongr (siteIndex k) (fieldIndex w d z)).trans finProdFinEquiv

def positions (k : ℕ) : List (Position k) := (List.finRange (2 ^ (k + k))).map (positionIndex k).symm

def sites (k : ℕ) : List (Site k) := (List.finRange (SiteCount k)).map (siteIndex k).symm

def fields (w d z : ℕ) : List (Field w d z) := (List.finRange (FieldCount w d z)).map (fieldIndex w d z).symm

@[simp] theorem mem_positions {k : ℕ} (p : Position k) : p ∈ positions k :=
  List.mem_map.mpr ⟨positionIndex k p, List.mem_finRange _, (positionIndex k).symm_apply_apply _⟩

@[simp] theorem mem_sites {k : ℕ} (i : Site k) : i ∈ sites k :=
  List.mem_map.mpr ⟨siteIndex k i, List.mem_finRange _, (siteIndex k).symm_apply_apply _⟩

@[simp] theorem mem_fields {w d z : ℕ} (f : Field w d z) : f ∈ fields w d z :=
  List.mem_map.mpr ⟨fieldIndex w d z f, List.mem_finRange _, (fieldIndex w d z).symm_apply_apply _⟩

end RSGPaper.EIGFiniteIndices

end

-- From Work_EIGLinearSolve
section

set_option autoImplicit false

namespace RSGPaper.EIGLinearSolve

theorem dot_cons (row : Word) (a : Bool) (rest : Word) :
    dot row (a :: rest) = ((row.head?.getD false && a) ^^ dot row.tail rest) := by
  cases row <;> rfl

theorem dot_empty (row : Word) : dot row [] = false := by cases row <;> rfl

theorem dot_addRows (row pivot values : Word) :
    dot (addRows row pivot) values = (dot row values ^^ dot pivot values) := by
  induction values generalizing row pivot with
  | nil => simp [dot_empty]
  | cons v values ih =>
    cases row with
    | nil => simp [addRows, dot]
    | cons a row =>
      cases pivot with
      | nil => simp [addRows, dot]
      | cons b pivot =>
        simp only [dot, addRows, ih]
        have law : ∀ a b v d e : Bool,
            (((a ^^ b) && v) ^^ (d ^^ e)) = (((a && v) ^^ d) ^^ ((b && v) ^^ e)) := by decide
        exact law a b v _ _

theorem eliminate_drop (r : Row) (a : Bool) (rest : Word) (no : first r = false) :
    dot r.1 (a :: rest) = r.2 ↔ dot (dropFirst r).1 rest = (dropFirst r).2 := by
  rw [dot_cons]
  change ((first r && a) ^^ dot r.1.tail rest) = r.2 ↔ dot r.1.tail rest = r.2
  simp [no]

theorem pivot_test (pivot : Row) (rest : Word) (yes : first pivot = true) :
    dot pivot.1 ((pivot.2 ^^ dot pivot.1.tail rest) :: rest) = pivot.2 := by
  rw [dot_cons]
  change ((first pivot && (pivot.2 ^^ dot pivot.1.tail rest)) ^^ dot pivot.1.tail rest) = pivot.2
  simp [yes]

theorem eliminateWith_correct (pivot r : Row) (a : Bool) (rest : Word)
    (yes : first pivot = true) (ok : dot pivot.1 (a :: rest) = pivot.2) :
    dot r.1 (a :: rest) = r.2 ↔ dot (eliminateWith pivot r).1 rest = (eliminateWith pivot r).2 := by
  rw [dot_cons] at ok
  change ((first pivot && a) ^^ dot pivot.1.tail rest) = pivot.2 at ok
  rw [yes, Bool.true_and] at ok
  by_cases rFirst : first r = true
  · rw [eliminateWith, if_pos rFirst, dot_addRows, dot_cons]
    change ((first r && a) ^^ dot r.1.tail rest) = r.2 ↔
      (dot r.1.tail rest ^^ dot pivot.1.tail rest) = (r.2 ^^ pivot.2)
    rw [rFirst, Bool.true_and, ← ok]
    have law : ∀ a b c d : Bool, (a ^^ b) = c ↔ (b ^^ d) = (c ^^ (a ^^ d)) := by decide
    exact law _ _ _ _
  · have off : first r = false := Bool.eq_false_iff.mpr rFirst
    rw [eliminateWith, if_neg rFirst, eliminate_drop r a rest off]

theorem can_eliminate (rows : List Row) (values : Word) :
    Holds (eliminate rows) values ↔ ∃ a : Bool, Holds rows (a :: values) := by
  unfold eliminate
  cases h : rows.find? first with
  | none =>
    have noHit (r : Row) (mem : r ∈ rows) : first r = false := Bool.eq_false_iff.mpr ((List.find?_eq_none.mp h) r mem)
    constructor
    · intro kept
      refine ⟨false, ?_⟩
      intro r mem
      exact (eliminate_drop r false values (noHit r mem)).mpr (kept _ (List.mem_map_of_mem mem))
    · rintro ⟨a, all⟩ r mem
      obtain ⟨s, inside, rfl⟩ := List.mem_map.mp mem
      exact (eliminate_drop s a values (noHit s inside)).mp (all s inside)
  | some pivot =>
    have yes : first pivot = true := List.find?_some h
    have inside : pivot ∈ rows := List.mem_of_find?_eq_some h
    constructor
    · intro kept
      let a := pivot.2 ^^ dot pivot.1.tail values
      refine ⟨a, ?_⟩
      intro r mem
      exact (eliminateWith_correct pivot r a values yes (pivot_test pivot values yes)).mpr
        (kept _ (List.mem_map_of_mem mem))
    · rintro ⟨a, all⟩ r mem
      obtain ⟨s, member, rfl⟩ := List.mem_map.mp mem
      exact (eliminateWith_correct pivot s a values yes (all pivot inside)).mp (all s member)

/-- Column elimination preserves satisfiability and needs only one pass per variable. -/
theorem run_correct (n : ℕ) (rows : List Row) :
    run n rows = true ↔ ∃ values : Word, values.length = n ∧ Holds rows values := by
  induction n generalizing rows with
  | zero =>
    rw [run, List.all_eq_true]
    have law : ∀ b : Bool, (!b) = true ↔ false = b := by decide
    constructor
    · intro all
      refine ⟨[], rfl, ?_⟩
      intro r mem
      rw [dot_empty]
      exact (law r.2).mp (all r mem)
    · rintro ⟨values, count, all⟩ r mem
      have empty : values = [] := List.length_eq_zero_iff.mp count
      have here := all r mem
      rw [empty, dot_empty] at here
      exact (law r.2).mpr here
  | succ n ih =>
    rw [run, ih]
    constructor
    · rintro ⟨values, count, kept⟩
      obtain ⟨a, all⟩ := (can_eliminate rows values).mp kept
      exact ⟨a :: values, by simp [count], all⟩
    · rintro ⟨values, count, kept⟩
      cases values with
      | nil => simp at count
      | cons a values =>
        exact ⟨values, Nat.succ.inj count, (can_eliminate rows values).mpr ⟨a, kept⟩⟩

theorem addRows_length (a b : Word) : (addRows a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [addRows]
  | cons x a ih =>
    cases b with
    | nil => simp [addRows]
    | cons y b => simp [addRows, ih, Nat.succ_max_succ]

theorem eliminate_length (rows : List Row) : (eliminate rows).length = rows.length := by
  unfold eliminate
  cases rows.find? first <;> simp

end RSGPaper.EIGLinearSolve

end

-- From Work_EIGLinearSystem
section

set_option autoImplicit false

namespace RSGPaper.EIGLinearSystem

open EIGAmbientLabel EIGLinearSolve EIGSiteChecks
open scoped BigOperators

theorem toBool_add (a b : Bit) : toBool (a + b) = (toBool a ^^ toBool b) := by revert a b; decide

theorem dot_ofFn {n : ℕ} (a b : Bits n) :
    dot (List.ofFn (fun i => toBool (a i))) (List.ofFn (fun i => toBool (b i))) =
      toBool (∑ i : Fin n, a i * b i) := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, dot, Fin.sum_univ_succ, toBool_add, toBool_and]
    rw [ih (fun i => a i.succ) (fun i => b i.succ)]

def basis {n : ℕ} (i : Fin n) : Bits n := Pi.single i 1

theorem basis_sum {n : ℕ} (a : Bits n) : (∑ i : Fin n, a i • basis i) = a := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [basis]
  · intro i _ different
    simp [basis, Pi.single_eq_of_ne different.symm]
  · simp

theorem apply_basis {n : ℕ} (f : Bits n →ₗ[Bit] Bit) (a : Bits n) :
    f a = ∑ i : Fin n, f (basis i) * a i := by
  conv_lhs => rw [← basis_sum a]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, mul_comm]

abbrev Equation (n : ℕ) := (Bits n →ₗ[Bit] Bit) × Bit

def row {n : ℕ} (e : Equation n) : Row :=
  (List.ofFn (fun i => toBool (e.1 (basis i))), toBool e.2)

def pack {n : ℕ} (a : Bits n) : Word := List.ofFn fun i => toBool (a i)

theorem eval_row {n : ℕ} (e : Equation n) (a : Bits n) :
    dot (row e).1 (pack a) = (row e).2 ↔ e.1 a = e.2 := by
  change dot (List.ofFn _) (List.ofFn _) = toBool e.2 ↔ _
  rw [dot_ofFn, ← apply_basis]
  exact toBool_injective.eq_iff

theorem pack_exists {n : ℕ} (a : Word) (length : a.length = n) : ∃ x : Bits n, pack x = a := by
  subst n
  refine ⟨fun i => fromBool (a.get i), ?_⟩
  simp [pack]

def solve {n : ℕ} (es : List (Equation n)) : Bool := run n (es.map row)

theorem solve_correct {n : ℕ} (es : List (Equation n)) :
    solve es = true ↔ ∃ x : Bits n, ∀ e ∈ es, e.1 x = e.2 := by
  rw [solve, run_correct]
  constructor
  · rintro ⟨a, length, accepts⟩
    obtain ⟨x, rfl⟩ := pack_exists a length
    exact ⟨x, fun e mem => (eval_row e x).mp (accepts _ (List.mem_map_of_mem mem))⟩
  · rintro ⟨x, accepts⟩
    refine ⟨pack x, List.length_ofFn, ?_⟩
    intro r mem
    obtain ⟨e, inside, rfl⟩ := List.mem_map.mp mem
    exact (eval_row e x).mpr (accepts e inside)

end RSGPaper.EIGLinearSystem

end

-- From Work_EIGKernelEquations
section

set_option autoImplicit false

namespace RSGPaper.EIGKernelEquations

open EIGAmbientLabel EIGKernel EIGLabelBits EIGFiniteIndices EIGLinearSystem
open EIGSyndrome (Position)
open scoped BigOperators

abbrev Variables (k w d z : ℕ) := Bits (KernelSize k w d z)

variable {k w z d : ℕ} {R : Rule w z}

def coord (i : Site k) (f : Field w d z) : Variables k w d z →ₗ[Bit] Bit :=
  LinearMap.proj (kernelIndex k w d z (i, f))

def decode (R : Rule w z) (a : Variables k w d z) (i : Site k) : Label R d :=
  write R (fun f => coord i f a)

def encode (g : Site k → Label R d) (j : Fin (KernelSize k w d z)) : Bit :=
  let (i, f) := (kernelIndex k w d z).symm j
  read (g i) f

@[simp] theorem decode_read (a : Variables k w d z) (i : Site k) (f : Field w d z) :
    read (decode R a i) f = coord i f a := congrFun (read_write R _) f

@[simp] theorem decode_encode (g : Site k → Label R d) : decode R (encode g) = g := by
  funext i
  apply read_injective
  funext f
  rw [decode_read]
  change read (g ((kernelIndex k w d z).symm (kernelIndex k w d z (i, f))).1)
      ((kernelIndex k w d z).symm (kernelIndex k w d z (i, f))).2 = read (g i) f
  rw [Equiv.symm_apply_apply]

def sharedFields (w d z : ℕ) : List (Field w d z) :=
  (List.finRange w).map bitField ++ [lowField, highField] ++ (List.finRange z).map flagField

def sharedEquation (p : Position k) (f : Field w d z) : Equation (KernelSize k w d z) :=
  (coord (p, 0) f + coord (p, 1) f, 0)

def bitsAt (i : Site k) : Variables k w d z →ₗ[Bit] Bits w :=
  LinearMap.pi fun j => coord i (bitField (d := d) (z := z) j)

def wireEquation (z d : ℕ) (wire : Wire k w) (i : Site k) : Equation (KernelSize k w d z) :=
  (wire.test.comp ((bitsAt i).prod (bitsAt (i.1 + wire.offset, i.2))), 0)

def tapEquation (w z : ℕ) (T : TapLayout k d) (i : Site k) (t : Fin d) :
    Equation (KernelSize k w d z) :=
  (coord i (tapField t) + coord (i.1 + T.offset t, i.2) (tapField T.origin), 0)

def parityEquation (w z : ℕ) (T : TapLayout k d) (i : Site k) : Equation (KernelSize k w d z) :=
  (coord i lowField + ∑ t, T.weight t • coord i (tapField t), 0)

def kernelEquations (z : ℕ) (T : TapLayout k d) (wires : List (Wire k w)) :
    List (Equation (KernelSize k w d z)) :=
  (positions k).flatMap (fun p => (sharedFields w d z).map (sharedEquation p)) ++
    (sites k).flatMap (fun i => wires.map (fun wire => wireEquation z d wire i)) ++
    (sites k).flatMap (fun i => (List.finRange d).map (tapEquation w z T i)) ++
    (sites k).map (parityEquation w z T)

def shares {R : Rule w z} (g : Site k → Label R d) : Prop :=
  ∀ (p : Position k) (f : Field w d z), f ∈ sharedFields w d z → read (g (p, 0)) f = read (g (p, 1)) f

theorem shares_iff (g : Site k → Label R d) : shares g ↔
    (∀ p h j, (g (p, h)).bits = (g (p, j)).bits) ∧
    (∀ p h j, (g (p, h)).y = (g (p, j)).y) ∧
    (∀ p h j, (g (p, h)).flags = (g (p, j)).flags) := by
  constructor
  · intro h
    have leftBits (p : Position k) : (g (p, 0)).bits = (g (p, 1)).bits := by
      funext i
      exact h p (bitField i) (by simp [sharedFields])
    have leftY (p : Position k) : (g (p, 0)).y = (g (p, 1)).y := by
      have low := h p lowField (by simp [sharedFields])
      have high := h p highField (by simp [sharedFields])
      change parity (g (p, 0)).y = parity (g (p, 1)).y at low
      change highBit (g (p, 0)).y = highBit (g (p, 1)).y at high
      calc
        _ = combine (parity (g (p, 0)).y) (highBit (g (p, 0)).y) := (combine_split _).symm
        _ = combine (parity (g (p, 1)).y) (highBit (g (p, 1)).y) := by rw [low, high]
        _ = _ := combine_split _
    have leftFlags (p : Position k) : (g (p, 0)).flags = (g (p, 1)).flags := by
      funext i
      exact h p (flagField i) (by simp [sharedFields])
    have either {A : Type} {f : Bit → A} (agree : f 0 = f 1) (t u : Bit) : f t = f u := by
      rcases EIGShiftConditions.half_zero_or_one t with rfl | rfl <;>
        rcases EIGShiftConditions.half_zero_or_one u with rfl | rfl
      · rfl
      · exact agree
      · exact agree.symm
      · rfl
    exact ⟨fun p => either (leftBits p), fun p => either (leftY p), fun p => either (leftFlags p)⟩
  · rintro ⟨bits, y, flags⟩ p f _
    rcases f with i | i | b | i
    · exact congrFun (bits p 0 1) i
    · simp [sharedFields] at *
    · cases b
      · exact congrArg parity (y p 0 1)
      · exact congrArg highBit (y p 0 1)
    · exact congrFun (flags p 0 1) i

theorem kernelEquations_correct (T : TapLayout k d) (wires : List (Wire k w)) (a : Variables k w d z) :
    (∀ e ∈ kernelEquations z T wires, e.1 a = e.2) ↔ Allowed T wires (decode R a) := by
  let g := decode R a
  have bit : ∀ a b : Bit, a + b = 0 ↔ a = b := by decide
  have shared (p : Position k) (f : Field w d z) :
      (sharedEquation p f).1 a = (sharedEquation p f).2 ↔ read (g (p, 0)) f = read (g (p, 1)) f := by
    change coord (p, 0) f a + coord (p, 1) f a = 0 ↔ _
    rw [bit, ← decode_read (R := R), ← decode_read (R := R)]
  have wired (wire : Wire k w) (i : Site k) :
      (wireEquation z d wire i).1 a = (wireEquation z d wire i).2 ↔
        wire.test ((g i).bits, (g (i.1 + wire.offset, i.2)).bits) = 0 := Iff.rfl
  have tap (i : Site k) (t : Fin d) :
      (tapEquation w z T i t).1 a = (tapEquation w z T i t).2 ↔
        (g i).tap t = (g (i.1 + T.offset t, i.2)).tap T.origin := by
    change coord i (tapField t) a + coord (i.1 + T.offset t, i.2) (tapField T.origin) a = 0 ↔ _
    exact bit _ _
  have lsb (i : Site k) : (parityEquation w z T i).1 a = (parityEquation w z T i).2 ↔
      parity (g i).y = tapSum T (g i).tap := by
    change (coord i lowField + ∑ t, T.weight t • coord i (tapField t) : Variables k w d z →ₗ[Bit] Bit) a = 0 ↔ _
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, bit, tapSum]
    rw [show coord i (lowField : Field w d z) a = parity (g i).y from (decode_read (R := R) a i lowField).symm]
    rfl
  unfold kernelEquations
  simp only [List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map, mem_positions,
    mem_sites, List.mem_finRange, true_implies, and_assoc, shared, wired, tap, lsb]
  constructor
  · rintro ⟨same, wire, taps, parity⟩
    obtain ⟨bits, y, flags⟩ := (shares_iff g).mp same
    exact ⟨bits, y, flags, fun q inList p h => wire (p, h) q inList, fun p h i => taps (p, h) i,
      fun p h => parity (p, h)⟩
  · intro allowed
    refine ⟨(shares_iff g).mpr ⟨allowed.bits_agree, allowed.y_agree, allowed.flags_agree⟩, ?_, ?_, ?_⟩
    · rintro ⟨p, h⟩ q inList
      exact allowed.wire_zero q inList p h
    · rintro ⟨p, h⟩ i
      exact allowed.tap_reads p h i
    · rintro ⟨p, h⟩
      exact allowed.parity_eq p h

def valueEquations (i : Site k) (a : Label R d) : List (Equation (KernelSize k w d z)) :=
  (fields w d z).map fun f => (coord i f, read a f)

theorem valueEquations_correct (x : Variables k w d z) (i : Site k) (a : Label R d) :
    (∀ e ∈ valueEquations i a, e.1 x = e.2) ↔ decode R x i = a := by
  simp only [valueEquations, List.forall_mem_map, mem_fields, true_implies, ← decode_read (R := R)]
  exact ⟨fun eq => read_injective (funext eq), fun eq f => congrArg (fun label => read label f) eq⟩

def projects (T : TapLayout k d) (wires : List (Wire k w)) (i : Site k) (a : Label R d) : Bool :=
  solve (kernelEquations z T wires ++ valueEquations i a)

def projectsPair (T : TapLayout k d) (wires : List (Wire k w)) (i j : Site k) (a b : Label R d) : Bool :=
  solve (kernelEquations z T wires ++ valueEquations i a ++ valueEquations j b)

theorem projects_correct (T : TapLayout k d) (wires : List (Wire k w)) (i : Site k) (a : Label R d) :
    projects T wires i a = true ↔ a ∈ localGroup T wires := by
  rw [projects, solve_correct, mem_localGroup_iff T wires i a]
  simp only [List.forall_mem_append, kernelEquations_correct (R := R), valueEquations_correct]
  constructor
  · rintro ⟨x, hx, value⟩
    exact ⟨decode R x, hx, value⟩
  · rintro ⟨g, hg, value⟩
    exact ⟨encode g, by simpa using hg, by simpa using value⟩

theorem projectsPair_correct (T : TapLayout k d) (wires : List (Wire k w)) (i j : Site k) (a b : Local R T wires) :
    projectsPair T wires i j a.val b.val = true ↔ ∃ g ∈ regularKernel T wires, g i = a ∧ g j = b := by
  rw [projectsPair, solve_correct]
  simp only [List.forall_mem_append, kernelEquations_correct (R := R), valueEquations_correct, and_assoc]
  constructor
  · rintro ⟨x, hx, left, right⟩
    exact ⟨liftAllowed hx, liftAllowed_mem hx, Subtype.ext left, Subtype.ext right⟩
  · rintro ⟨g, ok, left, right⟩
    have allowed : Allowed T wires (forgetLocal T wires g) := ok
    refine ⟨encode (forgetLocal T wires g), by simpa using allowed, ?_, ?_⟩
    · rw [decode_encode]
      exact congrArg (fun q : Local R T wires => q.val) left
    · rw [decode_encode]
      exact congrArg (fun q : Local R T wires => q.val) right

end RSGPaper.EIGKernelEquations

end

-- From Work_EIGOrbitKernel
section

set_option autoImplicit false

namespace RSGPaper.EIGOrbitKernel

open EIGAmbientLabel EIGKernel EIGOrderedClosure EIGShiftAction EIGShiftConditions EIGSourceLifts
open EIGTransporterGraph (pairOrbit)
open EIGSyndrome (Corner)

variable {k w z d : ℕ} {R : Rule w z} {T : TapLayout k d} {wires : List (Wire k w)}

/-- A pair-orbit query needs only one lift and a pair projection of the position kernel. -/
theorem pairOrbit_iff {values : Corner k → Bit} (p q : Points R T wires × Points R T wires)
    (c : Site k → Local R T wires)
    (legal : Permits T wires (encoded values) (q.1.1 - p.1.1) (forgetLocal T wires c)) :
    pairOrbit (sourceAction T wires values) p q ↔
      p.2.1 + (q.1.1 - p.1.1) = q.2.1 ∧
      ∃ g ∈ regularKernel T wires,
        g q.1.1 = q.1.2 * (c p.1.1 * p.1.2)⁻¹ ∧
        g q.2.1 = q.2.2 * (c p.2.1 * p.2.2)⁻¹ := by
  let a := q.1.1 - p.1.1
  let lift := shiftedAt a c
  have lift_in : lift ∈ sourceAction T wires values := ⟨a, c, legal, rfl⟩
  have atFirst : p.1.1 + a = q.1.1 := by dsimp [a]; abel
  constructor
  · rintro ⟨f, inAction, first, second⟩
    have positions (x : Points R T wires) : (f x).1 = x.1 + a := by
      obtain ⟨b, h, _, form⟩ := (show Eligible (encoded values) f from inAction)
      have eq := congrArg Prod.fst first
      rw [form] at eq
      change p.1.1 + b = q.1.1 at eq
      have shiftsEqual : b = a := add_left_cancel (eq.trans atFirst.symm)
      rw [form, shiftsEqual]
      rfl
    have atSecond : p.2.1 + a = q.2.1 := (positions p.2).symm.trans (congrArg Prod.fst second)
    refine ⟨atSecond, ?_⟩
    let h := f * lift⁻¹
    have inKernel : h ∈ sourceAction T wires values :=
      (sourceAction T wires values).mul_mem inAction ((sourceAction T wires values).inv_mem lift_in)
    have h_times : h * lift = f := by simp [h]
    have fixed (x : Points R T wires) : (h x).1 = x.1 := by
      have observe := congrArg (fun g : Equiv.Perm (Points R T wires) => (g (lift.symm x)).1) h_times
      change (h (lift (lift.symm x))).1 = (f (lift.symm x)).1 at observe
      rw [lift.apply_symm_apply, positions] at observe
      have base := congrArg Prod.fst (lift.apply_symm_apply x)
      change (lift.symm x).1 + a = x.1 at base
      exact observe.trans base
    obtain ⟨g, allowed, h_eq⟩ := (action_kernel _ _).1 h inKernel fixed
    refine ⟨g, allowed, ?_, ?_⟩
    · have eq := congrArg Prod.snd first
      rw [← h_times, h_eq] at eq
      change g (p.1.1 + a) * (c p.1.1 * p.1.2) = q.1.2 at eq
      rw [atFirst] at eq
      exact eq_mul_inv_of_mul_eq eq
    · have eq := congrArg Prod.snd second
      rw [← h_times, h_eq] at eq
      change g (p.2.1 + a) * (c p.2.1 * p.2.2) = q.2.2 at eq
      rw [atSecond] at eq
      exact eq_mul_inv_of_mul_eq eq
  · rintro ⟨atSecond, g, allowed, first, second⟩
    refine ⟨leftAt g * lift, (sourceAction T wires values).mul_mem ((action_kernel _ _).2 g allowed) lift_in,
      ?_, ?_⟩
    · change (p.1.1 + a, g (p.1.1 + a) * (c p.1.1 * p.1.2)) = q.1
      rw [atFirst, first, inv_mul_cancel_right]
    · change (p.2.1 + a, g (p.2.1 + a) * (c p.2.1 * p.2.2)) = q.2
      rw [atSecond, second, inv_mul_cancel_right]

end RSGPaper.EIGOrbitKernel

end

-- From Work_EIGOrbitDecision
section

set_option autoImplicit false

namespace RSGPaper.EIGOrbitDecision

open EIGAmbientLabel EIGKernel EIGKernelEquations EIGShiftAction EIGSourceLifts
open EIGConstructiveLifts EIGTransporterGraph
open EIGSyndrome (Corner)

variable {k w z d : ℕ} {R : Rule w z} {T : TapLayout k d} {wires : List (Wire k w)}

def sourcePair (values : Corner k → Bit) (p q : Points R T wires × Points R T wires) : Bool :=
  let a := q.1.1 - p.1.1
  let c := correctionLabels T wires values a
  if p.2.1 + a = q.2.1 then
    projectsPair T wires q.1.1 q.2.1 (q.1.2 * (c p.1.1 * p.1.2)⁻¹).val (q.2.2 * (c p.2.1 * p.2.2)⁻¹).val
  else false

theorem sourcePair_correct (values : Corner k → Bit) (p q : Points R T wires × Points R T wires) :
    sourcePair values p q = true ↔ pairOrbit (sourceAction T wires values) p q := by
  let a := q.1.1 - p.1.1
  let c := correctionLabels (R := R) T wires values a
  rw [EIGOrbitKernel.pairOrbit_iff p q c (correctionLabels_legal values a)]
  change (if p.2.1 + a = q.2.1 then projectsPair T wires q.1.1 q.2.1
    (q.1.2 * (c p.1.1 * p.1.2)⁻¹).val (q.2.2 * (c p.2.1 * p.2.2)⁻¹).val else false) = true ↔ _
  by_cases position : p.2.1 + a = q.2.1
  · rw [if_pos position, projectsPair_correct]
    exact ⟨fun projection => ⟨position, projection⟩, And.right⟩
  · rw [if_neg position]
    constructor
    · intro impossible
      cases impossible
    · exact fun orbit => (position orbit.1).elim

def wreathPair (values : Corner k → Bit) (p q : Side (Points R T wires) × Side (Points R T wires)) : Bool :=
  if p.1.2 = p.2.2 then
    if q.1.2 = q.2.2 then sourcePair values (p.1.1, p.2.1) (q.1.1, q.2.1) else false
  else decide (q.1.2 ≠ q.2.2)

theorem wreathPair_correct (values : Corner k → Bit) (p q : Side (Points R T wires) × Side (Points R T wires)) :
    wreathPair values p q = true ↔ pairOrbit (EIGWreath.group (sourceAction T wires values)) p q := by
  have sameBlock (orbit : pairOrbit (EIGWreath.group (sourceAction T wires values)) p q) :
      p.1.2 = p.2.2 ↔ q.1.2 = q.2.2 := by
    obtain ⟨g, legal, gp, gq⟩ := orbit
    obtain ⟨sides, actions, _, rfl⟩ := legal
    have left : sides p.1.2 = q.1.2 := congrArg Prod.snd gp
    have right : sides p.2.2 = q.2.2 := congrArg Prod.snd gq
    rw [← left, ← right, sides.injective.eq_iff]
  by_cases pSame : p.1.2 = p.2.2 <;> by_cases qSame : q.1.2 = q.2.2
  · rw [wreathPair, if_pos pSame, if_pos qSame, sourcePair_correct]
    have hp : p = ((p.1.1, p.1.2), (p.2.1, p.1.2)) := Prod.ext rfl (Prod.ext rfl pSame.symm)
    have hq : q = ((q.1.1, q.1.2), (q.2.1, q.1.2)) := Prod.ext rfl (Prod.ext rfl qSame.symm)
    conv_rhs => rw [hp, hq]
    exact (EIGWreath.same_copy_pair (sourceAction T wires values) p.1.2 q.1.2 _ _ _ _).symm
  · simp [wreathPair, pSame, qSame]
    exact fun orbit => qSame ((sameBlock orbit).mp pSame)
  · simp [wreathPair, pSame, qSame]
    exact fun orbit => pSame ((sameBlock orbit).mpr qSame)
  · simp [wreathPair, pSame, qSame]
    exact EIGWreath.cross_copy_pair _ (sourceAction_transitive values) pSame qSame

end RSGPaper.EIGOrbitDecision

end

-- From Work_EIGPointEnumeration
section

set_option autoImplicit false

namespace RSGPaper.EIGPointEnumeration

open EIGAmbientLabel EIGKernel EIGLabelBits EIGFiniteIndices EIGKernelEquations EIGShiftAction
open EIGTransporterGraph (Side Offdiag)

variable {k w z d : ℕ} {R : Rule w z}

instance : DecidableEq (Label R d) := fun a b =>
  decidable_of_iff (read a = read b) read_injective.eq_iff

def labelBits (R : Rule w z) (d : ℕ) : Label R d ≃ (Fin (FieldCount w d z) → Bool) where
  toFun a i := bitBool (read a ((fieldIndex w d z).symm i))
  invFun a := write R fun f => bitBool.symm (a (fieldIndex w d z f))
  left_inv a := by
    change write R (fun f => bitBool.symm (bitBool (read a ((fieldIndex w d z).symm (fieldIndex w d z f))))) = a
    simp [write_read]
  right_inv a := by
    funext i
    change bitBool (read (write R (fun f => bitBool.symm (a (fieldIndex w d z f)))) ((fieldIndex w d z).symm i)) = a i
    rw [read_write]
    simp

def labelIndex (R : Rule w z) (d : ℕ) : Label R d ≃ Fin (2 ^ FieldCount w d z) :=
  (labelBits R d).trans (EIGBinaryAddress.equiv (FieldCount w d z))

def localAtCode (T : TapLayout k d) (wires : List (Wire k w)) (i : Fin (2 ^ FieldCount w d z)) :
    Option (Local R T wires) :=
  let a := (labelIndex R d).symm i
  if member : projects T wires 0 a = true then some ⟨a, (projects_correct T wires 0 a).mp member⟩ else none

def localLabels (T : TapLayout k d) (wires : List (Wire k w)) : List (Local R T wires) :=
  (List.finRange (2 ^ FieldCount w d z)).filterMap (localAtCode T wires)

theorem localAtCode_eq (T : TapLayout k d) (wires : List (Wire k w))
    (i : Fin (2 ^ FieldCount w d z)) (a : Local R T wires) :
    localAtCode T wires i = some a ↔ i = labelIndex R d a.val := by
  let b := (labelIndex R d).symm i
  change (if member : projects T wires 0 b = true then some ⟨b, (projects_correct T wires 0 b).mp member⟩ else none) = some a ↔ _
  constructor
  · split
    · intro h
      exact ((labelIndex R d).apply_symm_apply i).symm.trans (congrArg (fun x : Local R T wires => labelIndex R d x.val) (Option.some.inj h))
    · intro h
      cases h
  · rintro rfl
    have h := (projects_correct T wires 0 a.val).mpr a.property
    simp [b, h]

@[simp] theorem mem_localLabels (T : TapLayout k d) (wires : List (Wire k w)) (a : Local R T wires) :
    a ∈ localLabels T wires := by
  exact List.mem_filterMap.mpr ⟨labelIndex R d a.val, List.mem_finRange _, (localAtCode_eq T wires _ a).mpr rfl⟩

theorem localLabels_nodup (T : TapLayout k d) (wires : List (Wire k w)) :
    (localLabels (R := R) T wires).Nodup := by
  unfold localLabels
  apply List.Nodup.filterMap _ (List.nodup_finRange _)
  intro i j a eqI eqJ
  exact ((localAtCode_eq T wires i a).mp eqI).trans (((localAtCode_eq T wires j a).mp eqJ).symm)

def allPoints (T : TapLayout k d) (wires : List (Wire k w)) : List (Points R T wires) :=
  (sites k).product (localLabels T wires)

@[simp] theorem mem_allPoints (T : TapLayout k d) (wires : List (Wire k w)) (p : Points R T wires) :
    p ∈ allPoints T wires := by
  rcases p with ⟨i, a⟩
  simp [allPoints]

theorem allPoints_nodup (T : TapLayout k d) (wires : List (Wire k w)) :
    (allPoints (R := R) T wires).Nodup :=
  ((List.nodup_finRange _).map (siteIndex k).symm.injective).product (localLabels_nodup T wires)

def sides (T : TapLayout k d) (wires : List (Wire k w)) : List (Side (Points R T wires)) :=
  (allPoints T wires).product [false, true]

@[simp] theorem mem_sides (T : TapLayout k d) (wires : List (Wire k w)) (p : Side (Points R T wires)) :
    p ∈ sides T wires := by
  rcases p with ⟨a, ⟨⟩⟩ <;> simp [sides]

def offdiag (T : TapLayout k d) (wires : List (Wire k w)) : List (Offdiag (Points R T wires)) :=
  ((sides T wires).product (sides T wires)).filterMap fun p =>
    if different : p.1 ≠ p.2 then some ⟨p, different⟩ else none

@[simp] theorem mem_offdiag (T : TapLayout k d) (wires : List (Wire k w)) (p : Offdiag (Points R T wires)) :
    p ∈ offdiag T wires := by
  obtain ⟨⟨x, y⟩, different⟩ := p
  apply List.mem_filterMap.mpr
  refine ⟨(x, y), by simp, ?_⟩
  simp [different]

end RSGPaper.EIGPointEnumeration

end

-- From Work_EIGColorIndex
section

set_option autoImplicit false

namespace RSGPaper.EIGColorIndex

open EIGTransporterGraph

variable {X : Type} {A : Subgroup (Equiv.Perm X)}

abbrev OffdiagTest (X : Type) := Offdiag X → Offdiag X → Bool

def Correct (A : Subgroup (Equiv.Perm X)) (test : OffdiagTest X) : Prop :=
  ∀ a b, test a b = true ↔ pairOrbit (EIGWreath.group A) a.val b.val

def rank (L : List (Offdiag X)) (test : OffdiagTest X) (a : Offdiag X) : ℕ := L.findIdx (test a)

theorem rank_lt (L : List (Offdiag X)) (total : ∀ a, a ∈ L) (test : OffdiagTest X)
    (ok : Correct A test) (a : Offdiag X) : rank L test a < L.length :=
  List.findIdx_lt_length_of_exists ⟨a, total a, (ok a a).mpr (pairOrbit_refl _ a.val)⟩

def representative (L : List (Offdiag X)) (total : ∀ a, a ∈ L) (test : OffdiagTest X)
    (ok : Correct A test) (a : Offdiag X) : Offdiag X := L[rank L test a]'(rank_lt L total test ok a)

theorem representative_matches (L : List (Offdiag X)) (total : ∀ a, a ∈ L) (test : OffdiagTest X)
    (ok : Correct A test) (a : Offdiag X) : pairOrbit (EIGWreath.group A) a.val (representative L total test ok a).val :=
  (ok a _).mp (List.findIdx_getElem (w := rank_lt L total test ok a))

theorem rank_eq_iff (L : List (Offdiag X)) (total : ∀ a, a ∈ L) (test : OffdiagTest X)
    (ok : Correct A test) (a b : Offdiag X) :
    rank L test a = rank L test b ↔ pairOrbit (EIGWreath.group A) a.val b.val := by
  constructor
  · intro eq
    have atSame : representative L total test ok a = representative L total test ok b := by
      change L.get ⟨rank L test a, rank_lt L total test ok a⟩ = L.get ⟨rank L test b, rank_lt L total test ok b⟩
      exact congrArg L.get (Fin.ext eq)
    have related := representative_matches L total test ok a
    rw [atSame] at related
    exact pairOrbit_trans related (pairOrbit_symm (representative_matches L total test ok b))
  · intro related
    have tests : test a = test b := by
      funext c
      have bool : ∀ a b : Bool, (a = true ↔ b = true) → a = b := by decide
      apply bool
      rw [ok a c, ok b c]
      exact ⟨fun h => pairOrbit_trans (pairOrbit_symm related) h, fun h => pairOrbit_trans related h⟩
    unfold rank
    rw [tests]

def orbitIndex (L : List (Offdiag X)) (total : ∀ a, a ∈ L) (test : OffdiagTest X) (ok : Correct A test) :
    Orbit A → Fin (L.length + 3) :=
  Quotient.lift (fun a => ⟨rank L test a + 3, Nat.add_lt_add_right (rank_lt L total test ok a) 3⟩)
    (fun a b rel => Fin.ext (congrArg (· + 3) ((rank_eq_iff L total test ok a b).mpr rel)))

theorem orbitIndex_injective (L : List (Offdiag X)) (total : ∀ a, a ∈ L)
    (test : OffdiagTest X) (ok : Correct A test) : Function.Injective (orbitIndex L total test ok) := by
  intro a b
  refine Quotient.inductionOn₂ a b (fun p q eq => ?_)
  apply Quotient.sound
  apply (rank_eq_iff L total test ok p q).mp
  have ranks : rank L test p + 3 = rank L test q + 3 := congrArg Fin.val eq
  omega

theorem orbitIndex_ge (L : List (Offdiag X)) (total : ∀ a, a ∈ L) (test : OffdiagTest X)
    (ok : Correct A test) (a : Orbit A) : 3 ≤ (orbitIndex L total test ok a).val := by
  refine Quotient.inductionOn a (fun p => ?_)
  change 3 ≤ rank L test p + 3
  omega

def colorIndex (L : List (Offdiag X)) (total : ∀ a, a ∈ L) (test : OffdiagTest X)
    (ok : Correct A test) : Color A → Fin (L.length + 3)
  | .base => ⟨0, by omega⟩
  | .reference => ⟨1, by omega⟩
  | .designated => ⟨2, by omega⟩
  | .orbit a => orbitIndex L total test ok a

def index (L : List (Offdiag X)) (total : ∀ a, a ∈ L) (test : OffdiagTest X)
    (ok : Correct A test) : Color A ↪ Fin (L.length + 3) where
  toFun := colorIndex L total test ok
  inj' := by
    intro a b eq
    cases a <;> cases b
    all_goals
      first
      | rfl
      | exact congrArg Color.orbit (orbitIndex_injective L total test ok eq)
      | exfalso
        have value := congrArg Fin.val eq
        simp only [colorIndex] at value
        first
        | omega
        | rename_i r
          have bound := orbitIndex_ge L total test ok r
          omega

end RSGPaper.EIGColorIndex

end

-- From Work_EIGColorRecognition
section

set_option autoImplicit false

namespace RSGPaper.EIGColorRecognition

open EIGTransporterGraph EIGProductGeometry

variable {X : Type} [DecidableEq X] {A : Subgroup (Equiv.Perm X)}

abbrev PairTest (X : Type) := (Side X × Side X) → (Side X × Side X) → Bool

def Correct (A : Subgroup (Equiv.Perm X)) (test : PairTest X) : Prop :=
  ∀ p q, test p q = true ↔ pairOrbit (EIGWreath.group A) p q

def baseTest (x y : Vertex X) : Bool := decide
  (((x.1.1.2 ≠ y.1.1.2 ∧ x.1.2 = y.1.2) ∨ (x.1.1 = y.1.1 ∧ x.1.2.2 ≠ y.1.2.2)) ∧ x.2 = y.2)

theorem baseTest_correct (x y : Vertex X) : baseTest x y = true ↔ baseGeometry x y := by
  rw [baseTest, decide_eq_true_eq]
  simp [baseGeometry, leftGeometry, SimpleGraph.boxProd_adj, EIGCartesian.double, and_comm]

def refEdge (a b : Ref) : Bool := decide
  ((a.2 = false ∧ b.2 = true ∧ EIGReference.allowed (b.1 - a.1)) ∨
    (a.2 = true ∧ b.2 = false ∧ EIGReference.allowed (a.1 - b.1)))

theorem refEdge_correct (a b : Ref) : refEdge a b = true ↔ EIGReference.graph.Adj a b := by
  rw [refEdge, decide_eq_true_eq]
  rfl

def referenceTest (x y : Vertex X) : Bool :=
  ((refEdge x.2.1 y.2.1 && decide (x.2.2 = y.2.2)) ||
    (decide (x.2.1 = y.2.1) && refEdge x.2.2 y.2.2)) && decide (x.1 = y.1)

theorem referenceTest_correct (x y : Vertex X) : referenceTest x y = true ↔ referenceGeometry x y := by
  simp [referenceTest, refEdge_correct, referenceGeometry, rightGeometry, SimpleGraph.boxProd_adj, and_comm]

def oneTest {V : Type} [DecidableEq V] (test : V → V → Bool) (x y : V × V) : Bool :=
  (test x.1 y.1 && decide (x.2 = y.2)) || (test x.2 y.2 && decide (x.1 = y.1))

theorem oneTest_correct {V : Type} [DecidableEq V] (test : V → V → Bool) (r : V → V → Prop)
    (ok : ∀ a b, test a b = true ↔ r a b) (x y : V × V) : oneTest test x y = true ↔ movesOne r x y := by
  simp [oneTest, movesOne, ok]

def designatedTest (test : PairTest X) (u v : X) (x y : Vertex X) : Bool :=
  let start := ((u, false), (v, false))
  oneTest (fun a b => test start (a, b) || test start (b, a)) x.1 y.1 && oneTest refEdge x.2 y.2

theorem designatedTest_correct (test : PairTest X) (ok : Correct A test) (u v : X) (x y : Vertex X) :
    designatedTest test u v x y = true ↔ designated A u v x y := by
  have pair (a b : Side X) : (test ((u, false), (v, false)) (a, b) ||
      test ((u, false), (v, false)) (b, a)) = true ↔ designatedPair A u v a b := by
    rw [Bool.or_eq_true, designatedPair, ok _ _, ok _ _]
  simp only [designatedTest, Bool.and_eq_true, oneTest_correct _ _ pair, oneTest_correct _ _ refEdge_correct, designated]

def orientationTest (a b : Ref) : Bool :=
  decide (a.2 = b.2) && decide (b.1 - a.1 = if a.2 then -1 else 1)

theorem orientationTest_correct (a b : Ref) : orientationTest a b = true ↔ EIGReference.orientation a b := by
  rw [EIGReference.orientation_iff]
  rcases a with ⟨a, side⟩
  cases side <;> simp [orientationTest]

def posPair (x y : Vertex X) : Side X × Side X := (x.1.1, y.1.1)

def negPair (x y : Vertex X) : Side X × Side X := (y.1.2, x.1.2)

def forwardPattern (test : PairTest X) (x y : Vertex X) : Option (Offdiag X) :=
  if different : (posPair x y).1 ≠ (posPair x y).2 then
    if test (posPair x y) (negPair x y) && orientationTest x.2.1 y.2.1 && orientationTest y.2.2 x.2.2 then
      some ⟨posPair x y, different⟩
    else none
  else none

theorem forwardPattern_sound (test : PairTest X) (ok : Correct A test) {x y : Vertex X} {r : Offdiag X}
    (p : forwardPattern test x y = some r) : orderedPattern A r.val x y := by
  unfold forwardPattern at p
  split at p
  · split at p
    · rename_i different seen
      rw [Bool.and_eq_true, Bool.and_eq_true, ok, orientationTest_correct, orientationTest_correct] at seen
      cases p
      exact ⟨pairOrbit_refl _ _, seen.1.1, seen.1.2, seen.2⟩
    · cases p
  · cases p

theorem forwardPattern_complete (test : PairTest X) (ok : Correct A test) {x y : Vertex X} {r : Offdiag X}
    (p : orderedPattern A r.val x y) : ∃ s, forwardPattern test x y = some s ∧ pairOrbit (EIGWreath.group A) r.val s.val := by
  have different : (posPair x y).1 ≠ (posPair x y).2 := pairOrbit_distinct p.1 r.property
  refine ⟨⟨posPair x y, different⟩, ?_, p.1⟩
  have linked : test (posPair x y) (negPair x y) = true := (ok _ _).mpr (pairOrbit_trans (pairOrbit_symm p.1) p.2.1)
  have left := (orientationTest_correct _ _).mpr p.2.2.1
  have right := (orientationTest_correct _ _).mpr p.2.2.2
  simp [forwardPattern, different, linked, left, right]

def color (A : Subgroup (Equiv.Perm X)) (test : PairTest X) (u v : X) (x y : Vertex X) : Option (Color A) :=
  if baseTest x y then some .base else
  if referenceTest x y then some .reference else
  if designatedTest test u v x y then some .designated else
  ((forwardPattern test x y).orElse (fun _ => forwardPattern test y x)).map
    (fun s => Color.orbit (Quotient.mk (orbitalSetoid A) s))

theorem color_sound (test : PairTest X) (ok : Correct A test) {u v : X} {x y : Vertex X} {c : Color A}
    (seen : color A test u v x y = some c) : hasColor u v c x y := by
  unfold color at seen
  split at seen
  · rename_i hit
    cases seen
    exact (baseTest_correct x y).mp hit
  · split at seen
    · rename_i hit
      cases seen
      exact (referenceTest_correct x y).mp hit
    · split at seen
      · rename_i hit
        cases seen
        exact (designatedTest_correct test ok u v x y).mp hit
      · cases f : forwardPattern test x y with
        | some s =>
          simp only [f, Option.orElse_some, Option.map_some, Option.some.injEq] at seen
          subst c
          exact Or.inl (forwardPattern_sound test ok f)
        | none =>
          cases b : forwardPattern test y x with
          | some s =>
            simp only [f, b, Option.orElse_none, Option.map_some, Option.some.injEq] at seen
            subst c
            exact Or.inr (forwardPattern_sound test ok b)
          | none => simp [f, b] at seen

theorem color_none (test : PairTest X) (ok : Correct A test) {u v : X} {x y : Vertex X}
    (none : color A test u v x y = none) (c : Color A) : ¬ hasColor u v c x y := by
  unfold color at none
  split at none
  · cases none
  · rename_i noBase
    split at none
    · cases none
    · rename_i noRef
      split at none
      · cases none
      · rename_i noDesignated
        cases c with
        | base => exact fun seen => noBase ((baseTest_correct x y).mpr seen)
        | reference => exact fun seen => noRef ((referenceTest_correct x y).mpr seen)
        | designated => exact fun seen => noDesignated ((designatedTest_correct test ok u v x y).mpr seen)
        | orbit r =>
          refine Quotient.inductionOn r (fun p => ?_)
          change ¬ orbital A p.val x y
          rintro (forward | backward)
          · obtain ⟨s, reads, _⟩ := forwardPattern_complete test ok forward
            simp [reads] at none
          · obtain ⟨s, reads, _⟩ := forwardPattern_complete test ok backward
            cases f : forwardPattern test x y <;> simp [f, reads] at none

theorem color_spec (test : PairTest X) (ok : Correct A test) {u v : X} (distinct : u ≠ v)
    (x y : Vertex X) (c : Color A) : color A test u v x y = some c ↔ hasColor u v c x y := by
  constructor
  · exact color_sound test ok
  · intro h
    cases reads : color A test u v x y with
    | none => exact (color_none test ok reads c h).elim
    | some alternative =>
      have same := matches_unique distinct x y alternative c (color_sound test ok reads) h
      exact congrArg some same

end RSGPaper.EIGColorRecognition

end

-- From Work_EIGOutputDecision
section

set_option autoImplicit false

namespace RSGPaper.EIGOutputDecision

open EIGTransporterGraph

variable {X V : Type} [DecidableEq X] {A : Subgroup (Equiv.Perm X)} {s q r : ℕ}

def compiledColor (index : Color A ↪ Fin s) (test : EIGColorRecognition.PairTest X) (u v : X)
    (x y : Vertex X) : Option (Fin s) := (EIGColorRecognition.color A test u v x y).map index

theorem compiledColor_correct (index : Color A ↪ Fin s) (test : EIGColorRecognition.PairTest X)
    (ok : EIGColorRecognition.Correct A test) {u v : X} (distinct : u ≠ v) (x y : Vertex X) :
    compiledColor index test u v x y = (palette index distinct).color x y := by
  have recognized (c : Color A) : (palette index distinct).color x y = some (index c) ↔ hasColor u v c x y :=
    EIGColorLift.paletteOfRelations_color index (matches_symm u v) (matches_loopless u v)
      (matches_unique distinct) x y c
  unfold compiledColor
  cases seen : EIGColorRecognition.color A test u v x y with
  | some c =>
    exact ((recognized c).mpr (EIGColorRecognition.color_sound test ok seen)).symm
  | none =>
    change none = (palette index distinct).color x y
    cases p : (palette index distinct).color x y with
    | none => rfl
    | some c =>
      have edge := (EIGColorLift.paletteOfRelations_adj index (matches_symm u v) (matches_loopless u v)
        (matches_unique distinct) x y).mp ⟨c, p⟩
      obtain ⟨color, h⟩ := edge
      exact (EIGColorRecognition.color_none test ok seen color h).elim

def bandCheck (q c : ℕ) (delta : ZMod q) : Bool :=
  (List.finRange (2 * c + 1)).any fun i => decide ((i.val : ZMod q) - (c : ZMod q) = delta)

theorem bandCheck_correct (q c : ℕ) (delta : ZMod q) :
    bandCheck q c delta = true ↔ EIGColorLift.Band q c delta := by
  simp [bandCheck, EIGColorLift.Band, List.any_eq_true]

def uncoloredCheck [DecidableEq V] (color : V → V → Option (Fin s))
    (x y : EIGColorLift.Vertex V q) : Bool :=
  decide (x.1 = y.1 ∧ x.2 ≠ y.2) ||
    match color x.1 y.1 with
    | none => false
    | some c => bandCheck q (c.val + 1) (y.2 - x.2)

theorem uncoloredCheck_correct [DecidableEq V] (color : V → V → Option (Fin s)) (P : EIGColorLift.Palette V s)
    (same : ∀ x y, color x y = P.color x y) (x y : EIGColorLift.Vertex V q) :
    uncoloredCheck color x y = true ↔ (EIGColorLift.graph P q).Adj x y := by
  change _ ↔ EIGColorLift.adjacency P x y
  rw [uncoloredCheck, same, Bool.or_eq_true, decide_eq_true_eq, EIGColorLift.adjacency]
  apply or_congr_right
  cases P.color x.1 y.1 <;> simp [bandCheck_correct]

def bipartiteCheck [DecidableEq V] (adjacent : V → V → Bool) (x y : EIGBipartite.Vertex V r) : Bool :=
  decide (x.2.2 ≠ y.2.2) && (decide (x.1 = y.1) || (decide (x.2.1 = y.2.1) && adjacent x.1 y.1))

theorem bipartiteCheck_correct [DecidableEq V] (adjacent : V → V → Bool) (G : SimpleGraph V)
    (valid : ∀ a b, adjacent a b = true ↔ G.Adj a b) (x y : EIGBipartite.Vertex V r) :
    bipartiteCheck adjacent x y = true ↔ (EIGBipartite.graph G r).Adj x y := by
  change _ ↔ EIGBipartite.adjacency G x y
  simp [bipartiteCheck, EIGBipartite.adjacency, valid]

end RSGPaper.EIGOutputDecision

end

-- From Work_EIGGraphWord
section

set_option autoImplicit false

namespace RSGPaper.EIGGraphWord

open RSGRecognition

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

def conjugate (e : G ≃g H) : GraphAut G →* GraphAut H where
  toFun f := ⟨e.symm.toEquiv.trans (f.val.trans e.toEquiv), fun x y =>
    e.map_rel_iff.trans ((f.property _ _).trans e.symm.map_rel_iff)⟩
  map_one' := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    exact e.apply_symm_apply x
  map_mul' f g := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change e (f.val (g.val (e.symm x))) = e (f.val (e.symm (e (g.val (e.symm x)))))
    rw [e.symm_apply_apply]

theorem conjugate_apply (e : G ≃g H) (g : GraphAut G) (x : W) :
    (conjugate e g).val x = e (g.val (e.symm x)) := rfl

theorem exchanges_iso (e : G ≃g H) {m : ℕ} (ok : EIGColorLift.Exchanges G m) : EIGColorLift.Exchanges H m := by
  intro x y edge
  obtain ⟨f, power, fx, fy⟩ := ok (e.symm x) (e.symm y) (e.symm.map_rel_iff.mpr edge)
  refine ⟨conjugate e f, ?_, ?_, ?_⟩
  · rw [← map_pow, power, map_one]
  · rw [conjugate_apply, fx, e.apply_symm_apply]
  · rw [conjugate_apply, fy, e.apply_symm_apply]

theorem eig_iso (e : G ≃g H) : IsEIG G ↔ IsEIG H := by
  rw [EIGTransporterGraph.eig_iff_exchanges, EIGTransporterGraph.eig_iff_exchanges]
  exact ⟨exchanges_iso e, exchanges_iso e.symm⟩

theorem transitive_iso (e : G ≃g H) (h : IsVertexTransitive G) : IsVertexTransitive H := by
  intro x y
  obtain ⟨f, image⟩ := h (e.symm x) (e.symm y)
  refine ⟨conjugate e f, ?_⟩
  rw [conjugate_apply, image, e.apply_symm_apply]

theorem image_module (e : G ≃g H) (M : Set V) (valid : IsModule G M) : IsModule H (e '' M) := by
  intro x outside
  have outside_orig : e.symm x ∉ M := fun inside => outside ⟨e.symm x, inside, e.apply_symm_apply x⟩
  rcases valid (e.symm x) outside_orig with all | none
  · left
    rintro _ ⟨y, member, rfl⟩
    have edge := e.map_rel_iff.mpr (all y member)
    rwa [e.apply_symm_apply] at edge
  · right
    rintro _ ⟨y, member, rfl⟩ edge
    apply none y member
    apply e.map_rel_iff.mp
    simpa only [RelIso.apply_symm_apply] using edge

theorem prime_iso (e : G ≃g H) (h : NoNontrivialModule G) : NoNontrivialModule H := by
  intro M isModule
  have valid := image_module e.symm M isModule
  rcases h (e.symm '' M) valid with few | all
  · left
    rwa [Set.ncard_image_of_injective M e.symm.injective] at few
  · right
    apply Set.eq_univ_of_forall
    intro x
    have member : e.symm x ∈ e.symm '' M := by rw [all]; exact Set.mem_univ _
    obtain ⟨y, hy, equal⟩ := member
    rwa [← e.symm.injective equal]

theorem encode_spec {A : Type} (vertices : List A) (adjacent : A → A → Bool)
    (enumeration : Fin vertices.length ≃ V) (G : SimpleGraph V)
    (correct : ∀ i j, adjacent (vertices.get i) (vertices.get j) = true ↔ G.Adj (enumeration i) (enumeration j))
    (connected : G.Connected) (transitive : IsVertexTransitive G) (bipartite : G.IsBipartite)
    (prime : NoNontrivialModule G) (fourth : EIGColorLift.Exchanges G 4) :
    Promise (VIGGraphWord.encode vertices adjacent) ∧ (eigLanguage (VIGGraphWord.encode vertices adjacent) ↔ IsEIG G) := by
  let H := G.comap enumeration
  let e : H ≃g G := SimpleGraph.Iso.comap enumeration G
  let adjH : DecidableRel H.Adj := fun i j =>
    decidable_of_iff (adjacent (vertices.get i) (vertices.get j) = true) (correct i j)
  have matrix (i j : Fin vertices.length) :
      adjacent (vertices.get i) (vertices.get j) = @decide (H.Adj i j) (adjH i j) := by
    have membership := correct i j
    cases h : adjacent (vertices.get i) (vertices.get j)
    · have absent : ¬ H.Adj i j := fun edge => Bool.false_ne_true (h ▸ membership.mpr edge)
      exact (@decide_eq_false _ (adjH i j) absent).symm
    · exact (@decide_eq_true _ (adjH i j) (membership.mp h)).symm
  have encoding : VIGGraphWord.encode vertices adjacent = graphWord H adjH := by
    simp only [VIGGraphWord.encode, graphWord, List.flatMap_def, ← List.ofFn_getElem_eq_map, List.ofFn_const]
    congr 2
    exact congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun j => matrix i j))
  refine ⟨⟨_, H, adjH, encoding, e.connected_iff.mpr connected, transitive_iso e.symm transitive,
    bipartite.of_hom e.toHom, prime_iso e.symm prime, ?_⟩, ?_⟩
  · intro u v edge
    obtain ⟨f, power, fw, bw⟩ := exchanges_iso e.symm fourth u v edge
    exact ⟨f, fw, bw, power⟩
  · rw [encoding, VIGGraphWord.eigLanguage_graphWord, eig_iso e]

end RSGPaper.EIGGraphWord

end

-- From Work_EIGOutputEnumeration
section

set_option autoImplicit false

namespace RSGPaper.EIGOutputEnumeration

open EIGTransporterGraph EIGOutputDecision EIGGraphWord
open RSGRecognition

def bools : List Bool := [false, true]

theorem bools_unique : bools.Nodup := by decide

@[simp] theorem mem_bools (b : Bool) : b ∈ bools := by cases b <;> decide

def modLabels (n : ℕ) [NeZero n] : List (ZMod n) :=
  (List.finRange n).map (ZMod.finEquiv n : Fin n → ZMod n)

theorem modLabels_unique (n : ℕ) [NeZero n] : (modLabels n).Nodup :=
  (List.nodup_finRange n).map (ZMod.finEquiv n).injective

@[simp] theorem mem_modLabels {n : ℕ} [NeZero n] (x : ZMod n) : x ∈ modLabels n :=
  List.mem_map.mpr ⟨(ZMod.finEquiv n).symm x, List.mem_finRange _, (ZMod.finEquiv n).apply_symm_apply x⟩

def references : List Ref := (modLabels 13).product bools

theorem references_unique : references.Nodup := (modLabels_unique 13).product bools_unique

@[simp] theorem mem_references (x : Ref) : x ∈ references := by
  rcases x with ⟨_, _⟩
  simp [references]

def transporter {X : Type} (L : List X) : List (Vertex X) :=
  let sides := L.product bools
  (sides.product sides).product (references.product references)

theorem transporter_unique {X : Type} (L : List X) (nodup : L.Nodup) : (transporter L).Nodup := by
  have sides := nodup.product bools_unique
  exact (sides.product sides).product (references_unique.product references_unique)

theorem mem_transporter {X : Type} (L : List X) (total : ∀ i, i ∈ L) (x : Vertex X) : x ∈ transporter L := by
  rcases x with ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨e, f⟩⟩
  simp [transporter, total]

noncomputable def enumeration {V : Type} [DecidableEq V] (L : List V) (nodup : L.Nodup) (total : ∀ i, i ∈ L) :
    Fin L.length ≃ V :=
  VIGGraphWord.enumerationOfCodes L nodup id Function.injective_id (fun v => ⟨fun _ => ⟨v, rfl⟩, fun _ => total v⟩)

theorem enumeration_get {V : Type} [DecidableEq V] (L : List V) (nodup : L.Nodup) (total : ∀ i, i ∈ L)
    (i : Fin L.length) : enumeration L nodup total i = L.get i :=
  VIGGraphWord.enumerationOfCodes_get L nodup id Function.injective_id _ i

theorem count_eq {V : Type} [DecidableEq V] (L : List V) (nodup : L.Nodup) (total : ∀ i, i ∈ L) :
    Nat.card V = L.length := by rw [← Nat.card_congr (enumeration L nodup total), Nat.card_fin]

def clique {X : Type} (L : List X) (s : ℕ) : ℕ := 2 * ((transporter L).length * (2 * s + 1)) + 1

instance clique_neZero {X : Type} (L : List X) (s : ℕ) : NeZero (clique L s) := ⟨by unfold clique; omega⟩

def uncoloredVertices {X : Type} (L : List X) (s : ℕ) : List (EIGColorLift.Vertex (Vertex X) (clique L s)) :=
  (transporter L).product (modLabels (clique L s))

theorem uncolored_unique {X : Type} (L : List X) (nodup : L.Nodup) (s : ℕ) :
    (uncoloredVertices L s).Nodup := (transporter_unique L nodup).product (modLabels_unique _)

theorem mem_uncolored {X : Type} (L : List X) (total : ∀ i, i ∈ L) (s : ℕ)
    (x : EIGColorLift.Vertex (Vertex X) (clique L s)) : x ∈ uncoloredVertices L s := by
  rcases x with ⟨v, q⟩
  simp [uncoloredVertices, mem_transporter L total]

def bipWidth {X : Type} (L : List X) (s : ℕ) : ℕ := (uncoloredVertices L s).length + 1

abbrev Output {X : Type} (L : List X) (s : ℕ) :=
  EIGBipartite.Vertex (EIGColorLift.Vertex (Vertex X) (clique L s)) (bipWidth L s)

def outputVertices {X : Type} (L : List X) (s : ℕ) : List (Output L s) :=
  (uncoloredVertices L s).product ((List.finRange (bipWidth L s)).product bools)

theorem output_unique {X : Type} (L : List X) (nodup : L.Nodup) (s : ℕ) : (outputVertices L s).Nodup :=
  (uncolored_unique L nodup s).product ((List.nodup_finRange _).product bools_unique)

theorem mem_output {X : Type} (L : List X) (total : ∀ i, i ∈ L) (s : ℕ)
    (x : Output L s) : x ∈ outputVertices L s := by
  rcases x with ⟨a, i, b⟩
  simp [outputVertices, mem_uncolored L total]

theorem clique_eq {X : Type} [DecidableEq X] (L : List X) (nodup : L.Nodup) (total : ∀ i, i ∈ L) (s : ℕ) :
    clique L s = cliqueWidth X s := by
  unfold clique cliqueWidth
  rw [count_eq (transporter L) (transporter_unique L nodup) (mem_transporter L total)]

def graph {X : Type} {s : ℕ} (L : List X) (palette : EIGColorLift.Palette (Vertex X) s) : SimpleGraph (Output L s) :=
  EIGBipartite.graph (EIGColorLift.graph palette (clique L s)) (bipWidth L s)

theorem promised {X : Type} [Finite X] [Nonempty X] [DecidableEq X] {A : Subgroup (Equiv.Perm X)} {s : ℕ}
    (L : List X) (nodup : L.Nodup) (total : ∀ i, i ∈ L) (colors : Color A ↪ Fin s)
    {u v : X} (distinct : u ≠ v) (large : 3 ≤ Nat.card X) (trans : ∀ x y : X, ∃ g ∈ A, g x = y)
    (orderFour : Pinned A u v 4) :
    let G := graph L (palette colors distinct)
    G.Connected ∧ IsVertexTransitive G ∧ G.IsBipartite ∧ NoNontrivialModule G ∧
      (IsEIG G ↔ Pinned A u v 2) ∧ EIGColorLift.Exchanges G 4 := by
  have c := clique_eq L nodup total s
  have b : bipWidth L s = Nat.card (EIGColorLift.Vertex (Vertex X) (clique L s)) + 1 := by
    unfold bipWidth
    rw [count_eq (uncoloredVertices L s) (uncolored_unique L nodup s) (mem_uncolored L total s)]
  let property (q r : ℕ) : Prop :=
    let G := EIGBipartite.graph (EIGColorLift.graph (palette colors distinct) q) r
    G.Connected ∧ IsVertexTransitive G ∧ G.IsBipartite ∧ NoNontrivialModule G ∧
      (IsEIG G ↔ Pinned A u v 2) ∧ EIGColorLift.Exchanges G 4
  change property (clique L s) (bipWidth L s)
  rw [b, c]
  obtain ⟨conn, trans, bip, prime, eq, fourth⟩ := output_spec colors distinct large trans
  exact ⟨conn, trans, bip, prime, eq, fourth orderFour⟩

def outputWord {X : Type} [DecidableEq X] {s : ℕ} (L : List X) (color : Vertex X → Vertex X → Option (Fin s)) : Word :=
  VIGGraphWord.encode (outputVertices L s) (bipartiteCheck (uncoloredCheck color))

theorem outputWord_correct {X : Type} [Finite X] [Nonempty X] [DecidableEq X] {A : Subgroup (Equiv.Perm X)} {s : ℕ}
    (L : List X) (nodup : L.Nodup) (total : ∀ i, i ∈ L) (indices : Color A ↪ Fin s)
    (test : EIGColorRecognition.PairTest X) (ok : EIGColorRecognition.Correct A test) {u v : X} (distinct : u ≠ v)
    (large : 3 ≤ Nat.card X) (trans : ∀ x y : X, ∃ g ∈ A, g x = y) (orderFour : Pinned A u v 4) :
    let word := outputWord L (compiledColor indices test u v)
    Promise word ∧ (eigLanguage word ↔ Pinned A u v 2) := by
  letI : DecidableEq (Output L s) := Classical.decEq _
  let verts := outputVertices L s
  let enumerate := enumeration verts (output_unique L nodup s) (mem_output L total s)
  let P := palette indices distinct
  let G := graph L P
  let col := compiledColor indices test u v
  let adjacency : Output L s → Output L s → Bool := bipartiteCheck (uncoloredCheck col)
  have decision := bipartiteCheck_correct (r := bipWidth L s) (uncoloredCheck col) (EIGColorLift.graph P (clique L s))
    (uncoloredCheck_correct col P (compiledColor_correct indices test ok distinct))
  have agrees (i j : Fin verts.length) : adjacency (verts.get i) (verts.get j) = true ↔ G.Adj (enumerate i) (enumerate j) := by
    rw [enumeration_get, enumeration_get]
    exact decision _ _
  obtain ⟨conn, trans_, bip, prime, iffEg, pow⟩ := promised L nodup total indices distinct large trans orderFour
  obtain ⟨promise, eig⟩ := EIGGraphWord.encode_spec verts adjacency enumerate G agrees conn trans_ bip prime pow
  exact ⟨promise, eig.trans iffEg⟩

end RSGPaper.EIGOutputEnumeration

end

-- From Work_EIGFormulaWord
section

set_option autoImplicit false

namespace RSGPaper.EIGFormulaWord

open RSGRecognition EIGTransporterGraph EIGFormulaGraph EIGGridReduction EIGGridLabeling
open EIGSourcePin EIGSourceLifts EIGFormulaData EIGPointEnumeration EIGGridWiring

def points (F : Formula) : List (Source F) :=
  allPoints (tapLayout (variableBits F) (rowBits F)) (wires (variableBits F) (rowBits F))

def orbitals (F : Formula) : List (Offdiag (Source F)) :=
  offdiag (tapLayout (variableBits F) (rowBits F)) (wires (variableBits F) (rowBits F))

def pairTest (F : Formula) : EIGColorRecognition.PairTest (Source F) :=
  EIGOrbitDecision.wreathPair (values (data F))

theorem pairTest_correct (F : Formula) : EIGColorRecognition.Correct (group F) (pairTest F) :=
  EIGOrbitDecision.wreathPair_correct (values (data F))

def distinguish (F : Formula) : Color (group F) ↪ Fin ((orbitals F).length + 3) :=
  EIGColorIndex.index (orbitals F) (mem_offdiag _ _) (fun p q => pairTest F p.val q.val)
    (fun p q => pairTest_correct F p.val q.val)

def compile (F : Formula) : Word :=
  EIGOutputEnumeration.outputWord (points F) (EIGOutputDecision.compiledColor (distinguish F) (pairTest F)
    (start _ _ _) (finish (pin (data F))))

theorem compile_correct (F : Formula) : EIGGraphWord.Promise (compile F) ∧ (eigLanguage (compile F) ↔ Satisfiable F) := by
  have built := EIGOutputEnumeration.outputWord_correct (points F) (allPoints_nodup _ _) (mem_allPoints _ _)
    (distinguish F) (pairTest F) (pairTest_correct F) (start_ne_finish (pin (data F)))
    (EIGSourceGraph.points_large (firstSite (variableBits F) (rowBits F)))
    (sourceAction_transitive (values (data F))) (pinned_fourth_grid (data F))
  exact ⟨built.1, built.2.trans ((pinned_grid_iff (data F)).trans (data_correct F))⟩

def unit (sign : Bool) : Clause := fun _ => (0, sign)

def unsatFormula : Formula := [unit false, unit true]

theorem unsatFormula_spec : ¬ Satisfiable unsatFormula := by
  rintro ⟨f, satisfies⟩
  obtain ⟨_, no⟩ := satisfies (unit false) (by simp [unsatFormula])
  obtain ⟨_, yes⟩ := satisfies (unit true) (by simp [unsatFormula])
  exact Bool.false_ne_true (no.symm.trans yes)

def reduce (w : Word) : Word :=
  if VIGSATParser.canonical w then compile (VIGSATParser.toFormula (VIGSATParser.parse w)) else compile unsatFormula

theorem reduce_correct (w : Word) : EIGGraphWord.Promise (reduce w) ∧ (threeSAT w ↔ eigLanguage (reduce w)) := by
  rw [VIGSATParser.threeSAT_iff_canonical]
  by_cases valid : VIGSATParser.canonical w = true
  · rw [reduce, if_pos valid]
    have correct := compile_correct (VIGSATParser.toFormula (VIGSATParser.parse w))
    exact ⟨correct.1, ⟨fun h => correct.2.mpr h.2, fun h => ⟨valid, correct.2.mp h⟩⟩⟩
  · rw [reduce, if_neg valid]
    have correct := compile_correct unsatFormula
    exact ⟨correct.1, ⟨fun h => (valid h.1).elim, fun h => (unsatFormula_spec (correct.2.mp h)).elim⟩⟩

end RSGPaper.EIGFormulaWord

end

-- From Work_EIGOutputSize
section

set_option autoImplicit false

namespace RSGPaper.EIGOutputSize

open RSGRecognition EIGFormulaWord EIGFormulaData EIGGridCircuit EIGFiniteIndices EIGPointEnumeration
open EIGKernel

@[simp] theorem product_length {A B : Type} (a : List A) (b : List B) :
    (List.product a b).length = a.length * b.length := List.length_product a b

theorem gate_count (m r : ℕ) : (gates m r).length = 23 + 5 * ((m + 1) + r) + 6 * (m + 1) := by
  simp [gates, staticGates, positionGates, literalGates, Nat.mul_comm, Nat.add_assoc]
  omega

theorem field_bound (m r : ℕ) :
    FieldCount (GridWidth m r) (((m + 1) + r) * (2 * 2) + 1) (gates m r).length ≤ 50 + 29 * ((m + 1) + r) := by
  rw [gate_count]
  change 19 + (5 * ((m + 1) + r) + (4 * (m + 1) + (2 * (((m + 1) + r) + 1) + 3 * ((m + 1) + 1)))) +
    ((((m + 1) + r) * (2 * 2) + 1) + (2 + (23 + 5 * ((m + 1) + r) + 6 * (m + 1)))) ≤ _
  omega

theorem label_count_bound {k w d z : ℕ} {R : EIGAmbientLabel.Rule w z}
    (T : TapLayout k d) (wires : List (Wire k w)) :
    (localLabels (R := R) T wires).length ≤ 2 ^ FieldCount w d z := by
  unfold localLabels
  exact (List.length_filterMap_le _ _).trans (by simp)

theorem points_bound (F : Formula) :
    (points F).length ≤ 2 ^ 51 * ((8 * (3 * F.length + 1) * (F.length + 1)) ^ 31) := by
  let m := variableBits F
  let r := rowBits F
  let k := (m + 1) + r
  let l := localLabels (R := gridRule m r) (EIGGridReduction.tapLayout m r) (EIGGridWiring.wires m r)
  have lBound : l.length ≤ 2 ^ (50 + 29 * k) :=
    (label_count_bound _ _).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (field_bound m r))
  have count : (points F).length = (2 ^ (k + k) * 2) * l.length := by
    change ((sites k).product l).length = _
    simp [sites]
  rw [count]
  have product := Nat.mul_le_mul_left (2 ^ (k + k) * 2) lBound
  refine product.trans ?_
  calc
    (2 ^ (k + k) * 2) * 2 ^ (50 + 29 * k) = 2 ^ (((k + k) + 1) + (50 + 29 * k)) := by
      rw [pow_add (2 : ℕ) ((k + k) + 1) (50 + 29 * k), pow_succ (2 : ℕ) (k + k)]
    _ = 2 ^ (51 + k * 31) := by
      congr 1
      omega
    _ = 2 ^ 51 * ((2 ^ k) ^ 31) := by rw [pow_add, pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (positions_exponent_bound F) _)

theorem orbital_count (F : Formula) : (orbitals F).length ≤ ((points F).length * 2) ^ 2 := by
  unfold orbitals offdiag
  calc
    _ ≤ ((sides (R := gridRule (variableBits F) (rowBits F)) _ _).product (sides _ _)).length :=
      List.length_filterMap_le _ _
    _ = _ := by simp [sides, points, pow_two]

theorem encoded_length {A : Type} (L : List A) (adj : A → A → Bool) :
    (VIGGraphWord.encode L adj).length = L.length + 1 + L.length ^ 2 := by
  simp [VIGGraphWord.encode, pow_two]
  omega

open EIGOutputEnumeration

theorem references_count : references.length = 26 := by
  simp [references, modLabels, bools]

theorem transporter_count {X : Type} (points : List X) :
    (transporter points).length = 2704 * points.length ^ 2 := by
  simp only [transporter, product_length, references_count, bools, List.length_cons, List.length_nil]
  ring

theorem uncolored_count {X : Type} (points : List X) (s : ℕ) :
    (uncoloredVertices points s).length = (2704 * points.length ^ 2) * clique points s := by
  simp [uncoloredVertices, modLabels, transporter_count]

theorem output_count {X : Type} (points : List X) (s : ℕ) :
    let u := (2704 * points.length ^ 2) * clique points s
    (outputVertices points s).length = 2 * u * (u + 1) := by
  rw [outputVertices, product_length, product_length, List.length_finRange, bipWidth, uncolored_count]
  simp only [bools, List.length_cons, List.length_nil]
  ring

theorem outputWord_length {X : Type} [DecidableEq X] {s : ℕ} (points : List X)
    (colors : EIGTransporterGraph.Vertex X → EIGTransporterGraph.Vertex X → Option (Fin s)) :
    let u := (2704 * points.length ^ 2) * clique points s
    let n := 2 * u * (u + 1)
    (outputWord points colors).length = n + 1 + n ^ 2 := by
  rw [outputWord, encoded_length, output_count]

end RSGPaper.EIGOutputSize

end

-- From Work_EIGRawShape
section

set_option autoImplicit false

namespace RSGPaper.EIGRawShape

open OAI.MetricKMedian.Binary.Automatic EIGNumericRuntime EIGRawData
open VIGSATParser (Clauses toFormula)

theorem copies_length (n : ℕ) (input : List Bool) : (copies n input).length = n * input.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies, ih, Nat.succ_mul, Nat.add_comm]

theorem fieldFuel_length (cs : Clauses) :
    let m := EIGFormulaData.variableBits (toFormula cs)
    let r := EIGFormulaData.rowBits (toFormula cs)
    let k := (m + 1) + r
    (fieldFuel cs).length = EIGFiniteIndices.FieldCount (EIGGridCircuit.GridWidth m r)
      (k * (2 * 2) + 1) (EIGGridCircuit.gates m r).length := by
  simp only [fieldFuel, List.length_append, List.length_replicate, copies_length, position_width,
    literalFuel, List.length_cons, variable_width, EIGOutputSize.gate_count]
  change 50 + 16 * _ + 13 * _ = 19 + (5 * _ + (4 * _ + (2 * (_ + 1) + 3 * (_ + 1)))) +
    (_ * (2 * 2) + 1 + (2 + (23 + 5 * _ + 6 * _)))
  omega

theorem literal_width (cs : Clauses) : (literalFuel cs).length = EIGFormulaData.variableBits (toFormula cs) + 1 := by
  simp [literalFuel, variable_width]

theorem wordWidth_correct (cs : Clauses) : wordWidth cs =
    EIGGridCircuit.GridWidth (EIGFormulaData.variableBits (toFormula cs)) (EIGFormulaData.rowBits (toFormula cs)) := by
  rw [wordWidth, position_width, literal_width]

theorem tapWidth_correct (cs : Clauses) : tapWidth cs =
    ((EIGFormulaData.variableBits (toFormula cs) + 1) + EIGFormulaData.rowBits (toFormula cs)) * (2 * 2) + 1 := by
  rw [tapWidth, position_width]

theorem siteCount_correct (cs : Clauses) : siteCount cs = EIGFiniteIndices.SiteCount (positionFuel cs).length := by
  simp only [siteCount, siteFuel, powerOfTwo_value, List.length_append, List.length_cons, List.length_nil]
  rw [← Nat.add_assoc, pow_succ]

theorem positionCount_correct (cs : Clauses) : positionCount cs = 2 ^ ((positionFuel cs).length + (positionFuel cs).length) := by
  simp [positionCount, powerOfTwo_value]

theorem polynomialBudget_length (cs : Clauses) : (polynomialBudget cs).length = 2 ^ 220 * (cs.length + 1) ^ 64 := by
  simp [polynomialBudget, scaleTwo_length, budgetPower_length]

end RSGPaper.EIGRawShape

end

-- From Work_EIGRawGates
section

set_option autoImplicit false

namespace RSGPaper.EIGRawGates

open OAI.MetricKMedian.Binary.Automatic EIGQuadraticGates EIGGridCircuit EIGRawShape EIGRawData
open VIGSATParser (Clauses toFormula)

def code {w : ℕ} : Gate w → GateCode
  | .and r s t => (0, r.val, s.val, t.val)
  | .xor r s t => (1, r.val, s.val, t.val)
  | .zero r => (2, r.val, 0, 0)

@[simp] theorem fixed_val (k l : ℕ) (i : Fin 19) : (fixed k l i).val = i.val := rfl

@[simp] theorem atPosition_val {k : ℕ} (l : ℕ) (tag : Fin 5) (i : Fin k) :
    (atPosition l tag i).val = positionSlot k tag.val i.val := rfl

@[simp] theorem atLiteral_val {l : ℕ} (k : ℕ) (tag : Fin 4) (i : Fin l) :
    (atLiteral k tag i).val = literalSlot k l tag.val i.val := rfl

@[simp] theorem positionPrefix_val {k : ℕ} (l : ℕ) (tag : Fin 2) (i : Fin (k + 1)) :
    (positionPrefix l tag i).val = positionChain k l tag.val i.val := rfl

@[simp] theorem literalPrefix_val {l : ℕ} (k : ℕ) (tag : Fin 3) (i : Fin (l + 1)) :
    (literalPrefix k tag i).val = literalChain k l tag.val i.val := rfl

theorem checksAtPosition_correct {k : ℕ} (l : ℕ) (i : Fin k) :
    (positionGates l i).map code = checksAtPosition k l i.val := by
  simp [positionGates, checksAtPosition, code, xorGate, andGate]

theorem checksAtLiteral_correct (m r : ℕ) (i : Fin (m + 1)) :
    (literalGates m r i).map code = checksAtLiteral ((m + 1) + r) (m + 1) i.val := by
  simp [literalGates, checksAtLiteral, code, xorGate, andGate]

theorem checksAtAll_correct (m r : ℕ) :
    (staticGates m r).map code = checksAtAll ((m + 1) + r) (m + 1) := by
  simp [staticGates, checksAtAll, code, xorGate, andGate, zeroGate]

theorem checks_correct (cs : Clauses) :
    checks cs = (gates (EIGFormulaData.variableBits (toFormula cs)) (EIGFormulaData.rowBits (toFormula cs))).map code := by
  simp only [checks, position_width, literalFuel, List.length_cons, variable_width, gates,
    List.map_append, List.map_flatMap, checksAtAll_correct]
  congr 1
  · rw [← EIGNumericRuntime.finRange_vals, List.flatMap_map]
    simp only [checksAtPosition_correct, Function.comp_apply]
  · rw [← EIGNumericRuntime.finRange_vals, List.flatMap_map]
    simp only [checksAtLiteral_correct, Function.comp_apply]

end RSGPaper.EIGRawGates

end

-- From Work_EIGNumericBits
section

set_option autoImplicit false

namespace RSGPaper.EIGNumericBits

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open EIGNumericRuntime EIGBinaryAddress EIGSiteChecks EIGCornerMasks EIGFiniteIndices

theorem testBit_value (xs : List Bool) (i : ℕ) : (Word.value xs).testBit i = xs[i]?.getD false := by
  induction xs generalizing i with
  | nil => simp
  | cons b xs ih =>
    cases i with
    | zero =>
      rw [Word.value_cons, Nat.testBit_zero]
      cases b <;> simp
    | succ i =>
      rw [Word.value_cons, Nat.testBit_succ]
      have divided : (b.toNat + 2 * Word.value xs) / 2 = Word.value xs := by
        have bound := toNat_le_one b
        omega
      rw [divided, ih i]
      rfl

theorem testBit_bits (n i : ℕ) : n.testBit i = n.bits[i]?.getD false := by
  simpa only [Word.value_bits] using testBit_value n.bits i

theorem getAddRows (xs ys : List Bool) (i : ℕ) :
    (EIGLinearSolve.addRows xs ys)[i]?.getD false = (xs[i]?.getD false ^^ ys[i]?.getD false) := by
  induction xs generalizing ys i with
  | nil => simp [EIGLinearSolve.addRows]
  | cons x xs ih =>
    cases ys with
    | nil => simp [EIGLinearSolve.addRows]
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ i => exact ih ys i

theorem xor_value (a b : ℕ) : Word.value (EIGLinearSolve.addRows a.bits b.bits) = (a ^^^ b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_value, getAddRows, Nat.testBit_xor, ← testBit_bits, ← testBit_bits]

theorem bitsOf_testBit (n x : ℕ) (i : Fin n) : EIGBinaryAddress.bitsOf n x i = x.testBit i.val := by
  induction n generalizing x with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [EIGBinaryAddress.bitsOf]
    · rw [show (j.succ : Fin (n + 1)).val = j.val + 1 from rfl, Nat.testBit_succ]
      exact ih (x / 2) j

theorem number_testBit (n : ℕ) (xs : Fin n → Bool) (i : Fin n) : (number n xs).testBit i.val = xs i := by
  have inv := congrFun ((equiv n).symm_apply_apply xs) i
  change EIGBinaryAddress.bitsOf n (number n xs) i = _ at inv
  rwa [bitsOf_testBit] at inv

theorem number_xor (n : ℕ) (a b : Fin n → Bool) : number n (fun i => a i ^^ b i) = (number n a ^^^ number n b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases below : i < n
  · let j : Fin n := ⟨i, below⟩
    change (number n _).testBit j.val = ((number n a).testBit j.val ^^ (number n b).testBit j.val)
    rw [number_testBit, number_testBit, number_testBit]
  · have small (bits : Fin n → Bool) : number n bits < 2 ^ i :=
      (number_lt n bits).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt below))
    rw [Nat.testBit_lt_two_pow (small _), Nat.testBit_lt_two_pow (small a), Nat.testBit_lt_two_pow (small b)]
    rfl

theorem positionIndex_add {k : ℕ} (a b : EIGSyndrome.Position k) :
    (EIGFiniteIndices.positionIndex k (a + b)).val =
      ((EIGFiniteIndices.positionIndex k a).val ^^^ (EIGFiniteIndices.positionIndex k b).val) := by
  change number (k + k) (EIGFiniteIndices.positionBits k (a + b)) =
    (number (k + k) (EIGFiniteIndices.positionBits k a) ^^^ number (k + k) (EIGFiniteIndices.positionBits k b))
  rw [← number_xor]
  congr 1
  let lhs := positionBits k (a + b)
  let rhs (i : Fin (k + k)) := positionBits k a i ^^ positionBits k b i
  have low (p : EIGSyndrome.Position k) (i : Fin k) : positionBits k p (i.castAdd k) = toBool (p i).1 :=
    congrFun (literalBits_cornerParts (fun j => toBool (p j).1) (fun j => toBool (p j).2)) i
  have high (p : EIGSyndrome.Position k) (i : Fin k) : positionBits k p (i.natAdd k) = toBool (p i).2 :=
    congrFun (rowBits_cornerParts (fun j => toBool (p j).1) (fun j => toBool (p j).2)) i
  have lo : literalBits lhs = literalBits rhs := by
    funext i
    change positionBits k (a + b) (i.castAdd k) = (positionBits k a (i.castAdd k) ^^ positionBits k b (i.castAdd k))
    rw [low, low, low]
    exact EIGLinearSystem.toBool_add _ _
  have hi : rowBits lhs = rowBits rhs := by
    funext i
    change positionBits k (a + b) (i.natAdd k) = (positionBits k a (i.natAdd k) ^^ positionBits k b (i.natAdd k))
    rw [high, high, high]
    exact EIGLinearSystem.toBool_add _ _
  exact (EIGCornerMasks.cornerParts_parts lhs).symm.trans
    ((congrArg₂ EIGCornerMasks.cornerParts lo hi).trans (EIGCornerMasks.cornerParts_parts rhs))

end RSGPaper.EIGNumericBits

end

-- From Work_EIGRawPositions
section

set_option autoImplicit false

namespace RSGPaper.EIGRawPositions

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open EIGBinaryAddress EIGFiniteIndices EIGNumericBits EIGNumericRuntime EIGSiteChecks EIGCornerMasks
open EIGSyndrome (Position Corner chosenBit)
open QMCNumericRuntime (parser_take_poly)

theorem position_first {k : ℕ} (p : Position k) (j : Fin k) :
    firstBit (positionIndex k p).val j.val = toBool (p j).1 := by
  change (number (k + k) (positionBits k p)).testBit (j.castAdd k).val = _
  rw [number_testBit]
  simp [positionBits, cornerParts]

theorem position_second {k : ℕ} (p : Position k) (j : Fin k) :
    secondBit k (positionIndex k p).val j.val = toBool (p j).2 := by
  change (number (k + k) (positionBits k p)).testBit (j.natAdd k).val = _
  rw [number_testBit]
  exact congrFun (rowBits_cornerParts (fun i => toBool (p i).1) (fun i => toBool (p i).2)) j

theorem powerAt_correct (fuel : List Bool) (i : ℕ) (fits : i ≤ fuel.length) : powerAt fuel i = 2 ^ i := by
  simp [powerAt, powerOfTwo_value, List.length_take, Nat.min_eq_left fits]

theorem number_ofFn (n : ℕ) (a : Fin n → Bool) : number n a = Word.value (List.ofFn a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [number, List.ofFn_succ, Word.value_cons, ih]

theorem value_append (a b : List Bool) : Word.value (a ++ b) = Word.value a + 2 ^ a.length * Word.value b := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, Word.value_cons, ih, List.length_cons, pow_succ]
    ring

theorem corner_number {m r : ℕ} (l : Fin m → Bool) (c : Fin r → Bool) :
    number (m + r) (cornerParts l c) = number m l + 2 ^ m * number r c := by
  have left : (fun i : Fin m => cornerParts l c (i.castLE (Nat.le_add_right m r))) = l := literalBits_cornerParts l c
  have right : (fun i : Fin r => cornerParts l c (i.natAdd m)) = c := rowBits_cornerParts l c
  have split : List.ofFn (cornerParts l c) = List.ofFn l ++ List.ofFn c := by
    rw [List.ofFn_add, left, right]
  simp only [number_ofFn, split, value_append, List.length_ofFn]

theorem map_range {A : Type} (k : ℕ) (f : ℕ → A) : (List.range k).map f = List.ofFn (fun i : Fin k => f i.val) := by
  rw [← finRange_vals, List.map_map]
  simp only [List.finRange, List.map_ofFn, Function.comp_apply]
  rfl

theorem position_words {k : ℕ} (p : Position k) :
    (positionIndex k p).val = Word.value
      (List.ofFn (fun i => toBool (p i).1) ++ List.ofFn (fun i => toBool (p i).2)) := by
  change number (k + k) (cornerParts (fun i => toBool (p i).1) (fun i => toBool (p i).2)) = _
  rw [corner_number, value_append, List.length_ofFn, number_ofFn, number_ofFn]

theorem corner_modal {m r : ℕ} (c : Corner (m + r)) :
    number (m + r) c % (2 ^ m) = number m (literalBits c) ∧
      number (m + r) c / (2 ^ m) = number r (rowBits c) := by
  have lt := number_lt m (literalBits c)
  rw [← cornerParts_parts c, corner_number, literalBits_cornerParts, rowBits_cornerParts]
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
  · have pos : 0 < 2 ^ m := Nat.two_pow_pos m
    rw [Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt lt, zero_add]

theorem siteIndex_value {k : ℕ} (p : Position k) (h : EIGAmbientLabel.Bit) :
    (siteIndex k (p, h)).val = (positionIndex k p).val * 2 + (toBool h).toNat := by
  cases hb : toBool h <;> simp [siteIndex, boolFin, bitBool, finProdFinEquiv, hb] <;> omega

end RSGPaper.EIGRawPositions

end

-- From Work_EIGRawWires
section

set_option autoImplicit false

namespace RSGPaper.EIGRawWires

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open EIGRawGates EIGRawShape EIGRawData EIGNumericRuntime EIGRawPositions EIGSiteChecks
open EIGCornerMasks EIGFiniteIndices
open EIGSyndrome (Position direction mark)
open VIGSATParser (Clauses)

private theorem decideEquivalent {a b : Prop} [Decidable a] [Decidable b] (h : a ↔ b) : decide a = decide b := by
  by_cases yes : a
  · simp [yes, h.mp yes]
  · have no : ¬ b := fun hb => yes (h.mpr hb)
    simp [yes, no]

theorem basis_correct (fuel : List Bool) (i : Fin fuel.length) (side : Bool) :
    basis fuel (i.val, side) = (positionIndex _ (direction i side)).val := by
  have zeros : zeroes fuel = List.ofFn (fun _ : Fin fuel.length => false) := by
    simp [zeroes, List.ofFn_const]
  rw [basis, zeros, oneVector, map_range, position_words]
  cases side
  · apply congrArg Word.value
    congr 1
    · congr 1
      funext j
      by_cases h : j = i
      · subst j; simp [direction, mark]
      · have no : j.val ≠ i.val := fun e => h (Fin.ext e)
        simp [direction, h, no]

    · congr 1
      funext j
      by_cases h : j = i <;> simp [direction, mark, h]
  · apply congrArg Word.value
    congr 1
    · congr 1
      funext j
      by_cases h : j = i <;> simp [direction, mark, h]
    · congr 1
      funext j
      by_cases h : j = i
      · subst j; simp [direction, mark]
      · have no : j.val ≠ i.val := fun e => h (Fin.ext e)
        simp [direction, h, no]

theorem basis_width {k : ℕ} (fuel : List Bool) (shape : fuel.length = k) (i : Fin k) (side : Bool) :
    basis fuel (i.val, side) = (positionIndex k (direction i side)).val := by
  subst k
  exact basis_correct fuel i side

theorem mask_correct {k : ℕ} (f : ℕ → Bool) :
    mask ((List.range k).map f) = (positionIndex k (diagonalMask (fun i => f i.val))).val := by
  rw [mask, map_range, position_words]
  apply congrArg Word.value
  congr 1 <;> congr 1 <;> funext i <;> cases hi : f i.val <;> simp [diagonalMask, hi]

theorem prefixCode_correct {l r : ℕ} (fuel : List Bool) (width : fuel.length = l + r) (i : Fin l) :
    prefixCode fuel i.val = (positionIndex (l + r) (prefixMask r i)).val := by
  rw [prefixCode, width, mask_correct, prefixMask]
  apply congrArg (fun f : Fin (l + r) → Bool => (positionIndex _ (diagonalMask f)).val)
  funext j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · exact (congrFun (literalBits_cornerParts (prefixSelection i) (fun _ => false)) a).symm
  · have off : ¬ (b.natAdd l).val ≤ i.val := by
      change ¬ l + b.val ≤ i.val
      omega
    exact (decide_eq_false_iff_not.mpr off).trans (congrFun (rowBits_cornerParts (prefixSelection i) (fun _ => false)) b).symm

theorem rowCode_correct {l r : ℕ} (fuel : List Bool) (width : fuel.length = l + r) (i : Fin r) :
    rowCode fuel l i.val = (positionIndex (l + r) (rowMask l i)).val := by
  rw [rowCode, oneVector, width, mask_correct, rowMask]
  apply congrArg (fun f : Fin (l + r) → Bool => (positionIndex _ (diagonalMask f)).val)
  funext j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · have off : (a.castAdd r).val ≠ l + i.val := by
      change a.val ≠ _
      omega
    exact (decide_eq_false_iff_not.mpr off).trans
      (congrFun (literalBits_cornerParts (fun _ => false) (singleSelection i)) a).symm
  · have eq : ((b.natAdd l).val = l + i.val) ↔ b = i := by
      change l + b.val = l + i.val ↔ b = i
      rw [Nat.add_left_cancel_iff, Fin.ext_iff]
    exact (decideEquivalent eq).trans (congrFun (rowBits_cornerParts (fun _ => false) (singleSelection i)) b).symm

theorem signCode_correct {m r : ℕ} (fuel : List Bool) (width : fuel.length = (m + 1) + r) :
    signCode fuel = (positionIndex ((m + 1) + r) (signMask m r)).val := by
  rw [signCode, oneVector, width, mask_correct, signMask]
  apply congrArg (fun f : Fin ((m + 1) + r) → Bool => (positionIndex _ (diagonalMask f)).val)
  funext j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · have eq : ((a.castAdd r).val = 0) ↔ a = 0 := by
      change a.val = (0 : Fin (m + 1)).val ↔ a = 0
      exact Fin.ext_iff.symm
    exact (decideEquivalent eq).trans (congrFun (literalBits_cornerParts (singleSelection 0) (fun _ => false)) a).symm
  · have off : (b.natAdd (m + 1)).val ≠ 0 := by
      change m + 1 + b.val ≠ 0
      omega
    exact (decide_eq_false_iff_not.mpr off).trans
      (congrFun (rowBits_cornerParts (singleSelection 0) (fun _ => false)) b).symm

end RSGPaper.EIGRawWires

end

-- From Work_EIGRawCoefficients
section

set_option autoImplicit false

namespace RSGPaper.EIGRawCoefficients

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open EIGBinaryAddress EIGCornerMasks EIGFiniteIndices EIGNumericRuntime EIGNumericBits
open EIGRawPositions EIGRawShape EIGRawData EIGSiteChecks
open EIGLinearSystem (toBool_add)
open EIGSyndrome (Position Pair Corner mark expansion basisTaps)
open VIGSATParser (Clauses toFormula)
open scoped BigOperators

theorem xorFold_bits (xs : List Bool) (start : Bool) :
    xs.foldl (fun x y => x ^^ y) start = toBool (fromBool start + (xs.map fromBool).sum) := by
  induction xs generalizing start with
  | nil => simp
  | cons b xs ih =>
    rw [List.foldl_cons, ih]
    have l : fromBool (start ^^ b) = fromBool start + fromBool b := by
      apply toBool_injective
      simp [toBool_add]
    rw [l, List.map_cons, List.sum_cons, add_assoc]

theorem corner_sum (cs : Clauses) {k : ℕ} (width : (positionFuel cs).length = k)
    (g : ℕ → Bool) (f : Corner k → EIGAmbientLabel.Bit)
    (agrees : ∀ c, fromBool (g (number k c)) = f c) :
    xorSum ((corners cs).map g) = toBool (∑ c, f c) := by
  unfold xorSum corners
  rw [xorFold_bits, fromBool_false, zero_add, powerOfTwo_value, width]
  apply congrArg toBool
  rw [← finRange_vals, List.map_map, List.map_map]
  simp only [List.finRange, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  have reindex := Equiv.sum_comp (equiv k) (fun i => fromBool (g i.val))
  rw [← reindex]
  simp only [equiv_apply_val, agrees]

theorem incidence_correct (cs : Clauses)
    (c : Corner ((EIGFormulaData.variableBits (toFormula cs) + 1) + EIGFormulaData.rowBits (toFormula cs))) :
    fromBool (incidence cs (number _ c)) = EIGGridReduction.values (EIGFormulaData.data (toFormula cs)) c := by
  unfold incidence EIGGridReduction.values EIGGridSemantics.dataGrid
  rw [powerOfTwo_value, literalFuel, List.length_cons, variable_width]
  let m := EIGFormulaData.variableBits (toFormula cs)
  let r := EIGFormulaData.rowBits (toFormula cs)
  change fromBool (dataBit cs (number (m + 1 + r) c / (2 ^ (m + 1)))
    (number (m + 1 + r) c % (2 ^ (m + 1)) / 2)
    (decide (number (m + 1 + r) c % (2 ^ (m + 1)) % 2 = 1))) = _
  rw [(corner_modal c).1, (corner_modal c).2]
  have high : number _ (literalBits c) / 2 = number _ (EIGGridSemantics.high (literalBits c)) := by
    rw [number]
    have lo := toNat_le_one (literalBits c 0)
    unfold EIGGridSemantics.high
    omega
  have low : decide (number _ (literalBits c) % 2 = 1) = literalBits c 0 := by
    simpa only [Nat.testBit_zero, Fin.val_zero] using number_testBit _ (literalBits c) 0
  rw [high, low]
  exact congrArg fromBool (dataBit_correct cs ((equiv r) (rowBits c))
    ((equiv m) (EIGGridSemantics.high (literalBits c))) (literalBits c 0))

theorem pairSupport_correct {k : ℕ} (p : Position k) (c : Corner k) (i : Fin k) :
    pairSupport k (positionIndex k p).val (number k c) i.val = true ↔ p i = 0 ∨ p i = mark (c i) := by
  rw [pairSupport, position_first p i, position_second p i, number_testBit k c i]
  have check : ∀ (x : Pair) (b : Bool), ((!toBool x.1 && !toBool x.2) ||
      ((toBool x.1 == !b) && (toBool x.2 == b))) = true ↔ x = 0 ∨ x = mark b := by decide
  exact check (p i) (c i)

theorem support_correct {k : ℕ} (fuel : List Bool) (width : fuel.length = k) (p : Position k) (c : Corner k) :
    support fuel (positionIndex k p).val (number k c) = true ↔ ∀ i, p i = 0 ∨ p i = mark (c i) := by
  subst k
  rw [support, List.all_eq_true]
  constructor
  · intro all i
    exact (pairSupport_correct p c i).mp (all i.val (List.mem_range.mpr i.isLt))
  · intro all i mem
    exact (pairSupport_correct p c ⟨i, List.mem_range.mp mem⟩).mpr (all ⟨i, List.mem_range.mp mem⟩)

theorem coefficient_correct (cs : Clauses)
    (p : Position ((EIGFormulaData.variableBits (toFormula cs) + 1) + EIGFormulaData.rowBits (toFormula cs))) :
    coefficient cs (positionIndex _ p).val = toBool (expansion (EIGGridReduction.values (EIGFormulaData.data (toFormula cs))) p) := by
  unfold coefficient expansion
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply corner_sum cs (position_width cs)
  intro c
  have read := incidence_correct cs c
  rw [EIGSyndrome.cornerTerm_formula]
  by_cases ok : ∀ i, p i = 0 ∨ p i = mark (c i)
  · rw [if_pos ok, mul_one, (support_correct _ (position_width cs) p c).mpr ok, Bool.and_true]
    exact read
  · have no : support (positionFuel cs) (positionIndex _ p).val (number _ c) = false := by
      apply Bool.eq_false_iff.mpr
      exact fun h => ok ((support_correct _ (position_width cs) p c).mp h)
    rw [if_neg ok, mul_zero, no, Bool.and_false, fromBool_false]

end RSGPaper.EIGRawCoefficients

end

-- From Work_EIGSparseEquations
section

set_option autoImplicit false

namespace RSGPaper.EIGSparseEquations

open OAI.MetricKMedian.Binary.Automatic
open EIGAmbientLabel EIGLinearSystem EIGSiteChecks EIGRawCoefficients

def slot (n i : ℕ) : Bits n →ₗ[Bit] Bit :=
  if bound : i < n then LinearMap.proj ⟨i, bound⟩ else 0

def form (n : ℕ) (indices : List ℕ) : Bits n →ₗ[Bit] Bit := (indices.map (slot n)).sum

def equation (n : ℕ) (r : SparseRow) : Equation n := (form n r.1, fromBool r.2)

theorem slot_basis {n : ℕ} (j : ℕ) (i : Fin n) : slot n j (basis i) = fromBool (decide (j = i.val)) := by
  unfold slot
  split
  · rename_i bound
    by_cases same : j = i.val
    · subst j
      simp [basis]
    · have other : (⟨j, bound⟩ : Fin n) ≠ i := fun eq => same (congrArg Fin.val eq)
      simp [basis, Pi.single_eq_of_ne other, same]
  · rename_i outside
    have other : j ≠ i.val := fun eq => outside (eq.symm ▸ i.isLt)
    simp [other]

theorem form_basis {n : ℕ} (indices : List ℕ) (i : Fin n) :
    toBool (form n indices (basis i)) = coefficient indices i.val := by
  unfold coefficient xorSum
  rw [xorFold_bits, fromBool_false, zero_add, List.map_map]
  apply congrArg toBool
  induction indices with
  | nil => rfl
  | cons j more ih =>
    change slot n j (basis i) + form n more (basis i) = _
    rw [slot_basis, ih]
    rfl

theorem dense_eq_row (fuel : List Bool) (r : SparseRow) : dense fuel r = row (equation fuel.length r) := by
  unfold dense row equation
  apply Prod.ext
  · rw [← EIGNumericRuntime.finRange_vals, List.map_map]
    simp only [List.finRange, List.map_ofFn, form_basis]
    rfl
  · exact (toBool_fromBool _).symm

theorem run_correct (fuel : List Bool) (rows : List SparseRow) :
    run fuel rows = true ↔ ∃ x : Bits fuel.length, ∀ r ∈ rows, form fuel.length r.1 x = fromBool r.2 := by
  unfold run
  have compiler : dense fuel = row ∘ equation fuel.length := funext (dense_eq_row fuel)
  rw [compiler, ← List.map_map, ← solve, solve_correct]
  constructor
  · rintro ⟨x, all⟩
    exact ⟨x, fun r member => all _ (List.mem_map_of_mem member)⟩
  · rintro ⟨x, all⟩
    refine ⟨x, ?_⟩
    intro e member
    obtain ⟨r, inside, rfl⟩ := List.mem_map.mp member
    exact all r inside

theorem form_apply (n : ℕ) (indices : List ℕ) (x : Bits n) :
    form n indices x = (indices.map fun i => if hi : i < n then x ⟨i, hi⟩ else 0).sum := by
  induction indices with
  | nil => rfl
  | cons i more ih =>
    change slot n i x + form n more x = _
    rw [ih, List.map_cons, List.sum_cons]
    unfold slot
    split <;> rfl

end RSGPaper.EIGSparseEquations

end

-- From Work_EIGRawKernel
section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace RSGPaper.EIGRawKernel

open OAI.MetricKMedian.Binary.Automatic
open EIGRawData EIGRawShape EIGRawGates EIGRawWires EIGSparseEquations
open EIGNumericRuntime EIGNumericBits
open VIGSATParser (Clauses)

theorem tapFuel_length (cs : Clauses) : (tapFuel cs).length = tapWidth cs := by
  simp [tapFuel, tapWidth, copies_length, Nat.mul_comm]

end RSGPaper.EIGRawKernel

end

-- From Work_EIGRawWiresCorrect
section

set_option autoImplicit false

namespace RSGPaper.EIGRawWiresCorrect

open EIGAmbientLabel EIGKernel EIGRawWires EIGRawPositions
open EIGRawGates EIGGridWiring EIGGridCircuit EIGAddressWires EIGFiniteIndices
open EIGSyndrome (Position chosenBit chosenBit_mark direction mark)
open EIGNumericRuntime (finRange_vals)
open VIGSATParser (Clauses toFormula)

structure Matches {k w : ℕ} (raw : WireCode) (typed : Wire k w) where
  offset : raw.1 = (positionIndex k typed.offset).val
  left : List (Fin w)
  right : List (Fin w)
  left_eq : raw.2.1 = left.map Fin.val
  right_eq : raw.2.2 = right.map Fin.val
  test : ∀ (a b : Bits w), (left.map a).sum + (right.map b).sum = typed.test (a, b)

def matchesRead {k w : ℕ} (p : Position k) (l r : Fin w) :
    Matches ((positionIndex k p).val, [l.val], [r.val]) (readWire p l r) :=
  ⟨rfl, [l], [r], rfl, rfl, fun a b => by change (a l + 0) + (b r + 0) = a l + b r; simp⟩

theorem basisBit {k : ℕ} (step target : Fin k × Bool) :
    bitAt (direction step.1 step.2) target =
      if step.1 = target.1 ∧ step.2 = target.2 then 1 else 0 := by
  by_cases pos : step.1 = target.1
  · simp [bitAt, direction, pos, chosenBit_mark, eq_comm]
  · have backward : target.1 ≠ step.1 := Ne.symm pos
    cases h : target.2 <;> simp [bitAt, direction, pos, backward, chosenBit, h]

def marker_matches (m r : ℕ) (fuel : List Bool) (size : fuel.length = (m + 1) + r)
    (step : Fin ((m + 1) + r) × Bool) :
    Matches (rawMarker fuel (step.1.val, step.2)) (markerWire m r step) := by
  simp only [rawMarker, basis_width fuel size, markerWire]
  exact matchesRead (direction step.1 step.2) (marker ((m + 1) + r) (m + 1)) (marker ((m + 1) + r) (m + 1))

def address_matches (m r : ℕ) (fuel : List Bool) (size : fuel.length = (m + 1) + r)
    (step target : Fin ((m + 1) + r) × Bool) :
    Matches (rawAddress fuel (step.1.val, step.2) (target.1.val, target.2)) (addrWire m r step target) := by
  let addr := address (m + 1) target
  let markSlot := marker ((m + 1) + r) (m + 1)
  have addrVal : addr.val = positionSlot fuel.length target.2.toNat target.1.val := by
    cases h : target.2 <;> simp [addr, address, h, size]
  have affine : (decide (step.1.val = target.1.val) && (step.2 == target.2)) =
      decide (step.1 = target.1 ∧ step.2 = target.2) := by
    cases step.2 <;> cases target.2 <;> simp [Fin.ext_iff]
  simp only [rawAddress, basis_width fuel size, ← addrVal, affine, addrWire, basisBit]
  by_cases h : step.1 = target.1 ∧ step.2 = target.2
  · simp only [h]
    refine ⟨rfl, [addr, markSlot], [addr], rfl, rfl, ?_⟩
    intro a b
    change (a addr + (a markSlot + 0)) + (b addr + 0) = a addr + b addr + 1 * a markSlot
    simp only [add_zero, one_mul]
    abel
  · simp only [h, decide_false, Bool.false_eq_true]
    refine ⟨rfl, [addr], [addr], rfl, rfl, ?_⟩
    intro a b
    change (a addr + 0) + (b addr + 0) = a addr + b addr + 0 * a markSlot
    simp

def copy_matches (m r : ℕ) (fuel : List Bool) (size : fuel.length = (m + 1) + r) (j : Fin (m + 1)) :
    Matches (rawCopy fuel (m + 1) j.val) (predWire m r j) := by
  simp only [rawCopy, prefixCode_correct fuel size, size, predWire]
  exact matchesRead (EIGCornerMasks.prefixMask r j) (EIGGridCircuit.read ((m + 1) + r) j) (seen ((m + 1) + r) (m + 1))

def row_matches (m r : ℕ) (fuel : List Bool) (size : fuel.length = (m + 1) + r) (j : Fin r) :
    Matches (rawRow fuel (m + 1) j.val) (rowWire m r j) := by
  simp only [rawRow, rowCode_correct fuel size, rowWire]
  exact matchesRead (EIGCornerMasks.rowMask (m + 1) j) (assignment ((m + 1) + r) (m + 1)) (assignment ((m + 1) + r) (m + 1))

def sign_matches (m r : ℕ) (fuel : List Bool) (size : fuel.length = (m + 1) + r) :
    Matches (rawSign fuel) (signWire m r) := by
  simp only [rawSign, signCode_correct fuel size, signWire]
  exact matchesRead (EIGCornerMasks.signMask m r) (assignment ((m + 1) + r) (m + 1)) (assignment ((m + 1) + r) (m + 1))

private theorem map₂ {A B C : Type} (f : A → B) (g : A → C) {rel : B → C → Prop}
    (h : ∀ i, rel (f i) (g i)) (xs : List A) : List.Forall₂ rel (xs.map f) (xs.map g) := by
  induction xs with
  | nil => exact .nil
  | cons i xs ih => exact .cons (h i) ih

private theorem append₂ {A B : Type} {rel : A → B → Prop} {xs ys zs ws}
    (left : List.Forall₂ rel xs ys) (right : List.Forall₂ rel zs ws) :
    List.Forall₂ rel (xs ++ zs) (ys ++ ws) := by
  induction left with
  | nil => exact right
  | cons head _ ih => exact .cons head ih

private theorem flatMap₂ {A B C : Type} (f : A → List B) (g : A → List C) {rel : B → C → Prop}
    (h : ∀ i, List.Forall₂ rel (f i) (g i)) (xs : List A) : List.Forall₂ rel (xs.flatMap f) (xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons i xs ih => exact append₂ (h i) ih

def coordCode {k : ℕ} (d : Fin k × Bool) : Coordinate := (d.1.val, d.2)

theorem coordinates_correct (fuel : List Bool) (k : ℕ) (size : fuel.length = k) :
    coordinates fuel = (directions k).map coordCode := by
  rw [coordinates, size, ← finRange_vals, directions, List.map_flatMap, List.product]
  simp only [List.flatMap_map, List.map_cons, List.map_nil, coordCode]

theorem all_matches (cs : Clauses) :
    let m := EIGFormulaData.variableBits (toFormula cs)
    let r := EIGFormulaData.rowBits (toFormula cs)
    List.Forall₂ (fun raw typed => Nonempty (Matches raw typed)) (wireCodes cs) (wires m r) := by
  let m := EIGFormulaData.variableBits (toFormula cs)
  let r := EIGFormulaData.rowBits (toFormula cs)
  let k := (m + 1) + r
  let fuel := EIGRawData.positionFuel cs
  have size : fuel.length = k := EIGRawData.position_width cs
  have l : (EIGRawShape.literalFuel cs).length = m + 1 := EIGRawShape.literal_width cs
  have rows : (EIGRawData.rowFuel cs).length = r := EIGRawData.row_width cs
  change List.Forall₂ _ (wireCodes cs) (wires m r)
  unfold wireCodes wires
  simp only [l, rows, ← finRange_vals, coordinates_correct (EIGRawData.positionFuel cs) k size, List.map_map, List.flatMap_map]
  let rel (a : WireCode) (b : Wire k (GridWidth m r)) := Nonempty (Matches a b)
  have one := map₂ (rel := rel) _ _ (fun j => ⟨marker_matches m r fuel size j⟩) (directions k)
  have two := flatMap₂ (rel := rel) _ _ (fun j => map₂ _ _ (fun i => ⟨address_matches m r fuel size j i⟩) (directions k)) (directions k)
  have three := map₂ (rel := rel) _ _ (fun j => ⟨copy_matches m r fuel size j⟩) (List.finRange (m + 1))
  have four := map₂ (rel := rel) _ _ (fun j => ⟨row_matches m r fuel size j⟩) (List.finRange r)
  exact append₂ (append₂ (append₂ (append₂ one two) three) four) (.cons ⟨sign_matches m r fuel size⟩ .nil)

end RSGPaper.EIGRawWiresCorrect

end

-- From Work_EIGRawLabelCode
section

set_option autoImplicit false

namespace RSGPaper.EIGRawLabelCode

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open EIGAmbientLabel EIGLabelBits EIGFiniteIndices EIGPointEnumeration
open EIGNumericBits EIGRawPositions EIGSiteChecks

@[simp] theorem field_bitIndex {w d z : ℕ} (i : Fin w) :
    (fieldIndex w d z (bitField i)).val = i.val := rfl

@[simp] theorem field_tapIndex {w d z : ℕ} (i : Fin d) :
    (fieldIndex w d z (tapField i)).val = w + i.val := rfl

@[simp] theorem field_lowIndex (w d z : ℕ) : (fieldIndex w d z lowField).val = w + d := by
  change w + (d + 0) = _
  rw [add_zero]

@[simp] theorem field_highIndex (w d z : ℕ) : (fieldIndex w d z highField).val = w + d + 1 := by
  change w + (d + 1) = _
  omega

@[simp] theorem field_flagIndex {w d z : ℕ} (i : Fin z) :
    (fieldIndex w d z (flagField i)).val = w + d + 2 + i.val := by
  change w + (d + (2 + i.val)) = _
  omega

theorem label_read {w d z : ℕ} {R : Rule w z} (a : Label R d) (f : Field w d z) :
    (labelIndex R d a).val.testBit (fieldIndex w d z f).val = toBool (read a f) := by
  change (EIGBinaryAddress.number (FieldCount w d z) (labelBits R d a)).testBit (fieldIndex w d z f).val = _
  rw [number_testBit]
  change bitBool (read a ((fieldIndex w d z).symm (fieldIndex w d z f))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem label_pack {w d z : ℕ} {R : Rule w z} (a : Label R d) (value : ℕ → Bool)
    (check : ∀ f : Field w d z, value (fieldIndex w d z f).val = toBool (read a f)) :
    Word.value ((List.range (FieldCount w d z)).map value) = (labelIndex R d a).val := by
  change _ = EIGBinaryAddress.number (FieldCount w d z) (labelBits R d a)
  rw [number_ofFn, ← EIGNumericRuntime.finRange_vals, List.map_map]
  apply congrArg Word.value
  simp only [List.finRange, List.map_ofFn, Function.comp_apply]
  congr 1
  funext i
  have h := check ((fieldIndex w d z).symm i)
  rwa [Equiv.apply_symm_apply] at h

end RSGPaper.EIGRawLabelCode

end

-- From Work_EIGLabelCoordinates
section

set_option autoImplicit false

namespace RSGPaper.EIGLabelCoordinates

open EIGAmbientLabel EIGLabelBits

theorem y_add_high (a b : ZMod 4) (e : Bit) :
    highBit (a + b + twiceBit e) = highBit a + highBit b + parity a * parity b + e := by
  revert a b e
  decide

theorem y_inverse_parity (a : ZMod 4) (e : Bit) : parity (-a - twiceBit e) = parity a := by
  revert a e
  decide

theorem y_inverse_high (a : ZMod 4) (e : Bit) : highBit (-a - twiceBit e) = highBit a + parity a + e := by
  revert a e
  decide

variable {w d z : ℕ} {R : Rule w z}

@[simp] theorem mul_high (a b : Label R d) : highBit (a * b).y =
    highBit a.y + highBit b.y + parity a.y * parity b.y + R.output.value a.bits b.bits :=
  y_add_high a.y b.y (R.output.value a.bits b.bits)

@[simp] theorem inv_bits (a : Label R d) : (a⁻¹).bits = a.bits := rfl

@[simp] theorem inv_tap (a : Label R d) : (a⁻¹).tap = a.tap := rfl

@[simp] theorem inv_parity (a : Label R d) : parity (a⁻¹).y = parity a.y :=
  y_inverse_parity a.y (R.output.value a.bits a.bits)

@[simp] theorem inv_high (a : Label R d) : highBit (a⁻¹).y =
    highBit a.y + parity a.y + R.output.value a.bits a.bits :=
  y_inverse_high a.y (R.output.value a.bits a.bits)

@[simp] theorem inv_flags (a : Label R d) : (a⁻¹).flags = a.flags + R.flags.value a.bits a.bits := rfl

end RSGPaper.EIGLabelCoordinates

end

-- From Work_EIGRawLabelOps
section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace RSGPaper.EIGRawLabelOps

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open EIGRawGates EIGRawShape EIGRawLabelCode EIGLabelCoordinates
open EIGAmbientLabel EIGLabelBits EIGFiniteIndices EIGPointEnumeration EIGQuadraticGates EIGSiteChecks
open EIGNumericRuntime EIGNumericBits
open EIGLinearSystem (toBool_add)
open VIGSATParser (Clauses toFormula)

abbrev M (cs : Clauses) := EIGFormulaData.variableBits (toFormula cs)
abbrev Rows (cs : Clauses) := EIGFormulaData.rowBits (toFormula cs)
abbrev K (cs : Clauses) := (M cs + 1) + Rows cs
abbrev W (cs : Clauses) := EIGGridCircuit.GridWidth (M cs) (Rows cs)
abbrev D (cs : Clauses) := K cs * (2 * 2) + 1
abbrev Z (cs : Clauses) := (EIGGridCircuit.gates (M cs) (Rows cs)).length
abbrev RuleFor (cs : Clauses) := EIGGridCircuit.gridRule (M cs) (Rows cs)
abbrev Labels (cs : Clauses) := Label (RuleFor cs) (D cs)

def label (cs : Clauses) (a : Labels cs) : ℕ := (labelIndex (RuleFor cs) (D cs) a).val

theorem lowIndex_correct (cs : Clauses) : lowIndex cs = W cs + D cs := by
  rw [lowIndex, wordWidth_correct, tapWidth_correct]

theorem bits_read (cs : Clauses) (a : Labels cs) (i : Fin (W cs)) : (label cs a).testBit i.val = toBool (a.bits i) :=
  label_read a (bitField i)

theorem tap_read (cs : Clauses) (a : Labels cs) (i : Fin (D cs)) :
    (label cs a).testBit (W cs + i.val) = toBool (a.tap i) := label_read a (tapField i)

theorem low_read (cs : Clauses) (a : Labels cs) : (label cs a).testBit (lowIndex cs) = toBool (parity a.y) := by
  rw [lowIndex_correct, ← field_lowIndex (W cs) (D cs) (Z cs)]
  exact label_read a lowField

theorem high_read (cs : Clauses) (a : Labels cs) : (label cs a).testBit (lowIndex cs + 1) = toBool (highBit a.y) := by
  rw [lowIndex_correct, ← field_highIndex (W cs) (D cs) (Z cs)]
  exact label_read a highField

theorem flag_read (cs : Clauses) (a : Labels cs) (i : Fin (Z cs)) :
    (label cs a).testBit (lowIndex cs + 2 + i.val) = toBool (a.flags i) := by
  rw [lowIndex_correct, ← field_flagIndex (w := W cs) (d := D cs) i]
  exact label_read a (flagField i)

theorem evaluateGate_correct (cs : Clauses) (a b : Labels cs) (g : Gate (W cs)) :
    evaluateGate (label cs a) (label cs b) (code g) =
      toBool (gateValue (EIGGridCircuit.marker (K cs) (M cs + 1)) g a.bits b.bits) := by
  let marker := EIGGridCircuit.marker (K cs) (M cs + 1)
  have c : (label cs a).testBit 0 = toBool (a.bits marker) := bits_read cs a marker
  cases g <;> simp [evaluateGate, code, gateValue, c, marker, bits_read cs a, bits_read cs b, toBool_add, toBool_and]

theorem evalOutput_correct (cs : Clauses) (a b : Labels cs) :
    evalOutput (label cs a) (label cs b) = toBool ((RuleFor cs).output.value a.bits b.bits) := by
  let c := EIGGridCircuit.marker (K cs) (M cs + 1)
  let o := EIGGridCircuit.output (K cs) (M cs + 1)
  change ((label cs a).testBit c.val && (label cs b).testBit o.val) = toBool (a.bits c * b.bits o)
  rw [bits_read, bits_read, toBool_and]

theorem flagCorrection_correct (cs : Clauses) (a b : Labels cs) (i : Fin (Z cs)) :
    flagCorrection cs (label cs a) (label cs b) i.val = toBool ((RuleFor cs).flags.value a.bits b.bits i) := by
  unfold flagCorrection
  rw [checks_correct]
  simp only [List.getElem?_map, List.getElem?_eq_getElem i.isLt, Option.map_some, Option.getD_some]
  exact evaluateGate_correct cs a b _

theorem label_injective (cs : Clauses) : Function.Injective (label cs) :=
  fun _ _ h => (labelIndex (RuleFor cs) (D cs)).injective (Fin.ext h)

theorem times_correct (cs : Clauses) (a b : Labels cs) :
    times cs (label cs a) (label cs b) = label cs (a * b) := by
  unfold times fieldCount
  rw [fieldFuel_length]
  apply label_pack
  intro field
  have low := lowIndex_correct cs
  rcases field with i | i | side | i
  · change mulBit cs (label cs a) (label cs b) (fieldIndex (W cs) (D cs) (Z cs) (bitField i)).val =
      toBool ((a * b).bits i)
    have below : i.val ≤ lowIndex cs := by rw [low]; exact i.isLt.le.trans (Nat.le_add_right _ _)
    simp [mulBit, below, bits_read cs a i, bits_read cs b i, toBool_add]
  · change mulBit cs (label cs a) (label cs b) (fieldIndex (W cs) (D cs) (Z cs) (tapField i)).val =
      toBool ((a * b).tap i)
    have below : W cs + i.val ≤ lowIndex cs := by rw [low]; exact Nat.add_le_add_left i.isLt.le _
    simp [mulBit, below, tap_read cs a i, tap_read cs b i, toBool_add]
  · cases side
    · change mulBit cs (label cs a) (label cs b) (fieldIndex (W cs) (D cs) (Z cs) lowField).val = toBool (parity (a * b).y)
      rw [field_lowIndex, ← low]
      simp [mulBit, low_read, toBool_add]
    · change mulBit cs (label cs a) (label cs b) (fieldIndex (W cs) (D cs) (Z cs) highField).val = toBool (highBit (a * b).y)
      rw [field_highIndex, ← low]
      have above : ¬ lowIndex cs + 1 ≤ lowIndex cs := by omega
      simp only [mulBit, if_neg above, if_true, mul_high, low_read, high_read, evalOutput_correct, toBool_add, toBool_and]
  · change mulBit cs (label cs a) (label cs b) (fieldIndex (W cs) (D cs) (Z cs) (flagField i)).val = toBool ((a * b).flags i)
    rw [field_flagIndex, ← low]
    have above : ¬ lowIndex cs + 2 + i.val ≤ lowIndex cs := by omega
    have beyond : lowIndex cs + 2 + i.val ≠ lowIndex cs + 1 := by omega
    have offset : lowIndex cs + 2 + i.val - (lowIndex cs + 2) = i.val := by omega
    simp [mulBit, above, beyond, offset, flag_read, flagCorrection_correct, toBool_add]

theorem inverse_correct (cs : Clauses) (a : Labels cs) : inverse cs (label cs a) = label cs a⁻¹ := by
  unfold inverse fieldCount
  rw [fieldFuel_length]
  apply label_pack
  intro field
  have low := lowIndex_correct cs
  rcases field with i | i | side | i
  · change invBit cs (label cs a) (fieldIndex (W cs) (D cs) (Z cs) (bitField i)).val = toBool ((a⁻¹).bits i)
    have below : i.val ≤ lowIndex cs := by rw [low]; exact i.isLt.le.trans (Nat.le_add_right _ _)
    simp [invBit, below, bits_read cs a i]
  · change invBit cs (label cs a) (fieldIndex (W cs) (D cs) (Z cs) (tapField i)).val = toBool ((a⁻¹).tap i)
    have below : W cs + i.val ≤ lowIndex cs := by rw [low]; exact Nat.add_le_add_left i.isLt.le _
    simp [invBit, below, tap_read cs a i]
  · cases side
    · change invBit cs (label cs a) (fieldIndex (W cs) (D cs) (Z cs) lowField).val = toBool (parity (a⁻¹).y)
      rw [field_lowIndex, ← low]
      simp [invBit, low_read]
    · change invBit cs (label cs a) (fieldIndex (W cs) (D cs) (Z cs) highField).val = toBool (highBit (a⁻¹).y)
      rw [field_highIndex, ← low]
      have above : ¬ lowIndex cs + 1 ≤ lowIndex cs := by omega
      simp [invBit, above, low_read, high_read, evalOutput_correct, toBool_add]
  · change invBit cs (label cs a) (fieldIndex (W cs) (D cs) (Z cs) (flagField i)).val = toBool ((a⁻¹).flags i)
    rw [field_flagIndex, ← low]
    have above : ¬ lowIndex cs + 2 + i.val ≤ lowIndex cs := by omega
    have beyond : lowIndex cs + 2 + i.val ≠ lowIndex cs + 1 := by omega
    have offset : lowIndex cs + 2 + i.val - (lowIndex cs + 2) = i.val := by omega
    simp [invBit, above, beyond, offset, flag_read, flagCorrection_correct, toBool_add]

end RSGPaper.EIGRawLabelOps

end

-- From Work_EIGRawRowsCorrect
section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace RSGPaper.EIGRawRowsCorrect

open EIGRawKernel EIGRawLabelOps EIGRawLabelCode EIGRawShape EIGRawPositions
open EIGRawWiresCorrect EIGFiniteIndices EIGAmbientLabel EIGLabelBits EIGKernel
open EIGKernelEquations EIGSparseEquations EIGLinearSystem EIGNumericBits EIGSiteChecks
open EIGSyndrome (Position direction)
open VIGSATParser (Clauses)

abbrev Size (cs : Clauses) := KernelSize (K cs) (W cs) (D cs) (Z cs)
abbrev Fields (cs : Clauses) := Field (W cs) (D cs) (Z cs)

def site (cs : Clauses) (i : Site (K cs)) : ℕ := (siteIndex (K cs) i).val
def pos (cs : Clauses) (p : Position (K cs)) : ℕ := (positionIndex (K cs) p).val
def field (cs : Clauses) (f : Fields cs) : ℕ := (fieldIndex (W cs) (D cs) (Z cs) f).val

theorem kernelSize_correct (cs : Clauses) : kernelSize cs = Size cs := by
  rw [kernelSize, siteCount_correct, EIGRawData.position_width, fieldCount, fieldFuel_length]

theorem columnFuel_correct (cs : Clauses) : (columnFuel cs).length = Size cs := by
  simp [columnFuel, kernelSize_correct]

theorem column_correct (cs : Clauses) (i : Site (K cs)) (f : Fields cs) :
    column cs (site cs i) (field cs f) = (kernelIndex (K cs) (W cs) (D cs) (Z cs) (i, f)).val := by
  rw [column, fieldCount, fieldFuel_length]
  rfl

theorem slot_column (cs : Clauses) (i : Site (K cs)) (f : Fields cs) :
    slot (Size cs) (column cs (site cs i) (field cs f)) = coord i f := by
  rw [column_correct, slot, dif_pos (Fin.isLt _)]
  rfl

theorem form_column (cs : Clauses) (i : Site (K cs)) (fs : List (Fields cs)) :
    form (Size cs) ((fs.map (field cs)).map (column cs (site cs i))) = (fs.map (coord i)).sum := by
  simp only [form, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro f _
  exact slot_column cs i f

theorem shiftSite_correct (cs : Clauses) (p a : Position (K cs)) (h : Bit) :
    shiftSite (site cs (p, h)) (pos cs a) = site cs (p + a, h) := by
  unfold shiftSite site pos
  rw [siteIndex_value, siteIndex_value, positionIndex_add]
  have bound : (toBool h).toNat < 2 := by cases toBool h <;> decide
  have first : ((positionIndex (K cs) p).val * 2 + (toBool h).toNat) / 2 = (positionIndex _ p).val := by omega
  have second : ((positionIndex (K cs) p).val * 2 + (toBool h).toNat) % 2 = (toBool h).toNat := by omega
  rw [first, second]
  omega

theorem pos_zero (cs : Clauses) : pos cs 0 = 0 := by
  have empty (n : ℕ) : OAI.MetricKMedian.Binary.Word.value (List.replicate n false) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]
  unfold pos
  rw [position_words, value_append]
  simp [List.ofFn_const, empty]

theorem tapOffset_correct (cs : Clauses) (t : Fin (D cs)) :
    tapOffset cs t.val = pos cs ((EIGTapLayout.layout (K cs)).offset t) := by
  refine Fin.cases ?_ (fun i => ?_) t
  · simpa only [tapOffset, Fin.val_zero, if_true, EIGTapLayout.layout, EIGTapLayout.offset,
      Fin.cases_zero] using (pos_zero cs).symm
  · let u := EIGTapLayout.rectangleSlot (K cs) i
    have val : i.val = u.2.2.val + 2 * u.2.1.val + 4 * u.1.val := by
      have h := (EIGTapLayout.rectangleSlot (K cs)).symm_apply_apply i
      have eq := congrArg Fin.val h
      change (u.2.2.val + 2 * u.2.1.val + (2 * 2) * u.1.val) = i.val at eq
      omega
    have first := u.2.1.isLt
    have second := u.2.2.isLt
    have j : i.val / 4 = u.1.val := by omega
    have a : i.val / 2 % 2 = u.2.1.val := by omega
    have b : i.val % 2 = u.2.2.val := by omega
    change tapOffset cs (i.val + 1) =
      pos cs ((if u.2.1 = 0 then 0 else direction u.1 false) +
        (if u.2.2 = 0 then 0 else direction u.1 true))
    have firstCode : (if u.2.1.val = 0 then 0 else EIGRawWires.basis (EIGRawData.positionFuel cs) (u.1.val, false)) =
        pos cs (if u.2.1 = 0 then 0 else direction u.1 false) := by
      by_cases h : u.2.1 = 0
      · simp only [h, Fin.val_zero, if_true, pos_zero]
      · have ne : u.2.1.val ≠ 0 := fun v => h (Fin.ext v)
        simp only [if_neg h, if_neg ne, pos, EIGRawWires.basis_width _ (EIGRawData.position_width cs)]
    have secondCode : (if u.2.2.val = 0 then 0 else EIGRawWires.basis (EIGRawData.positionFuel cs) (u.1.val, true)) =
        pos cs (if u.2.2 = 0 then 0 else direction u.1 true) := by
      by_cases h : u.2.2 = 0
      · simp only [h, Fin.val_zero, if_true, pos_zero]
      · have ne : u.2.2.val ≠ 0 := fun v => h (Fin.ext v)
        simp only [if_neg h, if_neg ne, pos, EIGRawWires.basis_width _ (EIGRawData.position_width cs)]
    have ha (p q : Position (K cs)) : pos cs p ^^^ pos cs q = pos cs (p + q) :=
      (positionIndex_add p q).symm
    simp only [tapOffset, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, j, a, b, firstCode, secondCode, ha]

theorem shared_correct (cs : Clauses) :
    shared cs = (sharedFields (W cs) (D cs) (Z cs)).map (field cs) := by
  unfold shared sharedFields
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil,
    wordWidth_correct, lowIndex_correct, EIGRawGates.checks_correct, List.length_map]
  change List.range (W cs) ++ [W cs + D cs, W cs + D cs + 1] ++
    (List.range (Z cs)).map (fun j => W cs + D cs + 2 + j) = _
  simp only [← EIGNumericRuntime.finRange_vals, List.map_map]
  simp only [Function.comp_def, field, field_bitIndex, field_lowIndex, field_highIndex, field_flagIndex]

theorem sharedRow_correct (cs : Clauses) (p : Position (K cs)) (f : Fields cs) :
    equation (Size cs) (sharedRow cs (pos cs p) (field cs f)) = sharedEquation p f := by
  have left : 2 * pos cs p = site cs (p, 0) := by simp [site, pos, siteIndex_value, Nat.mul_comm]
  have right : 2 * pos cs p + 1 = site cs (p, 1) := by simp [site, pos, siteIndex_value, Nat.mul_comm]
  unfold sharedRow
  rw [right, left]
  simp [equation, sharedEquation, form, slot_column]

theorem wireRow_correct (cs : Clauses) (i : Site (K cs)) (raw : EIGRawWires.WireCode)
    (typed : Wire (K cs) (W cs)) (h : Matches raw typed) :
    equation (Size cs) (wireRow cs (site cs i) raw) = wireEquation (Z cs) (D cs) typed i := by
  obtain ⟨p, half⟩ := i
  unfold equation wireRow wireEquation
  refine Prod.ext ?_ (fromBool_false)
  change form (Size cs) (List.map _ raw.2.1 ++ List.map _ raw.2.2) =
    typed.test.comp ((bitsAt (p, half)).prod (bitsAt (p + typed.offset, half)))
  have offset : raw.1 = pos cs typed.offset := h.offset
  rw [offset, h.left_eq, h.right_eq, shiftSite_correct]
  have split (x y : List ℕ) : form (Size cs) (x ++ y) = form (Size cs) x + form (Size cs) y := by
    simp [form, List.map_append, List.sum_append]
  rw [split]
  have col (j : Site (K cs)) (xs : List (Fin (W cs))) :
      form (Size cs) ((xs.map Fin.val).map (column cs (site cs j))) =
        (xs.map fun f => coord j (bitField f)).sum := by
    have values : xs.map Fin.val = (xs.map (fun f => (bitField f : Fields cs))).map (field cs) := by
      rw [List.map_map]
      rfl
    rw [values, form_column, List.map_map]
    rfl
  rw [col, col]
  apply DFunLike.ext
  intro a
  change (List.map (fun f => coord (p, half) (bitField f)) h.left).sum a +
      (List.map (fun f => coord (p + typed.offset, half) (bitField f)) h.right).sum a =
    typed.test (bitsAt (p, half) a, bitsAt (p + typed.offset, half) a)
  have linearSum (i : Site (K cs)) (xs : List (Fin (W cs))) :
      (List.map (fun f => coord i (bitField f)) xs).sum a = (xs.map (bitsAt i a)).sum := by
    induction xs with
    | nil => rfl
    | cons f more ih => simp only [List.map_cons, List.sum_cons, LinearMap.add_apply, ih]; rfl
  rw [linearSum, linearSum]
  exact h.test _ _

theorem tapRow_correct (cs : Clauses) (i : Site (K cs)) (t : Fin (D cs)) :
    equation (Size cs) (tapRow cs (site cs i) t.val) = tapEquation (W cs) (Z cs) (EIGTapLayout.layout (K cs)) i t := by
  obtain ⟨p, half⟩ := i
  unfold tapRow equation tapEquation
  rw [wordWidth_correct, tapOffset_correct, shiftSite_correct]
  have index : W cs + t.val = field cs (tapField t) := rfl
  have origin : W cs = field cs (tapField (0 : Fin (D cs))) := (Nat.add_zero _).symm
  have colOrigin : column cs (site cs (p + (EIGTapLayout.layout (K cs)).offset t, half)) (W cs) =
      column cs (site cs (p + (EIGTapLayout.layout (K cs)).offset t, half)) (field cs (tapField (0 : Fin (D cs)))) :=
    congrArg (column cs _) origin
  rw [index, colOrigin]
  simp only [form, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, slot_column, fromBool_false]
  rfl

end RSGPaper.EIGRawRowsCorrect

end

-- From Work_EIGRawKernelCorrect
section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace RSGPaper.EIGRawKernelCorrect

open EIGRawKernel EIGRawRowsCorrect EIGRawLabelOps EIGRawLabelCode EIGRawShape EIGRawPositions
open EIGRawWires EIGRawWiresCorrect EIGFiniteIndices EIGAmbientLabel EIGLabelBits EIGKernel EIGKernelEquations
open EIGSparseEquations EIGLinearSystem EIGSiteChecks
open EIGNumericRuntime (finRange_vals)
open VIGSATParser (Clauses)

private theorem positions_values (cs : Clauses) :
    List.range (positionCount cs) = (positions (K cs)).map (pos cs) := by
  simp [positions, pos, List.map_map, Function.comp_def, positionCount_correct, EIGRawData.position_width]

private theorem sites_values (cs : Clauses) :
    List.range (siteCount cs) = (sites (K cs)).map (site cs) := by
  simp [sites, site, List.map_map, Function.comp_def, siteCount_correct, EIGRawData.position_width]

private theorem fields_values (cs : Clauses) :
    List.range (fieldCount cs) = (fields (W cs) (D cs) (Z cs)).map (field cs) := by
  simp [fields, field, List.map_map, Function.comp_def, fieldCount, fieldFuel_length]

private theorem taps_values (cs : Clauses) : tapCodes cs = (List.finRange (D cs)).map Fin.val := by
  rw [tapCodes, tapFuel_length, tapWidth_correct, finRange_vals]

private theorem taps_tail (cs : Clauses) :
    (tapCodes cs).tail = (List.finRange (K cs * (2 * 2))).map (fun i => i.val + 1) := by
  rw [taps_values]
  rw [List.finRange_succ, List.map_cons, List.tail_cons, List.map_map]
  rfl

theorem parityRow_correct (cs : Clauses) (i : Site (K cs)) :
    equation (Size cs) (parityRow cs (site cs i)) = parityEquation (W cs) (Z cs) (EIGTapLayout.layout (K cs)) i := by
  unfold parityRow equation parityEquation
  refine Prod.ext ?_ fromBool_false
  change form (Size cs) (column cs (site cs i) (lowIndex cs) ::
    List.map _ (tapCodes cs).tail) =
    coord i lowField + ∑ t, (EIGTapLayout.weight (K cs) t) • coord i (tapField t)
  have low : lowIndex cs = field cs lowField := lowIndex_correct cs
  rw [low, taps_tail, wordWidth_correct, form, List.map_cons, List.sum_cons, slot_column]
  rw [Fin.sum_univ_succ]
  simp only [EIGTapLayout.weight, Fin.cases_zero, Fin.cases_succ, zero_smul, zero_add, one_smul]
  have congr (j : Fin (K cs * (2 * 2))) :
      slot (Size cs) (column cs (site cs i) (W cs + (j.val + 1))) = coord i (tapField j.succ) :=
    slot_column cs i (tapField j.succ)
  simp only [List.map_map, Function.comp_apply, congr, List.finRange, List.map_ofFn, List.sum_ofFn]

theorem fixedRows_correct (cs : Clauses) (i : Site (K cs)) (a : Labels cs) :
    (fixedRows cs (site cs i) (label cs a)).map (equation (Size cs)) = valueEquations i a := by
  unfold fixedRows valueEquations
  rw [fields_values]
  simp only [List.map_map]
  apply List.map_congr_left
  intro f _
  change (slot (Size cs) (column cs (site cs i) (field cs f)) + 0,
    fromBool ((label cs a).testBit (field cs f))) = (coord i f, read a f)
  rw [add_zero, slot_column, show (label cs a).testBit (field cs f) = toBool (read a f) from label_read a f,
    fromBool_toBool]

private theorem wires_assemble (cs : Clauses) (i : Site (K cs)) :
    ((wireCodes cs).map (wireRow cs (site cs i))).map (equation (Size cs)) =
      (EIGGridWiring.wires (M cs) (Rows cs)).map (fun w => wireEquation (Z cs) (D cs) w i) := by
  have matchRows (raw : List WireCode) (typed : List (Wire (K cs) (W cs)))
      (relation : List.Forall₂ (fun a b => Nonempty (Matches a b)) raw typed) :
      (raw.map (wireRow cs (site cs i))).map (equation (Size cs)) =
        typed.map (fun w => wireEquation (Z cs) (D cs) w i) := by
    induction relation with
    | nil => rfl
    | cons head _ ih =>
      obtain ⟨h⟩ := head
      simp only [List.map_cons, wireRow_correct cs i _ _ h, ih]
  exact matchRows _ _ (all_matches cs)

theorem kernelRows_correct (cs : Clauses) :
    (kernelRows cs).map (equation (Size cs)) =
      kernelEquations (Z cs) (EIGTapLayout.layout (K cs)) (EIGGridWiring.wires (M cs) (Rows cs)) := by
  have sharedAt (p : EIGSyndrome.Position (K cs)) :
      ((shared cs).map (sharedRow cs (pos cs p))).map (equation (Size cs)) =
        (sharedFields (W cs) (D cs) (Z cs)).map (sharedEquation p) := by
    rw [shared_correct]
    simp only [List.map_map]
    apply List.map_congr_left
    intro f _
    exact sharedRow_correct cs p f
  have tapsAt (i : Site (K cs)) :
      ((tapCodes cs).map (tapRow cs (site cs i))).map (equation (Size cs)) =
        (List.finRange (D cs)).map (tapEquation (W cs) (Z cs) (EIGTapLayout.layout (K cs)) i) := by
    rw [taps_values]
    simp only [List.map_map]
    apply List.map_congr_left
    intro t _
    exact tapRow_correct cs i t
  unfold kernelRows kernelEquations
  simp only [positions_values, sites_values, List.map_append, List.map_flatMap, List.flatMap_map, List.map_map]
  congr 2
  · have sharedList := congrArg (fun f => (positions (K cs)).flatMap f) (funext sharedAt)
    have wiresList := congrArg (fun f => (sites (K cs)).flatMap f) (funext (wires_assemble cs ·))
    simpa only [List.map_map] using congrArg₂ (fun x y : List (Equation (Size cs)) => x ++ y) sharedList wiresList
  · simpa only [List.map_map] using
      congrArg (fun f => (sites (K cs)).flatMap f) (funext tapsAt)
  · exact funext (parityRow_correct cs)

private theorem run_typed (cs : Clauses) (rs : List SparseRow) :
    run (columnFuel cs) rs = solve (rs.map (equation (Size cs))) := by
  have compiled : dense (columnFuel cs) = row ∘ equation (columnFuel cs).length :=
    funext (dense_eq_row _)
  unfold run
  rw [compiled, ← List.map_map, ← solve]
  rw [columnFuel_correct]

theorem localMembership_correct (cs : Clauses) (i : Site (K cs)) (a : Labels cs) :
    localMembership cs (site cs i) (label cs a) =
      projects (EIGTapLayout.layout (K cs)) (EIGGridWiring.wires (M cs) (Rows cs)) i a := by
  unfold localMembership projects
  rw [run_typed, List.map_append, kernelRows_correct, fixedRows_correct]

theorem pairMembership_correct (cs : Clauses) (i j : Site (K cs)) (a b : Labels cs) :
    pairMembership cs (site cs i) (site cs j) (label cs a) (label cs b) =
      projectsPair (EIGTapLayout.layout (K cs)) (EIGGridWiring.wires (M cs) (Rows cs)) i j a b := by
  unfold pairMembership projectsPair
  simp only [run_typed, List.map_append, kernelRows_correct, fixedRows_correct]

end RSGPaper.EIGRawKernelCorrect

end

-- From Work_EIGRawBasisTaps
section

set_option autoImplicit false

namespace RSGPaper.EIGRawBasisTaps

open OAI.MetricKMedian.Binary.Automatic
open EIGRawCoefficients EIGRawData EIGRawShape EIGRawPositions EIGNumericBits EIGFiniteIndices
open EIGBinaryAddress EIGSiteChecks EIGAmbientLabel
open EIGSyndrome (Position Corner mark basisTaps omitted)
open VIGSATParser (Clauses toFormula)
open scoped BigOperators

theorem originPair_correct {k : ℕ} (p : Position k) (i : Fin k) :
    originPair k (positionIndex k p).val i.val = true ↔ p i = 0 := by
  rw [originPair, position_first p i, position_second p i]
  have h : ∀ x : EIGSyndrome.Pair, (!toBool x.1 && !toBool x.2) = true ↔ x = 0 := by decide
  exact h _

theorem supportExcept_correct {k : ℕ} (fuel : List Bool) (width : fuel.length = k) (p : Position k) (c : Corner k) (j : Fin k) :
    supportExcept fuel (positionIndex k p).val (number k c) j.val = true ↔
      ∀ i, if i = j then p i = 0 else p i = 0 ∨ p i = mark (c i) := by
  subst k
  have tests (i : Fin fuel.length) : supportAt fuel.length (positionIndex _ p).val (number _ c) j.val i.val = true ↔
      if i = j then p i = 0 else p i = 0 ∨ p i = mark (c i) := by
    by_cases eq : i = j
    · subst i
      simp [supportAt, originPair_correct]
    · have different : i.val ≠ j.val := fun e => eq (Fin.ext e)
      simp [supportAt, eq, different, pairSupport_correct]
  rw [supportExcept, List.all_eq_true]
  exact ⟨fun all i => (tests i).mp (all i.val (List.mem_range.mpr i.isLt)),
    fun all i bound => (tests ⟨i, List.mem_range.mp bound⟩).mpr (all ⟨i, List.mem_range.mp bound⟩)⟩

abbrev K (cs : Clauses) := (EIGFormulaData.variableBits (toFormula cs) + 1) + EIGFormulaData.rowBits (toFormula cs)

theorem basisCoefficient_correct (cs : Clauses) (p : Position (K cs)) (j : Fin (K cs)) (b : Bool) :
    basisCoefficient cs (positionIndex _ p).val j.val b =
      toBool (basisTaps (EIGGridReduction.values (EIGFormulaData.data (toFormula cs))) j b p) := by
  unfold basisCoefficient basisTaps
  simp only [Finset.sum_apply]
  apply corner_sum cs (position_width cs)
  intro c
  unfold rawTerm
  rw [number_testBit]
  by_cases eq : b = c j
  · simp [eq]
  · have different : (c j == b) = false := by
      apply Bool.eq_false_iff.mpr
      exact fun yes => eq (beq_iff_eq.mp yes).symm
    rw [if_neg eq, Pi.smul_apply, smul_eq_mul, EIGSyndrome.omitted_formula, different]
    let holds := ∀ i, if i = j then p i = 0 else p i = 0 ∨ p i = mark (c i)
    by_cases ok : holds
    · have supports := (supportExcept_correct _ (position_width cs) p c j).mpr ok
      rw [if_pos ok, mul_one, supports]
      simpa using incidence_correct cs c
    · have rejects : supportExcept (positionFuel cs) (positionIndex _ p).val (number _ c) j.val = false := by
        apply Bool.eq_false_iff.mpr
        exact fun yes => ok ((supportExcept_correct _ (position_width cs) p c j).mp yes)
      rw [if_neg ok, mul_zero, rejects]
      simp

end RSGPaper.EIGRawBasisTaps

end

-- From Work_EIGTapEvaluation
section

set_option autoImplicit false

namespace RSGPaper.EIGTapEvaluation

open EIGConstructiveLifts EIGAmbientLabel
open EIGSyndrome (Position Array Corner shift shift_apply)

theorem join_assoc {k : ℕ} (a b c : PathEntry k) : join (join a b) c = join a (join b c) := by
  apply Prod.ext (add_assoc a.1 b.1 c.1)
  funext p
  change c.2 p + (b.2 (p + c.1) + a.2 ((p + c.1) + b.1)) =
    c.2 p + b.2 (p + c.1) + a.2 (p + (b.1 + c.1))
  rw [show p + c.1 + b.1 = p + (b.1 + c.1) by abel, add_assoc]

@[simp] theorem join_zero {k : ℕ} (x : PathEntry k) : join x 0 = x := by
  apply Prod.ext (add_zero _)
  funext p
  change 0 + x.2 (p + 0) = _
  simp

@[simp] theorem zero_join {k : ℕ} (x : PathEntry k) : join 0 x = x := by
  apply Prod.ext (zero_add _)
  funext p
  change x.2 p + 0 = _
  simp

theorem foldl_join {k : ℕ} (l : List (PathEntry k)) (a b : PathEntry k) :
    l.foldl join (join a b) = join a (l.foldl join b) := by
  induction l generalizing b with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, join_assoc, ih] <;> rfl

theorem foldr_join {k : ℕ} (l : List (PathEntry k)) : l.foldr join 0 = l.foldl join 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have left := foldl_join l x 0
    rw [join_zero] at left
    rw [List.foldr_cons, List.foldl_cons, zero_join, ih, left]

def evaluateAt {k : ℕ} (p : Position k) (s : PathEntry k) : Position k × Bit := (s.1, s.2 p)

def prependAt {k : ℕ} (p : Position k) (a : PathEntry k) (s : Position k × Bit) : Position k × Bit :=
  (a.1 + s.1, s.2 + a.2 (p + s.1))

theorem evaluate_fold {k : ℕ} (p : Position k) (xs : List (PathEntry k)) (s : PathEntry k) :
    xs.foldl (fun acc a => prependAt p a acc) (evaluateAt p s) =
      evaluateAt p (xs.foldl (fun acc a => join a acc) s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => exact ih (join a s)

theorem evaluate_reverse {k : ℕ} (p : Position k) (xs : List (PathEntry k)) :
    xs.reverse.foldl (fun acc a => prependAt p a acc) (0, 0) = evaluateAt p (xs.foldl join 0) := by
  change xs.reverse.foldl (fun acc a => prependAt p a acc) (evaluateAt p 0) = _
  rw [evaluate_fold, List.foldl_reverse, foldr_join]

end RSGPaper.EIGTapEvaluation

end

-- From Work_EIGRawTaps
section

set_option autoImplicit false

namespace RSGPaper.EIGRawTaps

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Polynomial
open EIGRawShape EIGRawData EIGRawWires EIGRawBasisTaps EIGNumericRuntime EIGNumericBits
open VIGSATParser (Clauses)

theorem advance_context (s : State) (d : Coordinate) : (advance (s, d)).1 = s.1 := by
  unfold advance
  dsimp only
  split <;> rfl

theorem advance_width (s : State) (d : Coordinate) (w : ℕ)
    (prior : s.2.1.bits.length ≤ w) (modulus : (s.1.2.2.2 + 1).bits.length ≤ w) :
    (advance (s, d)).2.1.bits.length ≤ w := by
  unfold advance
  dsimp only
  split
  · have h : (s.2.1 ^^^ basis (positionFuel s.1.1) d) % (s.1.2.2.2 + 1) < s.1.2.2.2 + 1 :=
      Nat.mod_lt _ (Nat.succ_pos _)
    exact (NatBinary.length_mono h.le).trans modulus
  · exact prior

theorem fold_context (l : List Coordinate) (s : State) :
    (l.foldl (fun s d => advance (s, d)) s).1 = s.1 := by
  induction l generalizing s with
  | nil => rfl
  | cons d l ih => rw [List.foldl_cons, ih, advance_context]

theorem fold_width (l : List Coordinate) (s : State) (w : ℕ)
    (initial : s.2.1.bits.length ≤ w) (modulus : (s.1.2.2.2 + 1).bits.length ≤ w) :
    (l.foldl (fun s d => advance (s, d)) s).2.1.bits.length ≤ w := by
  induction l generalizing s with
  | nil => exact initial
  | cons d l ih =>
    have bound : ((advance (s, d)).1.2.2.2 + 1).bits.length ≤ w := by rwa [advance_context]
    exact ih (advance (s, d)) (advance_width s d w initial modulus) bound

theorem state_length (s : State) : (enc s).length = 2 * (enc s.1).length + 2 * s.2.1.bits.length + 3 := by
  change (encodePair enc (encodePair Nat.bits encodeBool) s).length = _
  simp only [encodePair_length]
  have one : ∀ b : Bool, (encodeBool b).length = 1 := by decide
  rw [one]
  omega

private noncomputable def iterationBound : Polynomial ℕ := 4 * X + 7

theorem iteration_size (as : List Coordinate) (s : State) (pre suf : List Coordinate) (_ : as = pre ++ suf) :
    (enc (pre.foldl (fun z d => advance (z, d)) s)).length ≤
      iterationBound.eval (encodePair (encodeList enc) enc (as, s)).length := by
  let n := (encodePair (encodeList enc) enc (as, s)).length
  have ns : (enc s).length ≤ n := by simp only [n, encodePair_length]; omega
  have context : (enc s.1).length ≤ n := by rw [state_length] at ns; omega
  have initial : s.2.1.bits.length ≤ n + 2 := by rw [state_length] at ns; omega
  have last : s.1.2.2.2.bits.length ≤ (enc s.1).length := by
    change _ ≤ (encodePair enc (encodePair Nat.bits (encodePair Nat.bits Nat.bits)) s.1).length
    simp only [encodePair_length]
    omega
  have limit : (s.1.2.2.2 + 1).bits.length ≤ n + 2 := by
    have h := NatBinary.add_length s.1.2.2.2 1
    have one : (1 : ℕ).bits.length = 1 := rfl
    rw [one] at h
    omega
  have all := fold_width pre s (n + 2) initial limit
  rw [state_length, fold_context]
  change _ ≤ iterationBound.eval n
  simp only [iterationBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  omega

end RSGPaper.EIGRawTaps

end

-- From Work_EIGRawTapsCorrect
section

set_option autoImplicit false

namespace RSGPaper.EIGRawTapsCorrect

open EIGRawTaps EIGRawPositions EIGRawBasisTaps EIGNumericBits EIGRawShape EIGRawData
open EIGFiniteIndices EIGSiteChecks EIGTapEvaluation EIGConstructiveLifts
open EIGSyndrome (Position direction chosenBit)
open EIGAmbientLabel (Bit)
open VIGSATParser (Clauses toFormula)

abbrev Pos (cs : Clauses) := Position (K cs)

def code (cs : Clauses) (p : Pos cs) : ℕ := (positionIndex (K cs) p).val

theorem code_zero (cs : Clauses) : code cs 0 = 0 := by
  have empty (n : ℕ) : OAI.MetricKMedian.Binary.Word.value (List.replicate n false) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]
  unfold code
  rw [position_words, value_append]
  simp [List.ofFn_const, empty]

theorem positionCount_typed (cs : Clauses) : positionCount cs = 2 ^ (K cs + K cs) := by
  rw [positionCount_correct, position_width]

def pack (cs : Clauses) (p a : Pos cs) (current : Pos cs × Bit) : State :=
  ((cs, code cs p, code cs a, positionCount cs - 1), code cs current.1, toBool current.2)

theorem drawn (cs : Clauses) (a : Pos cs) (j : Fin (K cs)) (b : Bool) :
    drawnBit (positionFuel cs).length (code cs a) (j.val, b) = toBool (chosenBit b (a j)) := by
  rw [drawnBit, position_width]
  cases b
  · exact position_first a j
  · exact position_second a j

abbrev Values (cs : Clauses) := EIGGridReduction.values (EIGFormulaData.data (toFormula cs))

theorem advance_encoded (cs : Clauses) (p a : Pos cs) (s : Pos cs × Bit) (d : Fin (K cs) × Bool) :
    advance (pack cs p a s, (d.1.val, d.2)) = pack cs p a (prependAt p (picked (Values cs) a d.2 d.1) s) := by
  let j := d.1
  let b := d.2
  rw [advance]
  change (if drawnBit (positionFuel cs).length (code cs a) (j.val, b) then
    ((cs, code cs p, code cs a, positionCount cs - 1),
      (code cs s.1 ^^^ EIGRawWires.basis (positionFuel cs) (j.val, b)) % ((positionCount cs - 1) + 1),
      toBool s.2 ^^ basisCoefficient cs (code cs p ^^^ code cs s.1) j.val b)
      else pack cs p a s) = _
  rw [drawn cs a j b]
  by_cases active : chosenBit b (a j) = 1
  · rw [active, toBool_one, if_pos rfl]
    rw [show picked (Values cs) a b j = (direction j b, EIGSyndrome.basisTaps (Values cs) j b) by simp [picked, active]]
    unfold pack
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · rw [EIGRawWires.basis_width _ (position_width cs)]
      change (((positionIndex _ s.1).val ^^^ (positionIndex _ (direction j b)).val) % _) = _
      rw [Nat.xor_comm, ← positionIndex_add]
      have nn : 0 < positionCount cs := by rw [positionCount_typed]; exact Nat.two_pow_pos _
      rw [Nat.sub_add_cancel nn]
      have inside : (positionIndex (K cs) (direction j b + s.1)).val < positionCount cs := by
        rw [positionCount_typed]
        exact (positionIndex _ _).isLt
      rw [Nat.mod_eq_of_lt inside]
      rfl
    · change (toBool s.2 ^^ basisCoefficient cs (code cs p ^^^ code cs s.1) j.val b) =
        toBool (s.2 + EIGSyndrome.basisTaps (Values cs) j b (p + s.1))
      rw [show (code cs p ^^^ code cs s.1) = (positionIndex (K cs) (p + s.1)).val from (positionIndex_add _ _).symm,
        basisCoefficient_correct, EIGLinearSystem.toBool_add]
  · have off : toBool (chosenBit b (a j)) = false := decide_eq_false_iff_not.mpr active
    rw [off, if_neg Bool.false_ne_true]
    rw [show picked (Values cs) a b j = 0 by simp [picked, active]]
    have unchanged : prependAt p 0 s = s := by rcases s with ⟨_, _⟩; simp [prependAt]
    rw [unchanged]

def directions (cs : Clauses) : List (Fin (K cs) × Bool) :=
  (List.finRange (K cs)).map (fun j => (j, false)) ++ (List.finRange (K cs)).map (fun j => (j, true))

theorem directions_encoded (cs : Clauses) : pathDirections (positionFuel cs) =
    (directions cs).map (fun d => (d.1.val, d.2)) := by
  simp only [pathDirections, directions, position_width, map_range, List.map_append, List.finRange, List.map_ofFn]
  rfl

theorem directions_path (cs : Clauses) (a : Pos cs) :
    (directions cs).map (fun d => picked (Values cs) a d.2 d.1) = path (Values cs) a := by
  simp only [path, directions, List.map_append, List.finRange, List.map_ofFn]
  rfl

theorem fold_encoded (cs : Clauses) (p a : Pos cs) (xs : List (Fin (K cs) × Bool)) (s : Pos cs × Bit) :
    (xs.map (fun d => (d.1.val, d.2))).foldl (fun s d => advance (s, d)) (pack cs p a s) =
      pack cs p a ((xs.map (fun d => picked (Values cs) a d.2 d.1)).foldl (fun s d => prependAt p d s) s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons d xs ih =>
    rw [List.map_cons, List.map_cons, List.foldl_cons, List.foldl_cons, advance_encoded, ih]

theorem tapValue_correct (cs : Clauses) (shift query : Pos cs) :
    tapValue cs (code cs shift) (code cs query) = toBool (taps (Values cs) shift query) := by
  have init : ((cs, code cs query, code cs shift, positionCount cs - 1), 0, false) =
      pack cs query shift (0, 0) := by simp [pack, code_zero]
  rw [tapValue, directions_encoded, ← List.map_reverse, init, fold_encoded, List.map_reverse, directions_path, evaluate_reverse]
  rfl

end RSGPaper.EIGRawTapsCorrect

end

-- From Work_EIGRawCorrection
section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace RSGPaper.EIGRawCorrection

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open EIGRawKernel EIGRawRowsCorrect EIGRawLabelOps EIGRawLabelCode EIGRawShape EIGRawTaps
open EIGAmbientLabel EIGLabelBits EIGKernel EIGSourceLifts EIGConstructiveLifts
open EIGNumericRuntime EIGNumericBits EIGSiteChecks
open EIGSyndrome (Position expansion)
open VIGSATParser (Clauses)

abbrev Values (cs : Clauses) := EIGRawTapsCorrect.Values cs
abbrev Layout (cs : Clauses) := EIGTapLayout.layout (K cs)
abbrev Wires (cs : Clauses) := EIGGridWiring.wires (M cs) (Rows cs)

theorem centralCode_correct (cs : Clauses) (t : Bits (D cs)) (y : ZMod 4)
    (tap : ℕ → Bool) (tapEq : ∀ i : Fin (D cs), tap i.val = toBool (t i)) :
    centralCode cs (toBool (parity y)) (toBool (highBit y)) tap = label cs (central t y 0) := by
  unfold centralCode fieldCount
  rw [fieldFuel_length]
  apply label_pack
  intro f
  have lo := lowIndex_correct cs
  have w : wordWidth cs = W cs := wordWidth_correct cs
  rcases f with i | i | b | i
  · have outside : i.val < wordWidth cs := w.symm ▸ i.isLt
    have width : wordWidth cs ≤ lowIndex cs := Nat.le_add_right _ _
    have below := outside.trans_le width
    simp [centralBit, Nat.ne_of_lt below, Nat.not_le_of_gt outside,
      Nat.ne_of_lt (below.trans (Nat.lt_succ_self _)), central, EIGLabelBits.read]
  · have inside : W cs + i.val < lowIndex cs := by rw [lo]; exact Nat.add_lt_add_left i.isLt _
    have left : wordWidth cs ≤ W cs + i.val := by rw [w]; exact Nat.le_add_right _ _
    have offset : W cs + i.val - wordWidth cs = i.val := by rw [w]; exact Nat.add_sub_cancel_left _ _
    simp [centralBit, Nat.ne_of_lt inside, Nat.ne_of_lt (inside.trans (Nat.lt_succ_self _)),
      inside, left, offset, tapEq, central, EIGLabelBits.read]
  · cases b
    · simp [centralBit, lo, central, EIGLabelBits.read]
    · simp [centralBit, lo, central, EIGLabelBits.read]
  · have beyond : lowIndex cs + 2 + i.val > lowIndex cs + 1 := by omega
    rw [show (EIGFiniteIndices.fieldIndex (W cs) (D cs) (Z cs) (flagField i)).val = lowIndex cs + 2 + i.val by rw [field_flagIndex, lo]]
    have above : lowIndex cs ≤ lowIndex cs + 2 + i.val := by omega
    simp [centralBit, Nat.ne_of_gt beyond, show lowIndex cs + 2 + i.val ≠ lowIndex cs by omega, Nat.not_lt_of_ge above, central, EIGLabelBits.read]

theorem zeroCode (cs : Clauses) : label cs 1 = 0 := by
  have v (n : ℕ) : Word.value (List.replicate n false) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]
  have same : Word.value ((List.range (EIGFiniteIndices.FieldCount (W cs) (D cs) (Z cs))).map (fun _ => false)) =
      label cs 1 := by
    apply label_pack
    intro f
    rcases f with i | i | b | i
    · rfl
    · rfl
    · cases b
      · rfl
      · change false = toBool (highBit (0 : ZMod 4))
        decide
    · rfl
  rw [← same]
  change Word.value ((List.range _).map (Function.const ℕ false)) = 0
  rw [List.map_const, List.length_range, v]

private theorem heightDifference (a b : Bit) :
    toBool (parity (bitLift a - bitLift b)) = (toBool a ^^ toBool b) ∧
    toBool (highBit (bitLift a - bitLift b)) = (!toBool a && toBool b) := by
  revert a b
  decide

theorem baseCode_correct (cs : Clauses) (a p : Position (K cs)) (h : Bit) :
    baseCode cs (pos cs a) (pos cs p) (toBool h) = label cs (baseLabels (Layout cs) (Wires cs) (Values cs) a (p, h)).val := by
  rcases EIGShiftConditions.half_zero_or_one h with rfl | rfl
  · change 0 = label cs (halfLabel (Layout cs) (taps (Values cs) a) (shiftHeight (Values cs) a) (p, 0))
    rw [halfLabel_zero, zeroCode]
  · rw [show (baseLabels (Layout cs) (Wires cs) (Values cs) a (p, 1)).val =
        (central (fun t => taps (Values cs) a (p + (Layout cs).offset t)) (shiftHeight (Values cs) a p) 0 : Labels cs)
        from halfLabel_one _ _ _ _]
    unfold baseCode
    simp only [toBool_one, if_true]
    rw [show pos cs p ^^^ pos cs a = pos cs (p + a) from (positionIndex_add p a).symm]
    have coeff (x : Position (K cs)) :
        EIGRawCoefficients.coefficient cs (pos cs x) = toBool (expansion (Values cs) x) :=
      EIGRawCoefficients.coefficient_correct cs x
    rw [coeff, coeff]
    have h := heightDifference (expansion (Values cs) (p + a)) (expansion (Values cs) p)
    rw [← h.1, ← h.2]
    apply centralCode_correct
    intro t
    rw [tapOffset_correct, show pos cs p ^^^ pos cs ((Layout cs).offset t) =
      pos cs (p + (Layout cs).offset t) from (positionIndex_add p _).symm]
    exact EIGRawTapsCorrect.tapValue_correct cs a _

private theorem heightSwap (a : Bit) : parity (twiceBit a) = 0 ∧ highBit (twiceBit a) = a := by
  revert a
  decide

theorem swapCode_correct (cs : Clauses) (p : Position (K cs)) (h : Bit) :
    swapCode cs (pos cs p) (toBool h) = label cs (swapLabels (Layout cs) (Wires cs) (Values cs) (p, h)).val := by
  rcases EIGShiftConditions.half_zero_or_one h with rfl | rfl
  · change 0 = label cs (halfLabel (Layout cs) 0 (swapHeight (Values cs)) (p, 0))
    rw [halfLabel_zero, zeroCode]
  · rw [show (swapLabels (Layout cs) (Wires cs) (Values cs) (p, 1)).val =
      (central 0 (twiceBit (expansion (Values cs) p)) 0 : Labels cs) from halfLabel_one _ _ _ _]
    unfold swapCode
    simp only [toBool_one, if_true]
    have coeff : EIGRawCoefficients.coefficient cs (pos cs p) = toBool (expansion (Values cs) p) :=
      EIGRawCoefficients.coefficient_correct cs p
    rw [coeff]
    have h := heightSwap (expansion (Values cs) p)
    have zero : toBool (parity (twiceBit (expansion (Values cs) p))) = false := by rw [h.1, toBool_zero]
    have correct := centralCode_correct cs 0 (twiceBit (expansion (Values cs) p)) (fun _ => false) (fun _ => rfl)
    rw [zero, h.2] at correct
    exact correct

theorem site_parts (cs : Clauses) (p : Position (K cs)) (h : Bit) :
    site cs (p, h) / 2 = pos cs p ∧ site cs (p, h) % 2 = (toBool h).toNat := by
  unfold site pos
  rw [EIGRawPositions.siteIndex_value]
  cases hh : toBool h <;> simp [hh] <;> omega

theorem correction_correct (cs : Clauses) (a : Position (K cs)) (flip : Bit) (p : Position (K cs)) (h : Bit) :
    correction cs (pos cs a) (toBool flip) (site cs (p, h)) =
      label cs (correctionLabels (Layout cs) (Wires cs) (Values cs) (a, flip) (p, h)).val := by
  unfold correction
  rw [(site_parts cs p h).1, (site_parts cs p h).2]
  have b : decide ((toBool h).toNat = 1) = toBool h := by cases toBool h <;> rfl
  rw [b]
  dsimp only
  rw [baseCode_correct]
  rcases EIGShiftConditions.half_zero_or_one flip with rfl | rfl
  · simp [correctionLabels]
  · simp only [toBool_one, if_true, correctionLabels, one_ne_zero, if_false]
    rw [show pos cs p ^^^ pos cs a = pos cs (p + a) from (positionIndex_add p a).symm, swapCode_correct, times_correct]
    simp

end RSGPaper.EIGRawCorrection

end

-- From Work_EIGRawPin
section

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace RSGPaper.EIGRawPin

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open EIGRawShape EIGRawGates EIGRawLabelOps EIGRawLabelCode EIGRawCoefficients EIGNumericRuntime
open EIGAmbientLabel EIGKernel EIGLabelBits EIGGridCircuit EIGGridReduction EIGSiteChecks EIGGateChains
open VIGSATParser (Clauses toFormula)

private theorem zeroPrefix {n : ℕ} (i : Fin (n + 1)) :
    prefixProduct (0 : Bits n) i = if i = 0 then 1 else 0 := by
  refine Fin.cases (by simp) (fun j => ?_) i
  rw [prefixProduct_succ]
  simp

private theorem originFixed {m r : ℕ} (b : Bit) (f : Fin 19) :
    fixedPin (toBool b) f.val = toBool (fixedValue (⟨0, b, 0, 0, 0⟩ : Input m r) f) := by
  have corner : cornerOn (0 : EIGSyndrome.Position ((m + 1) + r)) = 0 := by
    change prefixProduct (0 : Bits _) (Fin.last _) = 0
    rw [zeroPrefix, if_neg]
    intro e
    have eq := congrArg Fin.val e
    simp at eq
  have present : presentOn (0 : EIGSyndrome.Position ((m + 1) + r)) = 0 := by
    change prefixProduct (0 : Bits _) (Fin.last _) = 0
    rw [zeroPrefix, if_neg]
    intro e
    have eq := congrArg Fin.val e
    simp at eq
  have prev : previousBit (0 : EIGSyndrome.Position ((m + 1) + r)) 0 = 0 := by
    simp [previousBit, prefixSum]
  fin_cases f <;> rcases EIGShiftConditions.half_zero_or_one b with rfl | rfl <;>
    simp [fixedPin, fixedValue, corner, present, prev, digits, orBit]

private theorem same_bool {b c : Bool} (h : b = true ↔ c = true) : b = c := by
  cases b <;> cases c <;> simp_all

private theorem fixedPin_large (out : Bool) {f : ℕ} (big : 19 ≤ f) : fixedPin out f = false := by
  apply same_bool
  simp only [fixedPin, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, iff_false]
  omega

private theorem largePin {k l f : ℕ} (out : Bool) (bound : literalChain k l 1 0 < f) :
    pinBit k l out f = false := by
  unfold literalChain at bound
  have big : 19 ≤ f := by omega
  apply same_bool
  rw [pinBit, fixedPin_large out big]
  simp only [Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, Bool.false_eq_true, iff_false, literalSlot, positionChain, literalChain]
  simp [literalSlot, positionChain, literalChain]
  omega

private theorem pin_bit_correct {m r : ℕ} (b : Bit) (f : Fin (GridWidth m r)) :
    pinBit ((m + 1) + r) (m + 1) (toBool b) f.val = toBool (evaluate (⟨0,b,0,0,0⟩ : Input m r) f) := by
  let k := m + 1 + r
  let l := m + 1
  let a : Input m r := ⟨0,b,0,0,0⟩
  have positiveK : 0 < k := by dsimp [k]; omega
  have positiveL : 0 < l := by dsimp [l]; omega
  change pinBit k l (toBool b) f.val = toBool (evaluate a f)
  rw [← (indexEquiv k l).apply_symm_apply f]
  generalize (indexEquiv k l).symm f = tag
  rcases tag with i | ⟨j, i⟩ | ⟨j, i⟩ | ⟨j, i⟩ | ⟨j, i⟩
  · change pinBit k l (toBool b) (fixed k l i).val = toBool (evaluate a (fixed k l i))
    rw [fixed_val, evaluate_fixed, ← originFixed b i]
    have ib := i.isLt
    have noLit : decide (literalSlot k l 1 0 ≤ i.val) = false :=
      decide_eq_false_iff_not.mpr (by unfold literalSlot; omega)
    have noHead : decide (i.val = positionChain k l 0 0) = false :=
      decide_eq_false_iff_not.mpr (by unfold positionChain; omega)
    have noTail : decide (i.val = positionChain k l 1 0) = false :=
      decide_eq_false_iff_not.mpr (by unfold positionChain; omega)
    have noChain : decide (literalChain k l 0 0 ≤ i.val) = false :=
      decide_eq_false_iff_not.mpr (by unfold literalChain; omega)
    rw [pinBit, noLit, noHead, noTail, noChain]
    simp
  · change pinBit k l (toBool b) (atPosition l j i).val = toBool (evaluate a (atPosition l j i))
    rw [atPosition_val, evaluate_position]
    have ji := j.isLt
    have ii := i.isLt
    have min : 19 ≤ (positionSlot k j.val i.val) := by simp [positionSlot]
    have max : positionSlot k j.val i.val < literalSlot k l 0 0 := by
      have h : k * j.val ≤ k * 4 := Nat.mul_le_mul_left _ (by omega)
      simp [positionSlot, literalSlot] at *
      omega
    have h : positionValue a j i = 0 := by fin_cases j <;> simp [a, positionValue, exclusive, nonemptyPair, orBit]
    rw [h, toBool_zero]
    apply same_bool
    generalize positionSlot k j.val i.val = f at min max ⊢
    rw [pinBit, fixedPin_large _ min]
    simp only [Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.false_eq_true, iff_false, literalSlot, positionChain, literalChain] at max ⊢
    simp [literalSlot, positionChain, literalChain]
    omega
  · change pinBit k l (toBool b) (atLiteral k j i).val = toBool (evaluate a (atLiteral k j i))
    rw [atLiteral_val, evaluate_literal]
    have ii : i.val < l := i.isLt
    have min : 19 ≤ literalSlot k l j.val i.val := by simp [literalSlot]
    apply same_bool
    rw [pinBit, fixedPin_large _ min]
    simp only [Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      literalSlot, positionChain, literalChain]
    fin_cases j <;> simp [a, literalValue, digits, firstOne, literalSlot, positionChain, literalChain] <;> omega
  · change pinBit k l (toBool b) (positionPrefix l j i).val = toBool (evaluate a (positionPrefix l j i))
    rw [positionPrefix_val, evaluate_positionPrefix]
    have ii : i.val < k + 1 := i.isLt
    have min : 19 ≤ positionChain k l j.val i.val := by simp [positionChain]
    apply same_bool
    rw [pinBit, fixedPin_large _ min]
    simp only [Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      literalSlot, positionChain, literalChain]
    have value : positionPrefixValue a j i = prefixProduct (0 : Bits k) i := by
      fin_cases j <;> simp [a, positionPrefixValue, exclusive, nonemptyPair, orBit] <;> rfl
    rw [value, zeroPrefix]
    by_cases hz : i = 0
    · have zv : i.val = 0 := congrArg Fin.val hz
      fin_cases j <;> simp [hz, zv]
    · have zv : i.val ≠ 0 := fun h => hz (Fin.ext h)
      fin_cases j <;> simp [hz, zv, literalSlot, positionChain, literalChain] <;> omega
  · change pinBit k l (toBool b) (literalPrefix k j i).val = toBool (evaluate a (literalPrefix k j i))
    rw [literalPrefix_val, evaluate_literalPrefix]
    have ii : i.val < l + 1 := i.isLt
    have min : 19 ≤ literalChain k l j.val i.val := by simp [literalChain]
    apply same_bool
    rw [pinBit, fixedPin_large _ min]
    simp only [Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      literalSlot, positionChain, literalChain]
    fin_cases j
    · have value : literalPrefixValue a 0 i = 1 := by
        change prefixProduct (fun _ => 1) i = 1
        simp [prefixProduct]
      rw [show literalPrefixValue a _ i = literalPrefixValue a 0 i by rfl, value, toBool_one]
      simp [literalSlot, positionChain, literalChain] <;> omega
    · have value : literalPrefixValue a 1 i = prefixProduct (0 : Bits l) i := rfl
      rw [show literalPrefixValue a _ i = literalPrefixValue a 1 i by rfl, value, zeroPrefix]
      by_cases hz : i = 0
      · have zv : i.val = 0 := congrArg Fin.val hz
        simp [hz, zv]
      · have zv : i.val ≠ 0 := fun h => hz (Fin.ext h)
        simp [hz, zv, literalSlot, positionChain, literalChain] <;> omega
    · have value : literalPrefixValue a 2 i = 0 := by
        simp [a, literalPrefixValue, prefixSum]
      rw [show literalPrefixValue a _ i = literalPrefixValue a 2 i by rfl, value, toBool_zero]
      simp [literalSlot, positionChain, literalChain] <;> omega

theorem pin_correct (cs : Clauses) :
    pinCode cs = label cs (pin (EIGFormulaData.data (toFormula cs))).val := by
  have zero : (EIGFiniteIndices.positionIndex (K cs) 0).val = 0 := by
    have empty (n : ℕ) : Word.value (List.replicate n false) = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, ih]
    rw [EIGRawPositions.position_words, EIGRawPositions.value_append]
    simp [List.ofFn_const, empty]
  unfold pinCode fieldCount
  rw [fieldFuel_length, EIGRawData.position_width, literal_width, pin_val, ← zero, coefficient_correct]
  apply label_pack
  intro f
  let q := EIGSyndrome.expansion (values (EIGFormulaData.data (toFormula cs))) 0
  have beyond (i : ℕ) (h : W cs ≤ i) :
      pinBit (K cs) (M cs + 1) (toBool q) i = false := by
    have big : literalChain (K cs) (M cs + 1) 1 0 < i := by
      unfold literalChain
      change 19 + (5 * K cs + (4 * (M cs + 1) + (2 * (K cs + 1) + (0 + (M cs + 1 + 1) * 1)))) < i
      change 19 + (5 * K cs + (4 * (M cs + 1) + (2 * (K cs + 1) + 3 * (M cs + 1 + 1)))) ≤ i at h
      omega
    exact largePin (toBool q) big
  rcases f with i | i | b | i
  · exact pin_bit_correct q i
  · rw [show (EIGFiniteIndices.fieldIndex (W cs) (D cs) (Z cs) (tapField i)).val = W cs + i.val from field_tapIndex i]
    exact beyond _ (Nat.le_add_right _ _)
  · cases b
    · rw [field_lowIndex]
      exact beyond _ (Nat.le_add_right _ _)
    · rw [field_highIndex]
      have high : highBit (0 : ZMod 4) = 0 := by decide
      simpa only [EIGLabelBits.read, EIGSourceConstraints.rawLabel, high, toBool_zero] using
        beyond (W cs + D cs + 1) (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))
  · rw [field_flagIndex]
    exact beyond (W cs + D cs + 2 + i.val) (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _) |>.trans (Nat.le_add_right _ _))

end RSGPaper.EIGRawPin

end

-- From Work_EIGRawGraph
section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace RSGPaper.EIGRawGraph

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open EIGNumericRuntime

@[simp] theorem pointEq_correct (a b : Point) : pointEq a b = true ↔ a = b := by simp [pointEq, Prod.ext_iff]
@[simp] theorem sideEq_correct (a b : Side) : sideEq a b = true ↔ a = b := by simp [sideEq, Prod.ext_iff]
@[simp] theorem refsEq_correct (a b : Ref) : refsEq a b = true ↔ a = b := by simp [refsEq, Prod.ext_iff]
@[simp] theorem pairEq_correct (a b : PointPair) : pairEq a b = true ↔ a = b := by simp [pairEq, Prod.ext_iff]
@[simp] theorem refPairEq_correct (a b : RefPair) : refPairEq a b = true ↔ a = b := by simp [refPairEq, Prod.ext_iff]
@[simp] theorem vertexEq_correct (a b : Vertex) : vertexEq a b = true ↔ a = b := by simp [vertexEq, Prod.ext_iff]
@[simp] theorem uncoloredEq_correct (a b : Uncolored) : uncoloredEq a b = true ↔ a = b := by simp [uncoloredEq, Prod.ext_iff]

section Poly

variable {C : Type} [Coding C]
variable {test : C → PointPair → PointPair → Bool}

end Poly

end RSGPaper.EIGRawGraph

end

-- From Work_EIGRawSource
section

set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace RSGPaper.EIGRawSource

open OAI.MetricKMedian.Binary.Automatic
open EIGRawKernel EIGRawKernelCorrect EIGRawRowsCorrect EIGRawShape
open EIGRawLabelOps EIGRawGraph EIGRawCorrection EIGRawPin
open EIGKernel EIGShiftAction EIGFiniteIndices EIGPointEnumeration EIGKernelEquations EIGSiteChecks
open EIGAmbientLabel
open EIGNumericRuntime (finRange_vals powerOfTwo_value)
open VIGSATParser (Clauses toFormula)

abbrev S (cs : Clauses) := EIGFormulaGraph.Source (toFormula cs)

def code (cs : Clauses) (p : S cs) : Point := (site cs p.1, label cs p.2.val)

private theorem codePoint_injective {k w z d : ℕ} {R : Rule w z} (T : TapLayout k d) (wires : List (Wire k w)) :
    Function.Injective (fun p : Points R T wires =>
      ((siteIndex k p.1).val, (labelIndex R d p.2.val).val)) := by
  intro p q eq
  apply Prod.ext
  · exact (siteIndex k).injective (Fin.ext (congrArg (fun p : Point => p.1) eq))
  · exact Subtype.ext ((labelIndex R d).injective (Fin.ext (congrArg (fun p : Point => p.2) eq)))

theorem code_injective (cs : Clauses) : Function.Injective (code cs) :=
  codePoint_injective (R := RuleFor cs) (Layout cs) (Wires cs)

private theorem site_zero (cs : Clauses) : site cs 0 = 0 := by
  change site cs (0, 0) = 0
  simp [site, EIGRawPositions.siteIndex_value, show (positionIndex (K cs) 0).val = 0 from pos_zero cs]

private theorem site_one (cs : Clauses) : site cs (0, 1) = 1 := by
  simp [site, EIGRawPositions.siteIndex_value, show (positionIndex (K cs) 0).val = 0 from pos_zero cs]

theorem plusSite_correct (cs : Clauses) (i j : Site (K cs)) :
    plusSite (site cs i) (site cs j) = site cs (i + j) := by
  obtain ⟨p,h⟩ := i
  obtain ⟨q,k⟩ := j
  change _ = site cs (p + q, h + k)
  unfold plusSite
  rw [(site_parts cs p h).1, (site_parts cs p h).2, (site_parts cs q k).1, (site_parts cs q k).2,
    show pos cs p ^^^ pos cs q = pos cs (p + q) from (EIGNumericBits.positionIndex_add p q).symm]
  unfold site pos
  rw [EIGRawPositions.siteIndex_value, EIGLinearSystem.toBool_add]
  cases toBool h <;> cases toBool k <;> simp [Nat.mul_comm] <;> omega

theorem site_self_neg {k : ℕ} (i : Site k) : -i = i := by
  have bit (b : Bit) : -b = b := by revert b; decide
  refine Prod.ext ?_ (bit i.2)
  funext j
  exact Prod.ext (bit (i.1 j).1) (bit (i.1 j).2)

theorem required_correct (cs : Clauses) (a : EIGSyndrome.Position (K cs)) (flip : Bit) (p q : S cs) :
    required cs (pos cs a) (toBool flip) (code cs p) (code cs q) =
      label cs (q.2 * (EIGConstructiveLifts.correctionLabels (Layout cs) (Wires cs) (Values cs) (a, flip) p.1 * p.2)⁻¹).val := by
  obtain ⟨⟨x,h⟩,p⟩ := p
  change times cs (label cs q.2.val)
    (inverse cs (times cs (correction cs (pos cs a) (toBool flip) (site cs (x,h))) (label cs p.val))) = _
  rw [correction_correct, times_correct, inverse_correct, times_correct]
  rfl

theorem sourcePair_correct (cs : Clauses) (p q : S cs × S cs) :
    sourcePair cs (code cs p.1, code cs p.2) (code cs q.1, code cs q.2) = EIGOrbitDecision.sourcePair (Values cs) p q := by
  unfold sourcePair EIGOrbitDecision.sourcePair
  dsimp only
  generalize derive : q.1.1 - p.1.1 = shift
  obtain ⟨v,h⟩ := shift
  let a : Site (K cs) := (v,h)
  let d := EIGConstructiveLifts.correctionLabels (R := RuleFor cs) (Layout cs) (Wires cs) (Values cs) a
  have tr : plusSite (site cs p.1.1) (site cs q.1.1) = site cs a := by
    rw [plusSite_correct]
    apply congrArg (site cs)
    change p.1.1 + q.1.1 = (v,h)
    have sub : q.1.1 - p.1.1 = q.1.1 + p.1.1 :=
      (sub_eq_add_neg _ _).trans (congrArg (q.1.1 + ·) (site_self_neg p.1.1))
    exact (add_comm _ _).trans (sub.symm.trans derive)
  have test : decide (plusSite (site cs p.2.1) (site cs a) = site cs q.2.1) =
      decide (p.2.1 + a = q.2.1) := by
    rw [plusSite_correct]
    have eq : site cs (p.2.1 + a) = site cs q.2.1 ↔ p.2.1 + a = q.2.1 :=
      ⟨fun h => (siteIndex (K cs)).injective (Fin.ext h), congrArg _⟩
    by_cases yes : p.2.1 + a = q.2.1
    · simp [yes]
    · have no : site cs (p.2.1 + a) ≠ site cs q.2.1 := fun h => yes (eq.mp h)
      simp [yes, no]
  let shiftCode := plusSite (site cs p.1.1) (site cs q.1.1)
  change (decide (plusSite (site cs p.2.1) shiftCode = site cs q.2.1) &&
    pairMembership cs (site cs q.1.1) (site cs q.2.1)
      (required cs (shiftCode / 2) (decide (shiftCode % 2 = 1)) (code cs p.1) (code cs q.1))
      (required cs (shiftCode / 2) (decide (shiftCode % 2 = 1)) (code cs p.2) (code cs q.2))) =
    (if p.2.1 + a = q.2.1 then projectsPair (Layout cs) (Wires cs) q.1.1 q.2.1
      (q.1.2 * (d p.1.1 * p.1.2)⁻¹).val (q.2.2 * (d p.2.1 * p.2.2)⁻¹).val else false)
  have ca : shiftCode = site cs (v,h) := tr
  have ta : decide (plusSite (site cs p.2.1) (site cs (v,h)) = site cs q.2.1) = decide (p.2.1 + a = q.2.1) := test
  rw [ca, ta, (site_parts cs v h).1, (site_parts cs v h).2]
  have b : decide ((toBool h).toNat = 1) = toBool h := by cases toBool h <;> rfl
  rw [b, required_correct, required_correct, pairMembership_correct]
  by_cases step : p.2.1 + a = q.2.1 <;> simp [step, d, a]

def sideCode (cs : Clauses) (p : EIGTransporterGraph.Side (S cs)) : Side := (code cs p.1, p.2)

def pairCode (cs : Clauses) (p : EIGTransporterGraph.Side (S cs) × EIGTransporterGraph.Side (S cs)) : PointPair :=
  (sideCode cs p.1, sideCode cs p.2)

theorem pairTest_correct (cs : Clauses) (p q : EIGTransporterGraph.Side (S cs) × EIGTransporterGraph.Side (S cs)) :
    pairTest cs (pairCode cs p) (pairCode cs q) = EIGFormulaWord.pairTest (toFormula cs) p q := by
  change pairTest cs (pairCode cs p) (pairCode cs q) = EIGOrbitDecision.wreathPair (Values cs) p q
  unfold pairTest pairCode sideCode EIGOrbitDecision.wreathPair
  by_cases left : p.1.2 = p.2.2 <;> by_cases right : q.1.2 = q.2.2 <;>
    simp [left, right]
  exact sourcePair_correct cs (p.1.1, p.2.1) (q.1.1, q.2.1)

theorem locals_correct (cs : Clauses) :
    localCodes cs = (localLabels (Layout cs) (Wires cs)).map (fun a => label cs a.val) := by
  unfold localCodes localLabels
  rw [labelCount, powerOfTwo_value, fieldFuel_length, ← finRange_vals]
  generalize List.finRange (2 ^ FieldCount (W cs) (D cs) (Z cs)) = xs
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    let a := (labelIndex (RuleFor cs) (D cs)).symm n
    have name : label cs a = n.val := by
      exact congrArg Fin.val ((labelIndex (RuleFor cs) (D cs)).apply_symm_apply n)
    have same : localMembership cs 0 n.val = projects (Layout cs) (Wires cs) 0 a := by
      rw [← name, ← site_zero cs, localMembership_correct]
    by_cases member : projects (Layout cs) (Wires cs) 0 a = true
    · simp [localAtCode, a, same, member, ih]
      exact name.symm
    · simp [localAtCode, a, same, member, ih]

theorem points_correct (cs : Clauses) : points cs = (EIGFormulaWord.points (toFormula cs)).map (code cs) := by
  have sitesEq : List.range (siteCount cs) = (sites (K cs)).map (site cs) := by
    simp [sites, site, List.map_map, Function.comp_def, siteCount_correct, EIGRawData.position_width]
  unfold points EIGFormulaWord.points allPoints
  rw [sitesEq, locals_correct]
  simp [List.product, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def, code]

theorem pinPair_correct (cs : Clauses) : pinPair cs = pairCode cs
    ((EIGSourcePin.start _ _ _, false), (EIGSourcePin.finish (EIGGridReduction.pin (EIGFormulaData.data (toFormula cs))), false)) := by
  change (((0, 0), false), ((1, pinCode cs), false)) =
    (((site cs 0, label cs 1), false),
      ((site cs (0, 1), label cs (EIGGridReduction.pin (EIGFormulaData.data (toFormula cs))).val), false))
  rw [site_zero, site_one, zeroCode, pin_correct]

end RSGPaper.EIGRawSource

end

-- From Work_EIGRawOutput
section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace RSGPaper.EIGRawOutput

open OAI.MetricKMedian.Binary.Automatic
open EIGRawGraph EIGNumericRuntime QMCNumericRuntime
open RSGRecognition (Word)

theorem colorCount (points : List Point) : (colorFuel points).length = (orbitals points).length + 3 := by
  simp [colorFuel]

theorem cliqueCount (points : List Point) :
    (cliqueFuel points).length = 2 * ((transporter points).length * (2 * (colorFuel points).length + 1)) + 1 := by
  have prod (L : List Vertex) (r : List Bool) : (L.product r).length = L.length * r.length := List.length_product L r
  simp [cliqueFuel, prod]
  ring

theorem bipCount (points : List Point) : (bipFuel points).length = (uncolored points).length + 1 := by simp [bipFuel]

end RSGPaper.EIGRawOutput

end

-- From Work_EIGRawGraphCorrect
section

set_option autoImplicit false

namespace RSGPaper.EIGRawGraphCorrect

open EIGRawGraph

theorem same_bool {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem difference_correct (q : ℕ) [NeZero q] (a b : ZMod q) :
    difference q a.val b.val = (b - a).val := by
  have below : a.val ≤ b.val + q := by have := ZMod.val_lt a; omega
  have cast : ((b.val + q - a.val : ℕ) : ZMod q) = b - a := by
    rw [Nat.cast_sub below, Nat.cast_add, ZMod.natCast_val, ZMod.natCast_self, add_zero, ZMod.natCast_val, ZMod.cast_id, ZMod.cast_id]
  rw [difference, ← ZMod.val_natCast, cast]

def codeReference (p : EIGTransporterGraph.Ref) : Ref := (p.1.val, p.2)

theorem codeReference_inj : Function.Injective codeReference := by
  intro a b h
  exact Prod.ext (ZMod.val_injective 13 (congrArg Prod.fst h)) (congrArg (fun p : Ref => p.2) h)

theorem allowed_correct (d : EIGReference.Label) : refAllowed d.val = true ↔ EIGReference.allowed d := by
  have eq (x : ℕ) (hx : x < 13) : d.val = x ↔ d = (x : ZMod 13) := by
    calc
      d.val = x ↔ d.val = (x : ZMod 13).val := by rw [ZMod.val_natCast_of_lt hx]
      _ ↔ _ := (ZMod.val_injective 13).eq_iff
  rw [refAllowed, decide_eq_true_eq, EIGReference.allowed, eq 0 (by decide), eq 1 (by decide), eq 3 (by decide)]
  rfl

theorem refEdge_correct (a b : EIGTransporterGraph.Ref) :
    refEdge (codeReference a) (codeReference b) = EIGColorRecognition.refEdge a b := by
  apply same_bool
  rw [EIGColorRecognition.refEdge_correct]
  simp only [refEdge, codeReference, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    difference_correct, allowed_correct, EIGReference.graph, EIGReference.adjacency]
  exact or_congr and_assoc and_assoc

theorem oriented_correct (a b : EIGTransporterGraph.Ref) :
    oriented (codeReference a) (codeReference b) = EIGColorRecognition.orientationTest a b := by
  apply same_bool
  rw [EIGColorRecognition.orientationTest_correct, EIGReference.orientation_iff]
  simp only [oriented, codeReference, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, difference_correct]
  apply and_congr_right
  intro _
  rcases a with ⟨a, side⟩
  cases side
  · simp only [Bool.false_eq_true, if_false]
    have value : (1 : ZMod 13).val = 1 := by decide
    rw [← value, (ZMod.val_injective 13).eq_iff]
  · simp only [if_true]
    have value : (-1 : ZMod 13).val = 12 := by decide
    rw [← value, (ZMod.val_injective 13).eq_iff]

section Codes

variable {X : Type} [DecidableEq X] (code : X → Point)

def codeSide (p : EIGTransporterGraph.Side X) : Side := (code p.1, p.2)

def codePair (p : EIGTransporterGraph.Side X × EIGTransporterGraph.Side X) : PointPair :=
  (codeSide code p.1, codeSide code p.2)

def codeVertex (p : EIGTransporterGraph.Vertex X) : Vertex :=
  (codePair code p.1, (codeReference p.2.1, codeReference p.2.2))

theorem codeSide_inj (inj : Function.Injective code) : Function.Injective (codeSide code) := fun _ _ eq =>
  Prod.ext (inj (congrArg Prod.fst eq)) (congrArg (fun p : Side => p.2) eq)

theorem codePair_inj (inj : Function.Injective code) : Function.Injective (codePair code) := fun _ _ eq =>
  Prod.ext (codeSide_inj code inj (congrArg Prod.fst eq)) (codeSide_inj code inj (congrArg Prod.snd eq))

theorem codeVertex_inj (inj : Function.Injective code) : Function.Injective (codeVertex code) := fun _ _ eq =>
  Prod.ext (codePair_inj code inj (congrArg Prod.fst eq))
    (Prod.ext (codeReference_inj (congrArg (fun x : Vertex => x.2.1) eq))
      (codeReference_inj (congrArg (fun x : Vertex => x.2.2) eq)))

theorem base_correct (inj : Function.Injective code) (a b : EIGTransporterGraph.Vertex X) :
    base (codeVertex code a) (codeVertex code b) = EIGColorRecognition.baseTest a b := by
  apply same_bool
  have sides (x y : EIGTransporterGraph.Side X) : sideEq (codeSide code x) (codeSide code y) = true ↔ x = y :=
    (sideEq_correct _ _).trans (codeSide_inj code inj).eq_iff
  have refs (x y : EIGTransporterGraph.Ref × EIGTransporterGraph.Ref) :
      refPairEq (codeReference x.1, codeReference x.2) (codeReference y.1, codeReference y.2) = true ↔ x = y := by
    rw [refPairEq_correct]
    exact ⟨fun e => Prod.ext (codeReference_inj (congrArg Prod.fst e))
      (codeReference_inj (congrArg (fun p : RefPair => p.2) e)),
      fun e => congrArg (fun p : EIGTransporterGraph.Ref × EIGTransporterGraph.Ref =>
        (codeReference p.1, codeReference p.2)) e⟩
  have differ (x y : Bool) : (!(x == y)) = true ↔ x ≠ y := by cases x <;> cases y <;> decide
  change (((!(a.1.1.2 == b.1.1.2) && sideEq (codeSide code a.1.2) (codeSide code b.1.2)) ||
    (sideEq (codeSide code a.1.1) (codeSide code b.1.1) && !(a.1.2.2 == b.1.2.2))) &&
      refPairEq (codeReference a.2.1, codeReference a.2.2) (codeReference b.2.1, codeReference b.2.2)) = true ↔ _
  simp only [Bool.or_eq_true, Bool.and_eq_true, sides, refs, differ, EIGColorRecognition.baseTest, decide_eq_true_eq]

theorem reference_correct (inj : Function.Injective code) (a b : EIGTransporterGraph.Vertex X) :
    reference (codeVertex code a) (codeVertex code b) = EIGColorRecognition.referenceTest a b := by
  apply same_bool
  change (((refEdge (codeReference a.2.1) (codeReference b.2.1) && refsEq (codeReference a.2.2) (codeReference b.2.2)) ||
    (refsEq (codeReference a.2.1) (codeReference b.2.1) && refEdge (codeReference a.2.2) (codeReference b.2.2))) &&
      pairEq (codePair code a.1) (codePair code b.1)) = true ↔ _
  simp only [refEdge_correct, refsEq_correct, codeReference_inj.eq_iff, Bool.or_eq_true, Bool.and_eq_true,
    pairEq_correct, (codePair_inj code inj).eq_iff, EIGColorRecognition.referenceTest, decide_eq_true_eq]

end Codes

end RSGPaper.EIGRawGraphCorrect

end

-- From Work_EIGRawGraphLists
section

set_option autoImplicit false

namespace RSGPaper.EIGRawGraphLists

open EIGRawGraphCorrect
open EIGNumericRuntime (finRange_vals)

theorem product_map {A B C D : Type} (L : List A) (M : List B) (f : A → C) (g : B → D) :
    (L.map f).product (M.map g) = (L.product M).map (fun p => (f p.1, g p.2)) := by
  simp [List.product, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]

theorem reference_list : EIGRawOutput.refs = EIGOutputEnumeration.references.map codeReference := by
  unfold EIGRawOutput.refs EIGOutputEnumeration.references EIGOutputEnumeration.modLabels
    EIGOutputEnumeration.bools EIGRawOutput.choices
  rw [← finRange_vals]
  have vals : ((List.finRange 13).map (ZMod.finEquiv 13 : Fin 13 → ZMod 13)).map ZMod.val =
      (List.finRange 13).map Fin.val := by
    rw [List.map_map]
    congr 1
  have eq := product_map ((List.finRange 13).map (ZMod.finEquiv 13 : Fin 13 → ZMod 13))
    ([false, true] : List Bool) ZMod.val id
  change _ = List.map (fun p : EIGTransporterGraph.Ref => (p.1.val, p.2)) _
  simpa only [List.map_id, vals, id_eq] using eq

section

variable {X : Type} (code : X → EIGRawGraph.Point)

theorem transporter_list (L : List X) : EIGRawOutput.transporter (L.map code) =
    (EIGOutputEnumeration.transporter L).map (codeVertex code) := by
  unfold EIGRawOutput.transporter EIGRawOutput.copies EIGOutputEnumeration.transporter
  rw [reference_list]
  have side : (L.map code).product EIGRawOutput.choices = (L.product EIGOutputEnumeration.bools).map (codeSide code) := by
    change _ = (L.product [false, true]).map (fun p => (code p.1, p.2))
    simpa only [EIGRawOutput.choices, List.map_id, id_eq] using
      product_map L ([false, true] : List Bool) code id
  rw [side, product_map, product_map, product_map]
  rfl

open EIGAmbientLabel EIGKernel EIGShiftAction EIGPointEnumeration in
theorem orbital_list {k w z d : ℕ} {R : Rule w z} (T : TapLayout k d) (wires : List (Wire k w))
    (code : Points R T wires → EIGRawGraph.Point) (inj : Function.Injective code) :
    EIGRawOutput.orbitals ((allPoints T wires).map code) =
      (offdiag T wires).map (fun p => codePair code p.val) := by
  have side : EIGRawOutput.copies ((allPoints T wires).map code) = (sides T wires).map (codeSide code) := by
    unfold EIGRawOutput.copies sides EIGRawOutput.choices
    change _ = ((allPoints T wires).product [false, true]).map (fun p => (code p.1, p.2))
    simpa only [List.map_id, id_eq] using product_map (allPoints T wires) ([false, true] : List Bool) code id
  unfold EIGRawOutput.orbitals offdiag
  rw [side, product_map]
  generalize (sides T wires).product (sides T wires) = L
  induction L with
  | nil => rfl
  | cons pair L ih =>
    have codes : EIGRawGraph.sideEq (codeSide code pair.1) (codeSide code pair.2) = decide (pair.1 = pair.2) := by
      apply same_bool
      rw [EIGRawGraph.sideEq_correct, decide_eq_true_eq, (codeSide_inj code inj).eq_iff]
    by_cases equal : pair.1 = pair.2
    · simp [codes, equal, ih]
    · simp [codes, equal, ih, codePair]

end

end RSGPaper.EIGRawGraphLists

end

-- From Work_EIGRawColorCorrect
section

set_option autoImplicit false

namespace RSGPaper.EIGRawColorCorrect

open EIGRawGraphCorrect

variable {X : Type} [DecidableEq X] (code : X → EIGRawGraph.Point) (inj : Function.Injective code)

include inj in
theorem sideEq_encoded (a b : EIGTransporterGraph.Side X) :
    EIGRawGraph.sideEq (codeSide code a) (codeSide code b) = decide (a = b) := by
  apply same_bool
  rw [EIGRawGraph.sideEq_correct, decide_eq_true_eq, (codeSide_inj code inj).eq_iff]

theorem refEq_encoded (a b : EIGTransporterGraph.Ref) :
    EIGRawGraph.refsEq (codeReference a) (codeReference b) = decide (a = b) := by
  apply same_bool
  rw [EIGRawGraph.refsEq_correct, decide_eq_true_eq, codeReference_inj.eq_iff]

variable (raw : EIGRawGraph.PointPair → EIGRawGraph.PointPair → Bool) (typed : EIGColorRecognition.PairTest X)
variable (matchTest : ∀ a b, raw (codePair code a) (codePair code b) = typed a b)

include inj matchTest in
theorem designated_encoded (u v : X) (a b : EIGTransporterGraph.Vertex X) :
    EIGRawGraph.designated raw (codePair code ((u, false), (v, false))) (codeVertex code a) (codeVertex code b) =
      EIGColorRecognition.designatedTest typed u v a b := by
  unfold EIGRawGraph.designated EIGRawGraph.pairMovesOne EIGRawGraph.refMovesOne EIGColorRecognition.designatedTest
    EIGColorRecognition.oneTest codeVertex codePair
  simp only [sideEq_encoded code inj, refEq_encoded, refEdge_correct]
  exact congrArg₂ (· && ·)
    (by
      have first := matchTest ((u, false), (v, false)) (a.1.1, b.1.1)
      have back := matchTest ((u, false), (v, false)) (b.1.1, a.1.1)
      have second := matchTest ((u, false), (v, false)) (a.1.2, b.1.2)
      have back' := matchTest ((u, false), (v, false)) (b.1.2, a.1.2)
      simp only [codePair] at first back second back'
      rw [first, back, second, back']) rfl

include inj matchTest in
theorem ordered_encoded (a b : EIGTransporterGraph.Vertex X) :
    EIGRawGraph.ordered raw (codeVertex code a) (codeVertex code b) =
      (EIGColorRecognition.forwardPattern typed a b).isSome := by
  have rel := matchTest (EIGColorRecognition.posPair a b) (EIGColorRecognition.negPair a b)
  simp only [codePair, EIGColorRecognition.posPair, EIGColorRecognition.negPair] at rel
  have rawTest :
      EIGRawGraph.ordered raw (codeVertex code a) (codeVertex code b) =
      (!decide (a.1.1 = b.1.1) && typed (EIGColorRecognition.posPair a b) (EIGColorRecognition.negPair a b) &&
        EIGColorRecognition.orientationTest a.2.1 b.2.1 && EIGColorRecognition.orientationTest b.2.2 a.2.2) := by
    unfold EIGRawGraph.ordered EIGRawGraph.positivePair EIGRawGraph.negativePair codeVertex codePair
    simp only [sideEq_encoded code inj, oriented_correct, rel]
    rfl
  rw [rawTest, EIGColorRecognition.forwardPattern]
  by_cases same : (EIGColorRecognition.posPair a b).1 = (EIGColorRecognition.posPair a b).2
  · rw [dif_neg (not_not.mpr same)]
    have same' : a.1.1 = b.1.1 := same
    simp [same']
  · rw [dif_pos same]
    have same' : a.1.1 ≠ b.1.1 := same
    simp only [same', decide_false, Bool.not_false, Bool.true_and]
    by_cases seen : (typed (EIGColorRecognition.posPair a b) (EIGColorRecognition.negPair a b) &&
        EIGColorRecognition.orientationTest a.2.1 b.2.1 && EIGColorRecognition.orientationTest b.2.2 a.2.2) = true
    · simp [seen]
    · simp [Bool.eq_false_iff.mpr seen]

theorem forwardPair {a b : EIGTransporterGraph.Vertex X} {p : EIGTransporterGraph.Offdiag X}
    (h : EIGColorRecognition.forwardPattern typed a b = some p) : p.val = (a.1.1, b.1.1) := by
  unfold EIGColorRecognition.forwardPattern at h
  split at h
  · split at h
    · cases h
      rfl
    · cases h
  · cases h

include matchTest in
theorem rank_encoded (L : List (EIGTransporterGraph.Offdiag X)) (p : EIGTransporterGraph.Offdiag X) :
    (L.map (fun x => codePair code x.val)).findIdx (raw (codePair code p.val)) =
      EIGColorIndex.rank L (fun p q => typed p.val q.val) p := by
  unfold EIGColorIndex.rank
  rw [List.findIdx_map]
  congr 1
  funext q
  exact matchTest p.val q.val

def colorNumber {s : ℕ} (o : Option (Fin s)) : ℕ := (o.map (fun i => i.val + 1)).getD 0

include inj matchTest in
theorem color_encoded {A : Subgroup (Equiv.Perm X)} (L : List (EIGTransporterGraph.Offdiag X))
    (total : ∀ p, p ∈ L) (ok : EIGColorRecognition.Correct A typed) (u v : X) (a b : EIGTransporterGraph.Vertex X) :
    let index := EIGColorIndex.index L total (fun p q => typed p.val q.val) (fun p q => ok p.val q.val)
    EIGRawGraph.color raw (codePair code ((u, false), (v, false))) (L.map (fun r => codePair code r.val))
        (codeVertex code a) (codeVertex code b) = colorNumber (EIGOutputDecision.compiledColor index typed u v a b) := by
  dsimp only
  rw [EIGRawGraph.color, base_correct code inj, reference_correct code inj,
    designated_encoded code inj raw typed matchTest, ordered_encoded code inj raw typed matchTest,
    ordered_encoded code inj raw typed matchTest]
  unfold colorNumber EIGOutputDecision.compiledColor EIGColorRecognition.color
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · cases hf : EIGColorRecognition.forwardPattern typed a b with
        | some s =>
          have shape := forwardPair typed hf
          simp only [Option.isSome_some, if_true, Option.orElse_some, Option.map_some, Option.getD_some]
          change (L.map (fun r => codePair code r.val)).findIdx (raw (codePair code (a.1.1, b.1.1))) + 4 =
            EIGColorIndex.rank L (fun p q => typed p.val q.val) s + 3 + 1
          rw [← shape, rank_encoded code raw typed matchTest]
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, if_false, Option.orElse_none]
          cases hb : EIGColorRecognition.forwardPattern typed b a with
          | some s =>
            have shape := forwardPair typed hb
            simp only [Option.isSome_some, if_true, Option.map_some, Option.getD_some]
            change (L.map (fun r => codePair code r.val)).findIdx (raw (codePair code (b.1.1, a.1.1))) + 4 =
              EIGColorIndex.rank L (fun p q => typed p.val q.val) s + 3 + 1
            rw [← shape, rank_encoded code raw typed matchTest]
          | none => rfl

end RSGPaper.EIGRawColorCorrect

end

-- From Work_EIGRawOutputCorrect
section

set_option autoImplicit false

namespace RSGPaper.EIGRawOutputCorrect

open EIGRawGraphCorrect EIGRawGraphLists EIGRawColorCorrect
open EIGNumericRuntime (finRange_vals)

variable {X : Type} [DecidableEq X] (code : X → EIGRawGraph.Point)

def codeUncolored {q : ℕ} (x : EIGColorLift.Vertex (EIGTransporterGraph.Vertex X) q) : EIGRawGraph.Uncolored :=
  (codeVertex code x.1, x.2.val)

def codeOutput {q r : ℕ} (x : EIGBipartite.Vertex (EIGColorLift.Vertex (EIGTransporterGraph.Vertex X) q) r) : EIGRawGraph.Output :=
  (codeUncolored code x.1, x.2.1.val, x.2.2)

theorem codeUncolored_inj {q : ℕ} [NeZero q] (inj : Function.Injective code) : Function.Injective (codeUncolored (q := q) code) :=
  fun _ _ e => Prod.ext (codeVertex_inj code inj (congrArg Prod.fst e)) (ZMod.val_injective q (congrArg (fun p : EIGRawGraph.Uncolored => p.2) e))

theorem modLabelValues (q : ℕ) [NeZero q] : (EIGOutputEnumeration.modLabels q).map ZMod.val = List.range q := by
  rw [EIGOutputEnumeration.modLabels, List.map_map, ← finRange_vals]
  congr 1
  funext i
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  rfl

theorem clique_encoded (L : List X) (s : ℕ) (colors : (EIGRawOutput.colorFuel (L.map code)).length = s) :
    (EIGRawOutput.cliqueFuel (L.map code)).length = EIGOutputEnumeration.clique L s := by
  rw [EIGRawOutput.cliqueCount, colors, transporter_list code, List.length_map, EIGOutputEnumeration.clique]

theorem uncolored_list (L : List X) (s : ℕ) (colors : (EIGRawOutput.colorFuel (L.map code)).length = s) :
    EIGRawOutput.uncolored (L.map code) = (EIGOutputEnumeration.uncoloredVertices L s).map (codeUncolored code) := by
  rw [EIGRawOutput.uncolored, clique_encoded code L s colors, transporter_list code,
    ← modLabelValues (EIGOutputEnumeration.clique L s), product_map]
  rfl

theorem output_list (L : List X) (s : ℕ) (colors : (EIGRawOutput.colorFuel (L.map code)).length = s) :
    EIGRawOutput.output (L.map code) = (EIGOutputEnumeration.outputVertices L s).map (codeOutput code) := by
  rw [EIGRawOutput.output, EIGRawOutput.bipCount, uncolored_list code L s colors, List.length_map]
  change ((EIGOutputEnumeration.uncoloredVertices L s).map (codeUncolored code)).product
      ((List.range (EIGOutputEnumeration.bipWidth L s)).product EIGRawOutput.choices) = _
  rw [← finRange_vals]
  have right : ((List.finRange (EIGOutputEnumeration.bipWidth L s)).map Fin.val).product EIGRawOutput.choices =
      ((List.finRange (EIGOutputEnumeration.bipWidth L s)).product EIGOutputEnumeration.bools).map
        (fun p => (p.1.val, p.2)) := by
    simpa only [List.map_id, id_eq, EIGRawOutput.choices, EIGOutputEnumeration.bools] using
      product_map (List.finRange (EIGOutputEnumeration.bipWidth L s)) ([false, true] : List Bool) Fin.val id
  rw [right, product_map]
  rfl

theorem band_encoded {q : ℕ} [NeZero q] (fuel : List Bool) (length : fuel.length = q)
    (radius : ℕ) (enough : 2 * radius + 1 ≤ q) (delta : ZMod q) :
    EIGRawOutput.band fuel radius delta.val = EIGOutputDecision.bandCheck q radius delta := by
  apply same_bool
  rw [EIGOutputDecision.bandCheck_correct, EIGRawOutput.band, length, List.take_range, Nat.min_eq_left enough,
    List.any_eq_true, EIGColorLift.Band]
  have values (i : ℕ) (bound : i < 2 * radius + 1) :
      EIGRawGraph.difference q radius i = ((i : ZMod q) - (radius : ZMod q)).val := by
    have r : radius < q := by omega
    have h : i < q := bound.trans_le enough
    rw [← difference_correct q, ZMod.val_natCast_of_lt r, ZMod.val_natCast_of_lt h]
  constructor
  · rintro ⟨i, inside, eq⟩
    have inside := List.mem_range.mp inside
    rw [decide_eq_true_eq, values i inside, (ZMod.val_injective q).eq_iff] at eq
    exact ⟨⟨i, inside⟩, eq⟩
  · rintro ⟨i, equal⟩
    refine ⟨i.val, List.mem_range.mpr i.isLt, ?_⟩
    rw [decide_eq_true_eq, values i.val i.isLt, equal]

theorem uncolored_encoded {q s : ℕ} [NeZero q] (inj : Function.Injective code) (fuel : List Bool)
    (length : fuel.length = q) (wide : 2 * s + 1 ≤ q)
    (rawColor : EIGRawGraph.Vertex → EIGRawGraph.Vertex → ℕ)
    (typedColor : EIGTransporterGraph.Vertex X → EIGTransporterGraph.Vertex X → Option (Fin s))
    (colors : ∀ a b, rawColor (codeVertex code a) (codeVertex code b) = colorNumber (typedColor a b))
    (a b : EIGColorLift.Vertex (EIGTransporterGraph.Vertex X) q) :
    EIGRawOutput.uncoloredAdj fuel rawColor (codeUncolored code a) (codeUncolored code b) =
      EIGOutputDecision.uncoloredCheck typedColor a b := by
  have sameV : EIGRawGraph.vertexEq (codeVertex code a.1) (codeVertex code b.1) = decide (a.1 = b.1) := by
    apply same_bool
    rw [EIGRawGraph.vertexEq_correct, decide_eq_true_eq, (codeVertex_inj code inj).eq_iff]
  have sameLabel : decide (a.2.val ≠ b.2.val) = decide (a.2 ≠ b.2) := by
    apply same_bool
    rw [decide_eq_true_eq, decide_eq_true_eq]
    exact not_congr (ZMod.val_injective q).eq_iff
  have within : (decide (a.1 = b.1) && decide (a.2 ≠ b.2)) = decide (a.1 = b.1 ∧ a.2 ≠ b.2) := by
    by_cases same : a.1 = b.1 <;> simp [same]
  unfold EIGRawOutput.uncoloredAdj EIGOutputDecision.uncoloredCheck codeUncolored
  simp only [sameV, sameLabel, within, colors, length, difference_correct]
  cases h : typedColor a.1 b.1 with
  | none => simp [colorNumber]
  | some c =>
    have radius : 2 * (c.val + 1) + 1 ≤ q := by have := c.isLt; omega
    simp only [colorNumber, Option.map_some, Option.getD_some, Nat.succ_ne_zero, ne_eq, not_false_eq_true,
      decide_true, Bool.true_and]
    rw [band_encoded fuel length _ radius]

theorem adjacency_encoded {q r s : ℕ} [NeZero q] (inj : Function.Injective code) (fuel : List Bool)
    (length : fuel.length = q) (wide : 2 * s + 1 ≤ q)
    (rawColor : EIGRawGraph.Vertex → EIGRawGraph.Vertex → ℕ)
    (typedColor : EIGTransporterGraph.Vertex X → EIGTransporterGraph.Vertex X → Option (Fin s))
    (colors : ∀ a b, rawColor (codeVertex code a) (codeVertex code b) = colorNumber (typedColor a b))
    (a b : EIGBipartite.Vertex (EIGColorLift.Vertex (EIGTransporterGraph.Vertex X) q) r) :
    EIGRawOutput.adjacency fuel rawColor (codeOutput code a) (codeOutput code b) =
      EIGOutputDecision.bipartiteCheck (EIGOutputDecision.uncoloredCheck typedColor) a b := by
  have base : EIGRawGraph.uncoloredEq (codeUncolored code a.1) (codeUncolored code b.1) = decide (a.1 = b.1) := by
    apply same_bool
    rw [EIGRawGraph.uncoloredEq_correct, decide_eq_true_eq, (codeUncolored_inj code inj).eq_iff]
  have label : decide (a.2.1.val = b.2.1.val) = decide (a.2.1 = b.2.1) := by
    apply same_bool
    simp only [decide_eq_true_eq, Fin.val_injective.eq_iff]
  have layer : (!(a.2.2 == b.2.2)) = decide (a.2.2 ≠ b.2.2) := by cases a.2.2 <;> cases b.2.2 <;> decide
  unfold EIGRawOutput.adjacency EIGOutputDecision.bipartiteCheck codeOutput
  rw [layer, base, label, uncolored_encoded code inj fuel length wide rawColor typedColor colors]

end RSGPaper.EIGRawOutputCorrect

end

-- From Work_EIGRuntime
section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace RSGPaper.EIGRuntime

open OAI.MetricKMedian.Binary.Automatic
open EIGRawSource EIGRawGraphCorrect EIGRawGraphLists EIGRawColorCorrect EIGRawOutputCorrect
open EIGPointEnumeration EIGOutputEnumeration EIGSourcePin
open VIGSATParser (Clauses toFormula)

private theorem encode_map {A B : Type} (l : List A) (f : A → B) (raw : B → B → Bool) (typed : A → A → Bool)
    (eq : ∀ a b, raw (f a) (f b) = typed a b) :
    VIGGraphWord.encode (l.map f) raw = VIGGraphWord.encode l typed := by
  unfold VIGGraphWord.encode
  simp only [List.map_map, List.flatMap_map, Function.comp_def, eq]

theorem compile_correct (cs : Clauses) : compile cs = EIGFormulaWord.compile (toFormula cs) := by
  let F := toFormula cs
  let L := EIGFormulaWord.points F
  let O := EIGFormulaWord.orbitals F
  let s := O.length + 3
  let f := code cs
  let t := EIGFormulaWord.pairTest F
  let u : S cs := start _ _ _
  let v : S cs := finish (EIGGridReduction.pin (EIGFormulaData.data F))
  let color := EIGOutputDecision.compiledColor (EIGFormulaWord.distinguish F) t u v
  have orbitals : EIGRawOutput.orbitals (L.map f) = O.map (fun p => codePair f p.val) :=
    orbital_list _ _ f (code_injective cs)
  have count : (EIGRawOutput.colorFuel (L.map f)).length = s := by
    rw [EIGRawOutput.colorCount, orbitals, List.length_map]
  let fuel := EIGRawOutput.cliqueFuel (L.map f)
  have width : fuel.length = clique L s := clique_encoded f L s count
  have size : 2 * s + 1 ≤ clique L s := by
    let vertex : EIGTransporterGraph.Vertex (S cs) := (((u, false), (u, false)), ((0, false), (0, false)))
    have existsVertex : vertex ∈ transporter L := mem_transporter L (mem_allPoints _ _) vertex
    have nonempty : 1 ≤ (transporter L).length := by
      exact List.length_pos_of_mem existsVertex
    unfold clique
    calc
      2 * s + 1 = 1 * (2 * s + 1) := (one_mul _).symm
      _ ≤ (transporter L).length * (2 * s + 1) := Nat.mul_le_mul_right _ nonempty
      _ ≤ _ := by omega
  let rawColor := EIGRawGraph.color (pairTest cs) (pinPair cs) (EIGRawOutput.orbitals (L.map f))
  have colors (a b : EIGTransporterGraph.Vertex (S cs)) :
      rawColor (codeVertex f a) (codeVertex f b) = colorNumber (color a b) := by
    unfold rawColor
    rw [orbitals, pinPair_correct]
    exact color_encoded f (code_injective cs) (pairTest cs) t (pairTest_correct cs)
      O (mem_offdiag _ _) (EIGFormulaWord.pairTest_correct F) u v a b
  unfold compile EIGRawOutput.compile EIGFormulaWord.compile EIGOutputEnumeration.outputWord
  rw [points_correct cs, output_list f L s count]
  apply encode_map
  exact adjacency_encoded f (code_injective cs) fuel width size rawColor color colors

end RSGPaper.EIGRuntime

end
open RSGRecognition RSGPaper

theorem solution :
    ∀ w, EIGGraphWord.Promise (EIGRuntime.reduce w) ∧ (threeSAT w ↔ eigLanguage (EIGRuntime.reduce w)) := by
  have fallback : VIGSATParser.toFormula EIGRuntime.rejectInput = EIGFormulaWord.unsatFormula := by
    have raw : EIGRuntime.rejectInput = VIGSATParser.fromFormula EIGFormulaWord.unsatFormula := rfl
    rw [raw, VIGSATParser.toFormula_fromFormula]
  intro w
  have equality : EIGRuntime.reduce w = EIGFormulaWord.reduce w := by
    simp only [EIGRuntime.reduce, EIGFormulaWord.reduce, EIGRuntime.compile_correct, fallback]
  rw [equality]
  exact EIGFormulaWord.reduce_correct w
