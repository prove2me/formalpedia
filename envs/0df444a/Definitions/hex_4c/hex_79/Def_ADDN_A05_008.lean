-- Prove2me | Definitions.hex_4c.hex_79.Def_ADDN_A05_008
-- name    : ADDN_A05_008
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:32:54.290753+00:00
-- url     : https://prove2.me/theorems/4c799a42-92eb-51ca-8984-241b0cf0a8f3
-- title:
--   ADDN library part A05_008
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackAnchorMatrixWidth`, `Counting.StackGaussianRhsBounds`, `Counting.StackMatrixColumn`, `Counting.StackRationalAddSum`, `Counting.StackRationalAddCorrectness`, `Counting.StackRationalAddOutput`, `Counting.StackRationalAddComplete`, `Counting.StackRationalAddCall`, `Counting.StackRowAddStep`, `Counting.StackRowDotStep`, `Counting.StackRowDotLoop`, `Counting.StackRowAddLoop`, `Counting.StackRowAddHeader`, `Counting.StackRowDot`, `Counting.StackRowDotBounds`, `Counting.StackGaussianNormalEntry`, `Counting.StackGaussianNormalEmit`, `Counting.StackGaussianPivotCorrectness`, `Counting.StackRowAdd` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A04_006`, `Definitions.Def_ADDN_A04_011`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_9c.hex_a7.Def_ADDN_A04_006
import Definitions.hex_3f.hex_4b.Def_ADDN_A04_011

section
namespace Counting.StackMachine.AnchorMatrix
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def widthRoles : FullListWorkspace 33 :=
  ⟨![0,1,2,3,42,4,5,6,7,8,9,10,11,12,13,14,15],by decide⟩
abbrev popWidth : Routine 48 := ⟨1,fun control=>if control=0 then .pop 42 1 1 1 else .halt⟩
private theorem popWidth_executes (store : Store 48) (bits : List Bool) (content : store 42=true::bits) :
    Executes popWidth store 1 (Function.update store 42 bits) := by
  refine ⟨⟨1,_⟩,?_,?_,rfl⟩
  · simp [Machine.run,step,popWidth,content]
    funext r
    cases decision : instDecidableEqFin 50 r 42 with
    | isTrue same => simp [Function.update,same]
    | isFalse different => simp [Function.update,different]
  · simp [step,popWidth]
abbrev measureWidth : Routine 48 := sequence (ofProgram (ListPrograms.copyProgram 47 22 0 39))
  (sequence (pushBit 1 true) (sequence (readListHeader 33 widthRoles)
    (sequence popWidth (sequence (clear 0) (clear 1)))))
theorem measureWidth_executes (store : Store 48) (coefficients : List Rat) (rhs : Rat)
    (encoded : store 22=Encoding.rationalRow.encode (coefficients++[rhs]))
    (sourceEmpty : store 0=[]) (flagEmpty : store 1=[]) (copyEmpty : store 39=[])
    (empty : ∀ i : Fin 17,i∈({2,3,4,5,8,11,12,13,14,15,16}:Finset (Fin 17)) → store (widthRoles i)=[]) :
    ∃ time ≤ 2000*((store 22).length+1)^3,
      Executes measureWidth store time (Function.update store 42 (List.replicate coefficients.length true)) := by
  let copied := Function.update store 0 (store 22)
  have a := copy_executes 47 (22:Fin 50) 0 39 (by decide) (by decide) (by decide) store copyEmpty
  simp only [sourceEmpty,List.append_nil] at a
  change Executes _ store (5*(store 22).length+2) copied at a
  let ready := Function.update copied 1 [true]
  have b := pushBit_executes (1:Fin 50) true copied
  have bs : Function.update copied 1 (true::copied 1)=ready := by simp [copied,ready,flagEmpty]
  rw [bs] at b
  obtain ⟨headerTime,headerBound,c⟩ := readListHeader_canonical 33 widthRoles ready true [] rfl
    (by
      intro i member
      have e:=empty i member
      fin_cases i <;> simp_all [ready,copied,widthRoles])
    (Encoding.framed Encoding.rational) (by intro value;rw [Encoding.framed_length];omega)
    (coefficients++[rhs]) [] (by simpa [ready,copied,widthRoles,Encoding.rationalRow] using encoded)
  let stream := Encoding.sequence (Encoding.framed Encoding.rational) (coefficients++[rhs])
  let parsed := Function.update (Function.update ready 0 stream) 42 (List.replicate (coefficients.length+1) true)
  have cs : Function.update (Function.update ready (widthRoles 0)
      (Encoding.sequence (Encoding.framed Encoding.rational) (coefficients++[rhs])++[]))
      (widthRoles 4) (List.replicate (coefficients++[rhs]).length true)=parsed := by
    simp [parsed,stream,widthRoles]
  rw [cs] at c
  have d := popWidth_executes parsed (List.replicate coefficients.length true)
    (by simp [parsed,List.replicate_succ])
  let counted := Function.update (Function.update ready 0 stream) 42 (List.replicate coefficients.length true)
  have ds : Function.update parsed 42 (List.replicate coefficients.length true)=counted := by
    simp [parsed,counted]
  rw [ds] at d
  have e := clear_executes (0:Fin 50) counted
  let cleared := Function.update (Function.update ready 0 []) 42 (List.replicate coefficients.length true)
  have es : Function.update counted 0 []=cleared := by
    funext r;by_cases r0:r=0 <;> by_cases r42:r=42 <;> simp_all [counted,cleared]
  rw [es] at e
  change Executes _ counted (stream.length+1) cleared at e
  have f := clear_executes (1:Fin 50) cleared
  have fs : Function.update cleared 1 []=Function.update store 42 (List.replicate coefficients.length true) := by
    funext r;by_cases r0:r=0 <;> by_cases r1:r=1 <;> by_cases r42:r=42 <;>
      simp_all [cleared,ready,copied]
  rw [fs] at f
  change Executes _ cleared 2 _ at f
  have composed := a.sequence (b.sequence (c.sequence (d.sequence (e.sequence f))))
  refine ⟨_,?_,composed⟩
  have streamBound : stream.length ≤ (store 22).length := by
    rw [encoded]
    change stream.length ≤ (Encoding.natural.encode (coefficients++[rhs]).length++stream).length
    simp only [List.length_append];omega
  have linear : (store 22).length+1 ≤ ((store 22).length+1)^3 := Nat.le_self_pow (by decide) _
  change headerTime ≤ 1820*((store 22).length+1)^3 at headerBound
  omega
end Counting.StackMachine.AnchorMatrix
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.GaussianRhs
open Routine DirectedCounting.VerifiedGaussianAnchorSolver
theorem selected_sequence_length (rows : List (List Rat)) (values : List Rat) (column : Nat)
    (selected : List.Forall₂ (fun row value => row[column]?=some value) rows values) :
    (Encoding.sequence (Encoding.framed Encoding.rational) values).length ≤
      (Encoding.sequence (Encoding.framed Encoding.rationalRow) rows).length := by
  induction selected with
  | nil => rfl
  | @cons row value rows values selected tail ih =>
    have valueBound := RowScale.member_row_length_le row value (List.mem_of_getElem? selected)
    simp only [Encoding.sequence,List.length_append,Encoding.framed_length]
    omega
theorem extract_executes_polynomial (rows : List (List Rat)) (values : List Rat) (column : Nat)
    (selected : List.Forall₂ (fun row value => row[column]?=some value) rows values) :
    ∃ time ≤ 2000*((Encoding.rationalMatrix.encode rows).length+column+2)^2,
      Executes extract (state (Encoding.rationalMatrix.encode rows) [] column (List.replicate rows.length true) []) time
        (state [] (Encoding.rationalRow.encode values) column [] []) := by
  let size := (Encoding.rationalMatrix.encode rows).length
  obtain ⟨time,bounded,ran⟩ := extract_executes rows values column selected size
    (fun row present => Encoding.framedList_member_length_le Encoding.rationalRow rows row present)
  have valuesBound := selected_sequence_length rows values column selected
  have countBound := Encoding.framedList_count_le Encoding.rationalRow rows
  have splitSize : size=(Encoding.natural.encode rows.length).length+
      (Encoding.sequence (Encoding.framed Encoding.rationalRow) rows).length := List.length_append
  have bitsBound : rows.length.bits.length ≤ (Encoding.natural.encode rows.length).length := by
    rw [Encoding.natural_length,Encoding.bits_length]
    omega
  change rows.length ≤ size at countBound
  have productBound := Nat.mul_le_mul countBound
    (show 100*(size+column+2)+2 ≤ 102*(size+column+2) by omega)
  refine ⟨time,?_,ran⟩
  change _≤2000*(size+column+2)^2
  nlinarith
theorem augmented_selected {q : Nat} (system : RationalSystem q) :
    List.Forall₂ (fun row value => row[q]?=some value)
      (StoredGaussian.augmentedMatrix system) (List.ofFn system.rhs) := by
  apply List.forall₂_iff_get.mpr
  refine ⟨by simp,?_⟩
  intro i first second
  simp [StoredGaussian.augmentedMatrix,StoredGaussian.augmentedRow]
theorem extract_augmented {q : Nat} (system : RationalSystem q) :
    ∃ time ≤ 2000*((Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)).length+q+2)^2,
      Executes extract
        (state (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)) [] q (List.replicate q true) []) time
        (state [] (Encoding.rationalRow.encode (List.ofFn system.rhs)) q [] []) := by
  simpa only [StoredGaussian.augmentedMatrix_length] using
    extract_executes_polynomial (StoredGaussian.augmentedMatrix system) (List.ofFn system.rhs) q (augmented_selected system)
end Counting.StackMachine.GaussianRhs
end
section
namespace Counting.StackMachine.MatrixColumn
open Routine
set_option backward.isDefEq.respectTransparency false
def file (source output localIndex localCount matrix index count : List Bool) : Fin 16 → List Bool :=
  ![source,output,[],[],localIndex,[],[],[],[],[],localCount,[],[],matrix,index,count]
def roles : Fin 13 ↪ Fin 16 := ⟨fun r => ⟨r.val,by omega⟩,
  by intro a b equal;apply Fin.ext;exact congrArg (fun r : Fin 16 => r.val) equal⟩
abbrev copyInputs : Routine 14 := sequence (ofProgram (ListPrograms.copyProgram 13 13 0 6))
  (sequence (ofProgram (ListPrograms.copyProgram 13 14 4 6)) (ofProgram (ListPrograms.copyProgram 13 15 10 6)))
abbrev readColumn : Routine 14 := sequence copyInputs
  (sequence (relocate GaussianRhs.extract roles) (clear 4))
theorem column_length_le (rows : List (List Rat)) (values : List Rat) (column : Nat)
    (selected : List.Forall₂ (fun row value => row[column]?=some value) rows values) :
    (Encoding.rationalRow.encode values).length ≤ (Encoding.rationalMatrix.encode rows).length := by
  have fields := GaussianRhs.selected_sequence_length rows values column selected
  change (Encoding.natural.encode values.length++_).length ≤ (Encoding.natural.encode rows.length++_).length
  rw [← selected.length_eq]
  simp only [List.length_append]
  omega
theorem copyInputs_executes (matrix index count : List Bool) :
    Executes copyInputs (file [] [] [] [] matrix index count)
      (5*matrix.length+5*index.length+5*count.length+8)
      (file matrix [] index count matrix index count) := by
  have matrixRun := copy_executes 13 (13 : Fin 16) 0 6 (by decide) (by decide) (by decide) (file [] [] [] [] matrix index count) rfl
  have matrixStore : Function.update (file [] [] [] [] matrix index count) 0 (matrix++[])=(file matrix [] [] [] matrix index count) := by
    funext r;fin_cases r <;> simp [file]
  change Executes _ _ (5*matrix.length+2) (Function.update (file [] [] [] [] matrix index count) 0 (matrix++[])) at matrixRun
  rw [matrixStore] at matrixRun
  have indexRun := copy_executes 13 (14 : Fin 16) 4 6 (by decide) (by decide) (by decide) (file matrix [] [] [] matrix index count) rfl
  have indexStore : Function.update (file matrix [] [] [] matrix index count) 4 (index++[])=(file matrix [] index [] matrix index count) := by
    funext r;fin_cases r <;> simp [file]
  change Executes _ _ (5*index.length+2) (Function.update (file matrix [] [] [] matrix index count) 4 (index++[])) at indexRun
  rw [indexStore] at indexRun
  have countRun := copy_executes 13 (15 : Fin 16) 10 6 (by decide) (by decide) (by decide) (file matrix [] index [] matrix index count) rfl
  have countStore : Function.update (file matrix [] index [] matrix index count) 10 (count++[])=(file matrix [] index count matrix index count) := by
    funext r;fin_cases r <;> simp [file]
  change Executes _ _ (5*count.length+2) (Function.update (file matrix [] index [] matrix index count) 10 (count++[])) at countRun
  rw [countStore] at countRun
  convert matrixRun.sequence (indexRun.sequence countRun) using 1
  omega
theorem readColumn_executes (rows : List (List Rat)) (values : List Rat) (column : Nat)
    (selected : List.Forall₂ (fun row value => row[column]?=some value) rows values) :
    ∃ time ≤ 2020*((Encoding.rationalMatrix.encode rows).length+column+2)^2,
      Executes readColumn
        (file [] [] [] [] (Encoding.rationalMatrix.encode rows)
          (List.replicate (column+1) true) (List.replicate rows.length true)) time
        (file [] (Encoding.rationalRow.encode values) [] [] (Encoding.rationalMatrix.encode rows)
          (List.replicate (column+1) true) (List.replicate rows.length true)) := by
  let matrix := Encoding.rationalMatrix.encode rows
  let index := List.replicate (column+1) true
  let count := List.replicate rows.length true
  have copied := copyInputs_executes matrix index count
  obtain ⟨extractTime,extractBound,extracted⟩ := GaussianRhs.extract_executes_polynomial rows values column selected
  have called : Executes (relocate GaussianRhs.extract roles)
      (file matrix [] index count matrix index count) extractTime
      (file [] (Encoding.rationalRow.encode values) index [] matrix index count) := by
    apply relocate_executes_frame GaussianRhs.extract roles _ _ _ _ extractTime _ _ _ extracted
    · funext r;fin_cases r <;> simp [file,roles,GaussianRhs.state,GaussianRhs.file,index,count,matrix]
    · intro r;fin_cases r <;> simp [file,roles,GaussianRhs.state,GaussianRhs.file,index,count,matrix]
    · intro r outside
      fin_cases r
      all_goals first | exact False.elim (outside 0 rfl) | exact False.elim (outside 1 rfl) |
        exact False.elim (outside 10 rfl) | simp [file]
  have cleared := clear_executes (4 : Fin 16)
    (file [] (Encoding.rationalRow.encode values) index [] matrix index count)
  have clearedStore : Function.update (file [] (Encoding.rationalRow.encode values) index [] matrix index count) 4 [] =
      file [] (Encoding.rationalRow.encode values) [] [] matrix index count := by
    funext r;fin_cases r <;> simp [file]
  change Executes (clear 4) _ (index.length+1)
    (Function.update (file [] (Encoding.rationalRow.encode values) index [] matrix index count) 4 []) at cleared
  rw [clearedStore] at cleared
  refine ⟨_,?_,copied.sequence (called.sequence cleared)⟩
  have countBound := Encoding.framedList_count_le Encoding.rationalRow rows
  change rows.length ≤ matrix.length at countBound
  change extractTime ≤ 2000*(matrix.length+column+2)^2 at extractBound
  simp only [index,count,List.length_replicate]
  have linear : matrix.length+column+2 ≤ (matrix.length+column+2)^2 := by nlinarith
  change _≤2020*(matrix.length+column+2)^2
  omega
end Counting.StackMachine.MatrixColumn
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RationalArithmetic.Addition
open Routine
def sumRoles : Fin 12 ↪ Fin 22 := ⟨![12,9,6,7,13,14,15,16,4,5,10,17],by decide⟩
abbrev sumRoutine : Routine 20 := relocate Signed.additionRoutine sumRoles
abbrev clearInputs : Routine 20 := sequence (clear 0) (clear 1)
abbrev prepare : Routine 20 := sequence products (sequence sumRoutine clearInputs)
theorem sum_executes (a b c d left right denominator : List Bool) (sa sc : Bool) :
    ∃ time ≤ 12*(left.length+right.length)+19,
      Executes sumRoutine (file a b c d [sa] [sc] left right denominator [] [] []) time
        (file a b c d [] [] [] [] denominator (Signed.addBits sa sc left right).2
          [(Signed.addBits sa sc left right).1] []) := by
  obtain ⟨time,bounded,ran⟩ := Signed.addition_executes sa sc [] left right
  have restricted : (file a b c d [sa] [sc] left right denominator [] [] []) ∘ sumRoles =
      Signed.file [] left right [sa] [sc] [] [] [] [] := by
    funext r; fin_cases r <;> simp [file,Signed.file,sumRoles]
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame Signed.additionRoutine sumRoles _ _ _ _ time restricted _ _ ran
  · intro source; fin_cases source <;> simp [file,Signed.file,sumRoles]
  · intro r outside
    fin_cases r
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · exact False.elim (outside 8 rfl)
    · exact False.elim (outside 9 rfl)
    · exact False.elim (outside 2 rfl)
    · exact False.elim (outside 3 rfl)
    · simp [file]
    · exact False.elim (outside 1 rfl)
    · exact False.elim (outside 10 rfl)
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
theorem clearInputs_executes (a b c d denominator numerator sign : List Bool) :
    Executes clearInputs (file a b c d [] [] [] [] denominator numerator sign []) (a.length+b.length+3)
      (file [] [] c d [] [] [] [] denominator numerator sign []) := by
  have first := clear_executes (registers := 20) 0 (file a b c d [] [] [] [] denominator numerator sign [])
  have firstStore : Function.update (file a b c d [] [] [] [] denominator numerator sign []) 0 [] =
      file [] b c d [] [] [] [] denominator numerator sign [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes (clear 0) _ (a.length+1)
    (Function.update (file a b c d [] [] [] [] denominator numerator sign []) 0 []) at first
  rw [firstStore] at first
  have second := clear_executes (registers := 20) 1 (file [] b c d [] [] [] [] denominator numerator sign [])
  have secondStore : Function.update (file [] b c d [] [] [] [] denominator numerator sign []) 1 [] =
      file [] [] c d [] [] [] [] denominator numerator sign [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes (clear 1) _ (b.length+1)
    (Function.update (file [] b c d [] [] [] [] denominator numerator sign []) 1 []) at second
  rw [secondStore] at second
  have composed := first.sequence second
  convert composed using 1
  omega
def rawSum (sa sc : Bool) (a b c d : Nat) : Bool × List Bool := Signed.addBits sa sc (a*d).bits (c*b).bits
theorem prepare_executes (a b c d : List Bool) (sa sc : Bool) :
    ∃ time ≤ 260000*(a.length+b.length+c.length+d.length+1)^3,
      Executes prepare (file a b c d [sa] [sc] [] [] [] [] [] []) time
        (file [] [] c d [] [] [] [] (Encoding.value b*Encoding.value d).bits
          (rawSum sa sc (Encoding.value a) (Encoding.value b) (Encoding.value c) (Encoding.value d)).2
          [(rawSum sa sc (Encoding.value a) (Encoding.value b) (Encoding.value c) (Encoding.value d)).1] []) := by
  let sum := rawSum sa sc (Encoding.value a) (Encoding.value b) (Encoding.value c) (Encoding.value d)
  obtain ⟨productTime,productBound,productsRan⟩ := products_executes a b c d [sa] [sc]
  obtain ⟨sumTime,sumBound,sumRan⟩ := sum_executes a b c d (Encoding.value a*Encoding.value d).bits
    (Encoding.value c*Encoding.value b).bits (Encoding.value b*Encoding.value d).bits sa sc
  have cleared := clearInputs_executes a b c d (Encoding.value b*Encoding.value d).bits sum.2 [sum.1]
  refine ⟨_,?_,productsRan.sequence (sumRan.sequence cleared)⟩
  have left := NaturalCall.product_bits_length a d
  have right := NaturalCall.product_bits_length c b
  have linear : a.length+b.length+c.length+d.length+1 ≤ (a.length+b.length+c.length+d.length+1)^3 := by
    have square := Nat.one_le_pow' 2 (a.length+b.length+c.length+d.length)
    have product := Nat.mul_le_mul_left (a.length+b.length+c.length+d.length+1) square
    nlinarith
  omega
end Counting.StackMachine.RationalArithmetic.Addition
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RationalArithmetic.Addition
open Routine
def normalizeRoles : Fin 16 ↪ Fin 22 := ⟨![9,8,11,0,1,10,12,13,14,15,16,17,18,19,20,21],by decide⟩
abbrev normalized : Routine 20 := relocate normalizationRoutine normalizeRoles
abbrev additionRoutine : Routine 20 := sequence prepare normalized
theorem normalized_executes (c d numerator denominator sign : List Bool) :
    ∃ time ≤ 1400000*(numerator.length+denominator.length+1)^3,
      Executes normalized (file [] [] c d [] [] [] [] denominator numerator sign []) time
        (file (reducedMagnitude (Encoding.value numerator) (Encoding.value denominator)).bits
          (reducedDenominator (Encoding.value numerator) (Encoding.value denominator)).bits
          c d [] [] [] [] denominator numerator sign (Nat.gcd (Encoding.value numerator) (Encoding.value denominator)).bits) := by
  obtain ⟨time,bounded,ran⟩ := normalization_executes numerator denominator sign
  have restricted : (file [] [] c d [] [] [] [] denominator numerator sign []) ∘ normalizeRoles =
      RationalArithmetic.file numerator denominator [] [] [] sign := by
    funext r; fin_cases r <;> simp [file,RationalArithmetic.file,normalizeRoles]
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame normalizationRoutine normalizeRoles _ _ _ _ time restricted _ _ ran
  · intro source; fin_cases source <;> simp [file,RationalArithmetic.file,normalizeRoles]
  · intro r outside
    fin_cases r
    · exact False.elim (outside 3 rfl)
    · exact False.elim (outside 4 rfl)
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · exact False.elim (outside 2 rfl)
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
theorem addition_executes (a b c d : List Bool) (sa sc : Bool) :
    ∃ time ≤ 13000000*(a.length+b.length+c.length+d.length+1)^3,
      Executes additionRoutine (file a b c d [sa] [sc] [] [] [] [] [] []) time
        (file
          (reducedMagnitude (Encoding.value (rawSum sa sc (Encoding.value a) (Encoding.value b) (Encoding.value c) (Encoding.value d)).2)
            (Encoding.value b*Encoding.value d)).bits
          (reducedDenominator (Encoding.value (rawSum sa sc (Encoding.value a) (Encoding.value b) (Encoding.value c) (Encoding.value d)).2)
            (Encoding.value b*Encoding.value d)).bits
          c d [] [] [] [] (Encoding.value b*Encoding.value d).bits
          (rawSum sa sc (Encoding.value a) (Encoding.value b) (Encoding.value c) (Encoding.value d)).2
          [(rawSum sa sc (Encoding.value a) (Encoding.value b) (Encoding.value c) (Encoding.value d)).1]
          (Nat.gcd (Encoding.value (rawSum sa sc (Encoding.value a) (Encoding.value b) (Encoding.value c) (Encoding.value d)).2)
            (Encoding.value b*Encoding.value d)).bits) := by
  let sum := rawSum sa sc (Encoding.value a) (Encoding.value b) (Encoding.value c) (Encoding.value d)
  obtain ⟨prepareTime,prepareBound,prepared⟩ := prepare_executes a b c d sa sc
  obtain ⟨normalTime,normalBound,normalRan⟩ := normalized_executes c d sum.2
    (Encoding.value b*Encoding.value d).bits [sum.1]
  rw [Encoding.value_bits] at normalRan
  refine ⟨_,?_,prepared.sequence normalRan⟩
  have left := NaturalCall.product_bits_length a d
  have right := NaturalCall.product_bits_length c b
  have denominator := NaturalCall.product_bits_length b d
  have sumBound := Signed.addBits_length sa sc (Encoding.value a*Encoding.value d).bits (Encoding.value c*Encoding.value b).bits
  change sum.2.length ≤ _ at sumBound
  have power := Nat.pow_le_pow_left
    (show sum.2.length+(Encoding.value b*Encoding.value d).bits.length+1 ≤
      2*(a.length+b.length+c.length+d.length+1) by omega) 3
  have positive := Nat.one_le_pow' 3 (a.length+b.length+c.length+d.length)
  nlinarith
theorem rawSum_value (sa sc : Bool) (a b c d : Nat) :
    Signed.value (rawSum sa sc a b c d).1 (rawSum sa sc a b c d).2 =
      Encoding.signedValue sa a*(d:Int)+Encoding.signedValue sc c*(b:Int) := by
  have sum := Signed.addBits_value sa sc (a*d).bits (c*b).bits
  change Signed.value (rawSum sa sc a b c d).1 (rawSum sa sc a b c d).2 = _ at sum
  rw [sum]
  simp only [Signed.value,Encoding.value_bits]
  cases sa <;> cases sc <;> simp [Encoding.signedValue]
theorem addition_spec (sa sc : Bool) (a b c d : Nat) (bpos : b ≠ 0) (dpos : d ≠ 0) :
    mkRat (Signed.value (rawSum sa sc a b c d).1 (rawSum sa sc a b c d).2) (b*d) =
      mkRat (Encoding.signedValue sa a) b + mkRat (Encoding.signedValue sc c) d := by
  rw [Rat.mkRat_add_mkRat _ _ bpos dpos,rawSum_value]
theorem addition_encoding (sa sc : Bool) (a b c d : Nat) (bpos : b ≠ 0) (dpos : d ≠ 0) :
    Encoding.integer.encode (Encoding.signedValue (rawSum sa sc a b c d).1
      (reducedMagnitude (Encoding.value (rawSum sa sc a b c d).2) (b*d)))++
      Encoding.natural.encode (reducedDenominator (Encoding.value (rawSum sa sc a b c d).2) (b*d)) =
    Encoding.rational.encode (mkRat (Encoding.signedValue sa a) b + mkRat (Encoding.signedValue sc c) d) := by
  rw [← addition_spec sa sc a b c d bpos dpos]
  exact (rational_encode_reduced _ _ _).symm
end Counting.StackMachine.RationalArithmetic.Addition
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RationalArithmetic.Addition
open Routine
abbrev formatRoutine : Routine 20 := relocate formatNormalized normalizeRoles
abbrev outputRoutine : Routine 20 := sequence formatRoutine (move 19 8 1 12)
theorem output_executes (c d numerator denominator common : List Bool) (magnitude divisor : Nat) (sign : Bool) :
    ∃ time ≤ denominator.length+17*magnitude.bits.length+17*divisor.bits.length+51,
      Executes outputRoutine (file magnitude.bits divisor.bits c d [] [] [] [] denominator numerator [sign] common) time
        (file [] (Encoding.integer.encode (Encoding.signedValue sign magnitude)++Encoding.natural.encode divisor)
          c d [] [] [] [] [] numerator [] common) := by
  obtain ⟨formatTime,formatBound,formatted⟩ := formatNormalized_executes numerator denominator common magnitude divisor sign
  have restricted : (file magnitude.bits divisor.bits c d [] [] [] [] denominator numerator [sign] common) ∘ normalizeRoles =
      RationalArithmetic.file numerator denominator common magnitude.bits divisor.bits [sign] := by
    funext r; fin_cases r <;> simp [file,RationalArithmetic.file,normalizeRoles]
  let encoded := Encoding.integer.encode (Encoding.signedValue sign magnitude)++Encoding.natural.encode divisor
  have localRan : Executes formatRoutine (file magnitude.bits divisor.bits c d [] [] [] [] denominator numerator [sign] common)
      formatTime (file [] [] c d [] [] [] [] encoded numerator [] common) := by
    apply relocate_executes_frame formatNormalized normalizeRoles _ _ _ _ formatTime restricted _ _ formatted
    · intro r; fin_cases r <;> simp [file,RationalArithmetic.file,normalizeRoles,encoded]
    · intro r outside
      fin_cases r
      · exact False.elim (outside 3 rfl)
      · exact False.elim (outside 4 rfl)
      · simp [file]
      · simp [file]
      · simp [file]
      · simp [file]
      · simp [file]
      · simp [file]
      · exact False.elim (outside 1 rfl)
      · simp [file]
      · exact False.elim (outside 5 rfl)
      · simp [file]
      · simp [file]
      · simp [file]
      · simp [file]
      · simp [file]
      · simp [file]
      · simp [file]
      · simp [file]
      · simp [file]
      · simp [file]
      · simp [file]
  have moved := move_executes 19 8 1 12 (by decide) (by decide) (by decide)
    (file [] [] c d [] [] [] [] encoded numerator [] common) rfl
  have result : Function.update (Function.update (file [] [] c d [] [] [] [] encoded numerator [] common) 1 (encoded++[])) 8 [] =
      file [] encoded c d [] [] [] [] [] numerator [] common := by
    funext r; fin_cases r <;> simp [file]
  change Executes (move 19 8 1 12) _ (6*encoded.length+4)
    (Function.update (Function.update (file [] [] c d [] [] [] [] encoded numerator [] common) 1 (encoded++[])) 8 []) at moved
  rw [result] at moved
  refine ⟨_,?_,localRan.sequence moved⟩
  have encodedLen : encoded.length = 2*magnitude.bits.length+2*divisor.bits.length+3 := by
    simp [encoded,Encoding.integer_length,Encoding.natural_length,Signed.signed_natAbs,Encoding.bits_length]
    omega
  rw [encodedLen]
  omega
end Counting.StackMachine.RationalArithmetic.Addition
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RationalArithmetic.Addition
open Routine
def parserRoles : Fin 9 ↪ Fin 22 := ⟨![0,1,2,3,4,5,6,7,8],by decide⟩
abbrev parser : Routine 20 := relocate Pair.parser parserRoles
abbrev completeAddition : Routine 20 := sequence parser (sequence additionRoutine outputRoutine)
def additionFunction (input : List Bool) : List Bool :=
  let sum := rawSum (Pair.firstSign input) (Pair.secondSign input)
    (Encoding.value (Pair.first input).first) (Encoding.value (Pair.first input).second)
    (Encoding.value (Pair.second input).first) (Encoding.value (Pair.second input).second)
  Encoding.rational.encode (mkRat (Signed.value sum.1 sum.2)
    (Encoding.value (Pair.first input).second*Encoding.value (Pair.second input).second))
theorem parser_executes (input : List Bool) :
    ∃ time ≤ 19*input.length+46,
      Executes parser (file input [] [] [] [] [] [] [] [] [] [] []) time
        (file (Pair.first input).first (Pair.first input).second (Pair.second input).first (Pair.second input).second
          [Pair.firstSign input] [Pair.secondSign input] [] [] [] [] [] []) := by
  obtain ⟨time,bounded,ran⟩ := Pair.parser_executes input
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame Pair.parser parserRoles _ _ _ _ time _ _ _ ran
  · funext r; fin_cases r <;> simp [file,Pair.file,parserRoles]
  · intro r; fin_cases r <;> simp [file,Pair.file,Pair.result,parserRoles]
  · intro r outside
    fin_cases r
    · exact False.elim (outside 0 rfl)
    · exact False.elim (outside 1 rfl)
    · exact False.elim (outside 2 rfl)
    · exact False.elim (outside 3 rfl)
    · exact False.elim (outside 4 rfl)
    · exact False.elim (outside 5 rfl)
    all_goals simp [file]
theorem addition_computes : ComputesIn completeAddition.program additionFunction (Complexity.polynomial 14000000 3) := by
  intro input
  let a := (Pair.first input).first
  let b := (Pair.first input).second
  let c := (Pair.second input).first
  let d := (Pair.second input).second
  let sa := Pair.firstSign input
  let sc := Pair.secondSign input
  let sum := rawSum sa sc (Encoding.value a) (Encoding.value b) (Encoding.value c) (Encoding.value d)
  let numerator := Encoding.value sum.2
  let denominator := Encoding.value b*Encoding.value d
  let magnitude := reducedMagnitude numerator denominator
  let divisor := reducedDenominator numerator denominator
  obtain ⟨parseTime,parseBound,parsedRun⟩ := parser_executes input
  obtain ⟨coreTime,coreBound,coreRan⟩ := addition_executes a b c d sa sc
  obtain ⟨outputTime,outputBound,outputRan⟩ := output_executes c d sum.2 denominator.bits
    (Nat.gcd numerator denominator).bits magnitude divisor sum.1
  obtain ⟨finish,ran,halted,stored⟩ := parsedRun.sequence (coreRan.sequence outputRan)
  refine ⟨parseTime+1+(coreTime+1+outputTime),finish,?_,⟨?_,halted⟩,?_⟩
  · have lengths := Pair.parsed_lengths input
    change a.length+b.length+c.length+d.length+_ ≤ input.length at lengths
    have leftBits := NaturalCall.product_bits_length a d
    have rightBits := NaturalCall.product_bits_length c b
    have sumBits := Signed.addBits_length sa sc (Encoding.value a*Encoding.value d).bits (Encoding.value c*Encoding.value b).bits
    change sum.2.length ≤ _ at sumBits
    have normalizedBits := EncodingPrograms.normalize_length_le sum.2
    rw [Arithmetic.normalize_eq_bits] at normalizedBits
    change numerator.bits.length ≤ sum.2.length at normalizedBits
    have dbits := NaturalCall.product_bits_length b d
    change denominator.bits.length ≤ b.length+d.length at dbits
    have mbits := reducedMagnitude_size numerator denominator
    have vbits := reducedDenominator_size numerator denominator
    rw [← Encoding.bits_length,← Encoding.bits_length] at mbits vbits
    change magnitude.bits.length ≤ numerator.bits.length at mbits
    change divisor.bits.length ≤ denominator.bits.length+1 at vbits
    have power := Nat.pow_le_pow_left (show a.length+b.length+c.length+d.length+1 ≤ input.length+1 by omega) 3
    have linear : input.length+1 ≤ (input.length+1)^3 := by
      have square := Nat.one_le_pow' 2 input.length
      have product := Nat.mul_le_mul_left (input.length+1) square
      nlinarith
    change _ ≤ 14000000*(input.length+1)^3
    omega
  · have start : initial completeAddition.program input = ⟨0,file input [] [] [] [] [] [] [] [] [] [] []⟩ := by
      apply congrArg (Config.mk _)
      funext r; fin_cases r <;> simp [file]
    rw [start]
    exact ran
  · rw [stored]
    change Encoding.integer.encode (Encoding.signedValue sum.1 magnitude)++Encoding.natural.encode divisor = _
    exact (rational_encode_reduced sum.1 numerator denominator).symm
theorem additionFunction_rationals (a b : Rat) :
    additionFunction ((Encoding.product Encoding.rational Encoding.rational).encode (a,b)) = Encoding.rational.encode (a+b) := by
  have sum := addition_spec (Encoding.negative a.num) (Encoding.negative b.num)
    a.num.natAbs a.den b.num.natAbs b.den a.den_nz b.den_nz
  simp only [Encoding.signedValue_negative_natAbs,Rat.mkRat_self] at sum
  simp only [additionFunction,Pair.first_rationals,Pair.second_rationals,
    Pair.firstSign_rationals,Pair.secondSign_rationals,Encoding.value_bits]
  rw [sum]
end Counting.StackMachine.RationalArithmetic.Addition
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RationalAddCall
open Routine
def file (first second output input encoded : List Bool) : Fin 26 → List Bool :=
  ![first,second,output,[],input,encoded,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
def addresses : Fin 22 ↪ Fin 26 := ⟨fun r => ⟨r.val+4,by omega⟩,
  by intro a b equal; apply Fin.ext; have := congrArg (fun r : Fin 26 => r.val) equal; dsimp at this; omega⟩
abbrev prepare : Routine 24 := sequence
  (ofProgram (ListPrograms.copyProgram 23 1 4 3))
  (ofProgram (ListPrograms.copyProgram 23 0 4 3))
abbrev addition : Routine 24 := sequence prepare
  (sequence (relocate (isolate RationalArithmetic.Addition.completeAddition) addresses) (move 23 5 2 3))
theorem prepare_executes (first second : List Bool) :
    Executes prepare (file first second [] [] []) (5*second.length+2+1+(5*first.length+2))
      (file first second [] (first++second) []) := by
  have secondRan := copy_executes 23 1 4 3 (by decide) (by decide) (by decide) (file first second [] [] []) rfl
  have secondStore : Function.update (file first second [] [] []) 4 (second++[]) = file first second [] second [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes _ _ (5*second.length+2) (Function.update (file first second [] [] []) 4 (second++[])) at secondRan
  rw [secondStore] at secondRan
  have firstRan := copy_executes 23 0 4 3 (by decide) (by decide) (by decide) (file first second [] second []) rfl
  have firstStore : Function.update (file first second [] second []) 4 (first++second) = file first second [] (first++second) [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes _ _ (5*first.length+2) (Function.update (file first second [] second []) 4 (first++second)) at firstRan
  rw [firstStore] at firstRan
  exact secondRan.sequence firstRan
theorem addition_executes (first second : List Bool) :
    ∃ time ≤ 500000000*(first.length+second.length+1)^3,
      Executes addition (file first second [] [] []) time
        (file first second (RationalArithmetic.Addition.additionFunction (first++second)) [] []) := by
  let input := first++second
  let value := RationalArithmetic.Addition.additionFunction input
  have prepared := prepare_executes first second
  obtain ⟨time,bounded,ran⟩ := isolate_executes RationalArithmetic.Addition.completeAddition
    RationalArithmetic.Addition.additionFunction (Complexity.polynomial 14000000 3)
    RationalArithmetic.Addition.addition_computes input
  have restricted : (file first second [] input []) ∘ addresses = inputStore 20 input := by
    funext r; fin_cases r <;> simp [file,addresses,inputStore]
  have called : Executes (relocate (isolate RationalArithmetic.Addition.completeAddition) addresses)
      (file first second [] input []) time (file first second [] [] value) := by
    apply relocate_executes_frame (isolate RationalArithmetic.Addition.completeAddition) addresses _ _ _ _ time restricted _ _ ran
    · intro r; fin_cases r <;> simp [file,addresses,outputStore,value]
    · intro r outside
      fin_cases r
      · simp [file]
      · simp [file]
      · simp [file]
      · simp [file]
      · exact False.elim (outside 0 rfl)
      · exact False.elim (outside 1 rfl)
      all_goals simp [file]
  have moved := move_executes 23 5 2 3 (by decide) (by decide) (by decide) (file first second [] [] value) rfl
  have movedStore : Function.update (Function.update (file first second [] [] value) 2 (value++[])) 5 [] =
      file first second value [] [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes _ _ (6*value.length+4)
    (Function.update (Function.update (file first second [] [] value) 2 (value++[])) 5 []) at moved
  rw [movedStore] at moved
  refine ⟨_,?_,prepared.sequence (called.sequence moved)⟩
  have resultBound := computed_length_le RationalArithmetic.Addition.completeAddition
    RationalArithmetic.Addition.additionFunction (Complexity.polynomial 14000000 3)
    RationalArithmetic.Addition.addition_computes input
  change value.length ≤ input.length+14000000*(input.length+1)^3 at resultBound
  change time ≤ 23*(14000000*(input.length+1)^3+input.length+3) at bounded
  have inputLen : input.length=first.length+second.length := List.length_append
  rw [inputLen] at bounded resultBound
  have linear : first.length+second.length+1 ≤ (first.length+second.length+1)^3 := by
    have square := Nat.one_le_pow' 2 (first.length+second.length)
    have product := Nat.mul_le_mul_left (first.length+second.length+1) square
    nlinarith
  omega
theorem addition_rationals (first second : Rat) :
    ∃ time ≤ 500000000*((Encoding.rational.encode first).length+(Encoding.rational.encode second).length+1)^3,
      Executes addition (file (Encoding.rational.encode first) (Encoding.rational.encode second) [] [] []) time
        (file (Encoding.rational.encode first) (Encoding.rational.encode second) (Encoding.rational.encode (first+second)) [] []) := by
  obtain ⟨time,bounded,ran⟩ := addition_executes (Encoding.rational.encode first) (Encoding.rational.encode second)
  have same := RationalArithmetic.Addition.additionFunction_rationals first second
  change RationalArithmetic.Addition.additionFunction (Encoding.rational.encode first++Encoding.rational.encode second) = _ at same
  rw [same] at ran
  exact ⟨time,bounded,ran⟩
end Counting.StackMachine.RationalAddCall
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RowAdd
open Routine EncodingPrograms
def file (left right reversed counter first second sum framed header status auxiliary : List Bool) : Fin 36 → List Bool :=
  ![left,right,reversed,counter,first,second,header,[],sum,framed,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],status,auxiliary,[],[]]
def callRoles : Fin 26 ↪ Fin 36 := ⟨![4,5,8,7,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],by decide⟩
abbrev readLeft : Routine 34 := ofProgram (unframeProgram 33 0 4 7)
abbrev readRight : Routine 34 := ofProgram (unframeProgram 33 1 5 7)
abbrev addItems : Routine 34 := relocate RationalAddCall.addition callRoles
abbrev emitItem : Routine 34 := sequence (frameRoutine 33 8 9 7)
  (ofProgram (ListPrograms.reverseProgram 34 9 2))
abbrev body : Routine 34 := sequence readLeft (sequence readRight
  (sequence addItems (sequence (clear 4) (sequence (clear 5) emitItem))))
theorem readLeft_executes (payload suffix right reversed counter header status : List Bool) :
    Executes readLeft (file (Encoding.frame payload++suffix) right reversed counter [] [] [] [] header status [])
      (5*payload.length+2) (file suffix right reversed counter payload [] [] [] header status []) := by
  let base := file (Encoding.frame payload++suffix) right reversed counter [] [] [] [] header status []
  have start : unframeConfig 33 0 4 7 0 base (Encoding.frame payload++suffix) [] [] =
      (⟨0,base⟩ : Config (unframeProgram 33 0 4 7)) := by
    apply congrArg (Config.mk _)
    change (fun r : Fin 36 => _) = base
    funext r; fin_cases r <;> simp [base,file]
  have ran := unframe_frames 33 0 4 7 (by decide) (by decide) (by decide) base payload suffix []
  rw [start] at ran
  refine ⟨unframeConfig 33 0 4 7 7 base suffix (payload++[]) [],ran,(unframe_halted _ _ _ _ _ _ _ _).1,?_⟩
  change (fun r : Fin 36 => _) = _
  funext r; fin_cases r <;> simp [unframeConfig,base,file]
theorem readRight_executes (left payload suffix reversed counter first header status : List Bool) :
    Executes readRight (file left (Encoding.frame payload++suffix) reversed counter first [] [] [] header status [])
      (5*payload.length+2) (file left suffix reversed counter first payload [] [] header status []) := by
  let base := file left (Encoding.frame payload++suffix) reversed counter first [] [] [] header status []
  have start : unframeConfig 33 1 5 7 0 base (Encoding.frame payload++suffix) [] [] =
      (⟨0,base⟩ : Config (unframeProgram 33 1 5 7)) := by
    apply congrArg (Config.mk _)
    change (fun r : Fin 36 => _) = base
    funext r; fin_cases r <;> simp [base,file]
  have ran := unframe_frames 33 1 5 7 (by decide) (by decide) (by decide) base payload suffix []
  rw [start] at ran
  refine ⟨unframeConfig 33 1 5 7 7 base suffix (payload++[]) [],ran,(unframe_halted _ _ _ _ _ _ _ _).1,?_⟩
  change (fun r : Fin 36 => _) = _
  funext r; fin_cases r <;> simp [unframeConfig,base,file]
theorem addItems_executes (left right reversed counter first second header status : List Bool) :
    ∃ time ≤ 500000000*(first.length+second.length+1)^3,
      Executes addItems (file left right reversed counter first second [] [] header status []) time
        (file left right reversed counter first second (RationalArithmetic.Addition.additionFunction (first++second)) [] header status []) := by
  obtain ⟨time,bounded,ran⟩ := RationalAddCall.addition_executes first second
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame RationalAddCall.addition callRoles _ _ _ _ time _ _ _ ran
  · funext r; fin_cases r <;> simp [file,RationalAddCall.file,callRoles]
  · intro r; fin_cases r <;> simp [file,RationalAddCall.file,callRoles]
  · intro r outside
    fin_cases r
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · exact False.elim (outside 2 rfl)
    all_goals simp [file]
theorem emitItem_executes (left right reversed counter header status sum : List Bool) :
    Executes emitItem (file left right reversed counter [] [] sum [] header status [])
      (9*sum.length+8)
      (file left right ((Encoding.frame sum).reverse++reversed) counter [] [] [] [] header status []) := by
  have framed := frame_executes_updates 33 8 9 7 (by decide) (by decide) (by decide)
    (file left right reversed counter [] [] sum [] header status []) rfl
  have frameStore : Function.update (Function.update (file left right reversed counter [] [] sum [] header status []) 8 [])
      9 (Encoding.frame sum++[]) = file left right reversed counter [] [] [] (Encoding.frame sum) header status [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes (frameRoutine 33 8 9 7) _ (5*sum.length+4)
    (Function.update (Function.update (file left right reversed counter [] [] sum [] header status []) 8 [])
      9 (Encoding.frame sum++[])) at framed
  rw [frameStore] at framed
  have reversedRun := reverse_executes 34 9 2 (by decide)
    (file left right reversed counter [] [] [] (Encoding.frame sum) header status [])
  have reverseStore : Function.update (Function.update (file left right reversed counter [] [] [] (Encoding.frame sum) header status []) 9 [])
      2 ((Encoding.frame sum).reverse++reversed) =
      file left right ((Encoding.frame sum).reverse++reversed) counter [] [] [] [] header status [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes _ _ (2*(Encoding.frame sum).length+1)
    (Function.update (Function.update (file left right reversed counter [] [] [] (Encoding.frame sum) header status []) 9 [])
      2 ((Encoding.frame sum).reverse++reversed)) at reversedRun
  rw [reverseStore] at reversedRun
  convert framed.sequence reversedRun using 1
  rw [Encoding.frame_length]
  omega
theorem body_executes (first second leftSuffix rightSuffix reversed counter header status : List Bool) :
    ∃ time ≤ 700000000*(first.length+second.length+1)^3,
      Executes body (file (Encoding.frame first++leftSuffix) (Encoding.frame second++rightSuffix) reversed counter [] [] [] [] header status []) time
        (file leftSuffix rightSuffix
          ((Encoding.frame (RationalArithmetic.Addition.additionFunction (first++second))).reverse++reversed)
          counter [] [] [] [] header status []) := by
  let sum := RationalArithmetic.Addition.additionFunction (first++second)
  have parsedLeft := readLeft_executes first leftSuffix (Encoding.frame second++rightSuffix) reversed counter header status
  have parsedRight := readRight_executes leftSuffix second rightSuffix reversed counter first header status
  obtain ⟨callTime,callBound,called⟩ := addItems_executes leftSuffix rightSuffix reversed counter first second header status
  have clearedLeft := clear_executes (registers := 34) 4 (file leftSuffix rightSuffix reversed counter first second sum [] header status [])
  have clearedLeftStore : Function.update (file leftSuffix rightSuffix reversed counter first second sum [] header status []) 4 [] =
      file leftSuffix rightSuffix reversed counter [] second sum [] header status [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes (clear 4) _ (first.length+1)
    (Function.update (file leftSuffix rightSuffix reversed counter first second sum [] header status []) 4 []) at clearedLeft
  rw [clearedLeftStore] at clearedLeft
  have clearedRight := clear_executes (registers := 34) 5 (file leftSuffix rightSuffix reversed counter [] second sum [] header status [])
  have clearedRightStore : Function.update (file leftSuffix rightSuffix reversed counter [] second sum [] header status []) 5 [] =
      file leftSuffix rightSuffix reversed counter [] [] sum [] header status [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes (clear 5) _ (second.length+1)
    (Function.update (file leftSuffix rightSuffix reversed counter [] second sum [] header status []) 5 []) at clearedRight
  rw [clearedRightStore] at clearedRight
  have emitted := emitItem_executes leftSuffix rightSuffix reversed counter header status sum
  refine ⟨_,?_,parsedLeft.sequence (parsedRight.sequence (called.sequence (clearedLeft.sequence (clearedRight.sequence emitted))))⟩
  have sumBound := computed_length_le RationalArithmetic.Addition.completeAddition
    RationalArithmetic.Addition.additionFunction (Complexity.polynomial 14000000 3)
    RationalArithmetic.Addition.addition_computes (first++second)
  change sum.length ≤ _ at sumBound
  simp only [List.length_append,Complexity.polynomial] at sumBound
  have linear : first.length+second.length+1 ≤ (first.length+second.length+1)^3 := by
    have square := Nat.one_le_pow' 2 (first.length+second.length)
    have product := Nat.mul_le_mul_left (first.length+second.length+1) square
    nlinarith
  omega
end Counting.StackMachine.RowAdd
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RowDot
open Routine RowAdd
def productRoles : Fin 24 ↪ Fin 36 := ⟨![4,5,8,7,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29],by decide⟩
def sumRoles : Fin 26 ↪ Fin 36 := ⟨![2,8,9,7,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],by decide⟩
abbrev multiplyItems : Routine 34 := relocate RationalCall.multiplication productRoles
abbrev accumulate : Routine 34 := relocate RationalAddCall.addition sumRoles
abbrev cleanup : Routine 34 := sequence (clear 4) (sequence (clear 5)
  (sequence (clear 8) (sequence (clear 2) (move 33 9 2 7))))
abbrev body : Routine 34 := sequence RowAdd.readLeft (sequence RowAdd.readRight
  (sequence multiplyItems (sequence accumulate cleanup)))
theorem multiplyItems_executes (first second : Rat) (left right accumulator counter header status : List Bool) :
    ∃ time ≤ 90000000*((Encoding.rational.encode first).length+(Encoding.rational.encode second).length+1)^3,
      Executes multiplyItems
        (file left right accumulator counter (Encoding.rational.encode first) (Encoding.rational.encode second) [] [] header status []) time
        (file left right accumulator counter (Encoding.rational.encode first) (Encoding.rational.encode second)
          (Encoding.rational.encode (first*second)) [] header status []) := by
  obtain ⟨time,bounded,ran⟩ := RationalCall.multiplication_rationals first second
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame RationalCall.multiplication productRoles _ _ _ _ time _ _ _ ran
  · funext r; fin_cases r <;> simp [file,RationalCall.file,productRoles]
  · intro r; fin_cases r <;> simp [file,RationalCall.file,productRoles]
  · intro r outside
    fin_cases r
    all_goals first | exact False.elim (outside 2 rfl) | simp [file]
theorem accumulate_executes (accumulator product : Rat) (left right counter first second header status : List Bool) :
    ∃ time ≤ 500000000*((Encoding.rational.encode accumulator).length+(Encoding.rational.encode product).length+1)^3,
      Executes accumulate
        (file left right (Encoding.rational.encode accumulator) counter first second (Encoding.rational.encode product) [] header status []) time
        (file left right (Encoding.rational.encode accumulator) counter first second (Encoding.rational.encode product)
          (Encoding.rational.encode (accumulator+product)) header status []) := by
  obtain ⟨time,bounded,ran⟩ := RationalAddCall.addition_rationals accumulator product
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame RationalAddCall.addition sumRoles _ _ _ _ time _ _ _ ran
  · funext r; fin_cases r <;> simp [file,RationalAddCall.file,sumRoles]
  · intro r; fin_cases r <;> simp [file,RationalAddCall.file,sumRoles]
  · intro r outside
    fin_cases r
    all_goals first | exact False.elim (outside 2 rfl) | simp [file]
theorem cleanup_executes (left right accumulator counter first second product next header status : List Bool) :
    Executes cleanup (file left right accumulator counter first second product next header status [])
      (first.length+second.length+product.length+accumulator.length+6*next.length+12)
      (file left right next counter [] [] [] [] header status []) := by
  have clearedfirst := clear_executes (registers:=34) 4 (file left right accumulator counter first second product next header status [])
  have storefirst : Function.update (file left right accumulator counter first second product next header status []) 4 [] = (file left right accumulator counter [] second product next header status []) := by
    funext r; fin_cases r <;> simp [file]
  change Executes (clear 4) _ (first.length+1) (Function.update (file left right accumulator counter first second product next header status []) 4 []) at clearedfirst
  rw [storefirst] at clearedfirst
  have clearedsecond := clear_executes (registers:=34) 5 (file left right accumulator counter [] second product next header status [])
  have storesecond : Function.update (file left right accumulator counter [] second product next header status []) 5 [] = (file left right accumulator counter [] [] product next header status []) := by
    funext r; fin_cases r <;> simp [file]
  change Executes (clear 5) _ (second.length+1) (Function.update (file left right accumulator counter [] second product next header status []) 5 []) at clearedsecond
  rw [storesecond] at clearedsecond
  have clearedproduct := clear_executes (registers:=34) 8 (file left right accumulator counter [] [] product next header status [])
  have storeproduct : Function.update (file left right accumulator counter [] [] product next header status []) 8 [] = (file left right accumulator counter [] [] [] next header status []) := by
    funext r; fin_cases r <;> simp [file]
  change Executes (clear 8) _ (product.length+1) (Function.update (file left right accumulator counter [] [] product next header status []) 8 []) at clearedproduct
  rw [storeproduct] at clearedproduct
  have clearedaccumulator := clear_executes (registers:=34) 2 (file left right accumulator counter [] [] [] next header status [])
  have storeaccumulator : Function.update (file left right accumulator counter [] [] [] next header status []) 2 [] = (file left right [] counter [] [] [] next header status []) := by
    funext r; fin_cases r <;> simp [file]
  change Executes (clear 2) _ (accumulator.length+1) (Function.update (file left right accumulator counter [] [] [] next header status []) 2 []) at clearedaccumulator
  rw [storeaccumulator] at clearedaccumulator
  have moved := move_executes 33 9 2 7 (by decide) (by decide) (by decide) (file left right [] counter [] [] [] next header status []) rfl
  have movedStore : Function.update (Function.update (file left right [] counter [] [] [] next header status []) 2 (next++[])) 9 [] = (file left right next counter [] [] [] [] header status []) := by
    funext r; fin_cases r <;> simp [file]
  change Executes _ _ (6*next.length+4)
    (Function.update (Function.update (file left right [] counter [] [] [] next header status []) 2 (next++[])) 9 []) at moved
  rw [movedStore] at moved
  convert clearedfirst.sequence (clearedsecond.sequence (clearedproduct.sequence (clearedaccumulator.sequence moved))) using 1
  omega
def bodyCost (accumulator first second : Rat) : Nat :=
  let a := (Encoding.rational.encode first).length
  let b := (Encoding.rational.encode second).length
  let old := (Encoding.rational.encode accumulator).length
  let product := (Encoding.rational.encode (first*second)).length
  let next := (Encoding.rational.encode (accumulator+first*second)).length
  90000000*(a+b+1)^3+500000000*(old+product+1)^3+6*a+6*b+product+old+6*next+20
theorem body_executes (accumulator first second : Rat) (leftSuffix rightSuffix counter header status : List Bool) :
    ∃ time ≤ bodyCost accumulator first second,
      Executes body
        (file (Encoding.frame (Encoding.rational.encode first)++leftSuffix)
          (Encoding.frame (Encoding.rational.encode second)++rightSuffix)
          (Encoding.rational.encode accumulator) counter [] [] [] [] header status []) time
        (file leftSuffix rightSuffix (Encoding.rational.encode (accumulator+first*second))
          counter [] [] [] [] header status []) := by
  have parsedLeft := RowAdd.readLeft_executes (Encoding.rational.encode first) leftSuffix
    (Encoding.frame (Encoding.rational.encode second)++rightSuffix) (Encoding.rational.encode accumulator) counter header status
  have parsedRight := RowAdd.readRight_executes leftSuffix (Encoding.rational.encode second) rightSuffix
    (Encoding.rational.encode accumulator) counter (Encoding.rational.encode first) header status
  obtain ⟨mulTime,mulBound,multiplied⟩ := multiplyItems_executes first second leftSuffix rightSuffix
    (Encoding.rational.encode accumulator) counter header status
  obtain ⟨sumTime,sumBound,added⟩ := accumulate_executes accumulator (first*second) leftSuffix rightSuffix counter
    (Encoding.rational.encode first) (Encoding.rational.encode second) header status
  have cleaned := cleanup_executes leftSuffix rightSuffix (Encoding.rational.encode accumulator) counter
    (Encoding.rational.encode first) (Encoding.rational.encode second) (Encoding.rational.encode (first*second))
    (Encoding.rational.encode (accumulator+first*second)) header status
  refine ⟨_,?_,parsedLeft.sequence (parsedRight.sequence (multiplied.sequence (added.sequence cleaned)))⟩
  dsimp only [bodyCost]
  omega
end Counting.StackMachine.RowDot
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RowDot
open Routine RowAdd GaussianBits
abbrev loop : Routine 34 := forEach 3 body
def stepBudget (height : Nat) : Nat := 1000000000*(8*height+10)^3
theorem bodyCost_height (accumulator first second : Rat) (height : Nat)
    (bounded : rationalHeight accumulator+rationalHeight first+rationalHeight second+3 ≤ height) :
    bodyCost accumulator first second ≤ stepBudget height := by
  have firstBound := encoded_le_rationalHeight first
  have secondBound := encoded_le_rationalHeight second
  have oldBound := encoded_le_rationalHeight accumulator
  have productHeight := rationalHeight_mul first second
  have productBound := encoded_le_rationalHeight (first*second)
  have nextHeight := rationalHeight_add accumulator (first*second)
  have nextBound := encoded_le_rationalHeight (accumulator+first*second)
  have firstPower := Nat.pow_le_pow_left (show (Encoding.rational.encode first).length+
    (Encoding.rational.encode second).length+1 ≤ 8*height+10 by omega) 3
  have secondPower := Nat.pow_le_pow_left (show (Encoding.rational.encode accumulator).length+
    (Encoding.rational.encode (first*second)).length+1 ≤ 8*height+10 by omega) 3
  have linear : 8*height+10 ≤ (8*height+10)^3 := by
    have square : 1 ≤ (8*height+10)^2 := by
      have bound := Nat.one_le_pow' 2 (8*height+9)
      convert bound using 1
    have multiplied := Nat.mul_le_mul_left (8*height+10) square
    nlinarith
  dsimp only [bodyCost,stepBudget]
  omega
theorem loop_executes (pairs : List (Rat×Rat)) (accumulator : Rat)
    (leftSuffix rightSuffix header status : List Bool) (height : Nat)
    (bounded : dotEnvelope pairs accumulator ≤ height) :
    ∃ time ≤ pairs.length*(stepBudget height+2)+1,
      Executes loop
        (file (Encoding.sequence (Encoding.framed Encoding.rational) (pairs.map Prod.fst)++leftSuffix)
          (Encoding.sequence (Encoding.framed Encoding.rational) (pairs.map Prod.snd)++rightSuffix)
          (Encoding.rational.encode accumulator) (List.replicate pairs.length true) [] [] [] [] header status []) time
        (file leftSuffix rightSuffix (Encoding.rational.encode (dotAcc pairs accumulator))
          [] [] [] [] [] header status []) := by
  induction pairs generalizing accumulator with
  | nil =>
    have ran := repeat_empty 3 body
      (file leftSuffix rightSuffix (Encoding.rational.encode accumulator) [] [] [] [] [] header status []) rfl
    exact ⟨1,by simp,⟨⟨1,_⟩,ran.1,ran.2,rfl⟩⟩
  | cons pair rest ih =>
    let first := Encoding.rational.encode pair.1
    let second := Encoding.rational.encode pair.2
    let left := Encoding.frame first++(Encoding.sequence (Encoding.framed Encoding.rational) (rest.map Prod.fst)++leftSuffix)
    let right := Encoding.frame second++(Encoding.sequence (Encoding.framed Encoding.rational) (rest.map Prod.snd)++rightSuffix)
    let count := List.replicate rest.length true
    let start := file left right (Encoding.rational.encode accumulator) (true::count) [] [] [] [] header status []
    have counterUpdate : Function.update start 3 count =
        file left right (Encoding.rational.encode accumulator) count [] [] [] [] header status [] := by
      funext r; fin_cases r <;> simp [start,file]
    obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalt,bodyStore⟩ := body_executes accumulator pair.1 pair.2
      (Encoding.sequence (Encoding.framed Encoding.rational) (rest.map Prod.fst)++leftSuffix)
      (Encoding.sequence (Encoding.framed Encoding.rational) (rest.map Prod.snd)++rightSuffix) count header status
    have firstRun := repeat_iteration 3 body start true count rfl bodyTime finishBody
      (by rw [counterUpdate]; exact bodyRun) bodyHalt
    change Machine.run (step loop.program) (bodyTime+2) ⟨0,start⟩ = some ⟨0,finishBody.store⟩ at firstRun
    obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalt,tailStore⟩ := ih (accumulator+pair.1*pair.2)
      ((dotEnvelope_step pair rest accumulator).trans bounded)
    have currentBound := bodyCost_height accumulator pair.1 pair.2 height
      ((dotEnvelope_head pair rest accumulator).trans bounded)
    refine ⟨bodyTime+2+tailTime,?_,⟨finishTail,?_,?_ ,?_⟩⟩
    · simp only [List.length_cons]
      nlinarith
    · have combined := Machine.run_add (step loop.program) (bodyTime+2) tailTime ⟨0,start⟩
      rw [firstRun,Option.bind_some,bodyStore] at combined
      rw [tailRun] at combined
      simpa only [start,left,right,count,first,second,Encoding.sequence,Encoding.framed,
        List.map_cons,List.length_cons,List.replicate_succ,List.append_assoc] using combined
    · exact tailHalt
    · exact tailStore
end Counting.StackMachine.RowDot
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RowAdd
open Routine
abbrev loop : Routine 34 := forEach 3 body
theorem loop_executes (pairs : List (Rat×Rat)) (leftSuffix rightSuffix reversed header status : List Bool)
    (limit : Nat) (bounded : ∀ pair∈pairs,
      (Encoding.rational.encode pair.1).length+(Encoding.rational.encode pair.2).length≤ limit) :
    ∃ time ≤ pairs.length*(700000000*(limit+1)^3+2)+1,
      Executes loop
        (file (Encoding.sequence (Encoding.framed Encoding.rational) (pairs.map Prod.fst)++leftSuffix)
          (Encoding.sequence (Encoding.framed Encoding.rational) (pairs.map Prod.snd)++rightSuffix)
          reversed (List.replicate pairs.length true) [] [] [] [] header status []) time
        (file leftSuffix rightSuffix
          ((Encoding.sequence (Encoding.framed Encoding.rational) (pairs.map (fun pair => pair.1+pair.2))).reverse++reversed)
          [] [] [] [] [] header status []) := by
  induction pairs generalizing reversed with
  | nil =>
    have ran := repeat_empty 3 body (file leftSuffix rightSuffix reversed [] [] [] [] [] header status []) rfl
    exact ⟨1,by simp,⟨⟨1,_⟩,ran.1,ran.2,rfl⟩⟩
  | cons pair rest ih =>
    let first := Encoding.rational.encode pair.1
    let second := Encoding.rational.encode pair.2
    let left := Encoding.frame first++(Encoding.sequence (Encoding.framed Encoding.rational) (rest.map Prod.fst)++leftSuffix)
    let right := Encoding.frame second++(Encoding.sequence (Encoding.framed Encoding.rational) (rest.map Prod.snd)++rightSuffix)
    let count := List.replicate rest.length true
    let nextReversed := (Encoding.frame (Encoding.rational.encode (pair.1+pair.2))).reverse++reversed
    let start := file left right reversed (true::count) [] [] [] [] header status []
    have counterUpdate : Function.update start 3 count = file left right reversed count [] [] [] [] header status [] := by
      funext r; fin_cases r <;> simp [start,file]
    obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalt,bodyStore⟩ := body_executes first second
      (Encoding.sequence (Encoding.framed Encoding.rational) (rest.map Prod.fst)++leftSuffix)
      (Encoding.sequence (Encoding.framed Encoding.rational) (rest.map Prod.snd)++rightSuffix)
      reversed count header status
    have exactSum : RationalArithmetic.Addition.additionFunction (first++second) =
        Encoding.rational.encode (pair.1+pair.2) := RationalArithmetic.Addition.additionFunction_rationals pair.1 pair.2
    rw [exactSum] at bodyStore
    have firstRun := repeat_iteration 3 body start true count rfl bodyTime finishBody
      (by rw [counterUpdate]; exact bodyRun) bodyHalt
    change Machine.run (step loop.program) (bodyTime+2) ⟨0,start⟩ = some ⟨0,finishBody.store⟩ at firstRun
    obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalt,tailStore⟩ := ih nextReversed
      (by intro x member; exact bounded x (List.mem_cons_of_mem pair member))
    have currentBound := bounded pair (List.mem_cons_self)
    change bodyTime ≤ 700000000*((Encoding.rational.encode pair.1).length+(Encoding.rational.encode pair.2).length+1)^3 at bodyBound
    have power := Nat.pow_le_pow_left
      (show (Encoding.rational.encode pair.1).length+(Encoding.rational.encode pair.2).length+1 ≤ limit+1 by omega) 3
    refine ⟨bodyTime+2+tailTime,?_,⟨finishTail,?_,tailHalt,?_⟩⟩
    · simp only [List.length_cons]
      nlinarith
    · have combined := Machine.run_add (step loop.program) (bodyTime+2) tailTime ⟨0,start⟩
      rw [firstRun,Option.bind_some,bodyStore] at combined
      rw [tailRun] at combined
      simpa only [start,left,right,count,first,second,Encoding.sequence,Encoding.framed,
        List.map_cons,List.length_cons,List.replicate_succ,List.append_assoc] using combined
    · rw [tailStore]
      simp only [List.map_cons,Encoding.sequence,Encoding.framed,List.reverse_append,List.append_assoc]
      rfl
end Counting.StackMachine.RowAdd
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RowAdd
open Routine EncodingPrograms
def headerRoles : FullListWorkspace 19 := ⟨![0,32,4,6,3,5,14,15,7,16,17,8,9,10,11,12,13],by decide⟩
abbrev readLeftHeader : Routine 34 := listHeaderRoutine 19 headerRoles
abbrev dropRightHeader : Routine 34 := sequence (ofProgram (unframeProgram 33 1 33 7)) (clear 33)
abbrev readHeaders : Routine 34 := sequence readLeftHeader dropRightHeader
theorem readLeftHeader_executes (left : List Rat) (leftSuffix right : List Bool) :
    ∃ time ≤ 1800*((Encoding.rationalRow.encode left++leftSuffix).length+1)^3,
      Executes readLeftHeader (file (Encoding.rationalRow.encode left++leftSuffix) right [] [] [] [] [] [] [] [] []) time
        (file (Encoding.sequence (Encoding.framed Encoding.rational) left++leftSuffix) right []
          (List.replicate left.length true) [] [] [] [] (Encoding.natural.encode left.length) [true] []) := by
  let store := file (Encoding.rationalRow.encode left++leftSuffix) right [] [] [] [] [] [] [] [] []
  have empty (i : Fin 17) (member : i∈({2,3,4,5,8,11,12,13,14,15,16}:Finset (Fin 17))) : store (headerRoles i)=[] := by
    fin_cases i <;> simp_all [store,file,headerRoles]
  obtain ⟨time,bounded,ran⟩ := listHeader_executes 19 headerRoles store empty
  have result : listHeaderStore 19 headerRoles store =
      file (Encoding.sequence (Encoding.framed Encoding.rational) left++leftSuffix) right []
        (List.replicate left.length true) [] [] [] [] (Encoding.natural.encode left.length) [true] [] := by
    funext r; fin_cases r <;> simp [listHeaderStore,store,headerRoles,file,RowScale.header_count,RowScale.header_accepted,
      unframeSuffix,unframePayload,RowScale.header_parsed,Encoding.natural]
  rw [result] at ran
  exact ⟨time,bounded,ran⟩
theorem dropRightHeader_executes (left : List Bool) (right : List Rat) (suffix counter header status : List Bool) :
    Executes dropRightHeader (file left (Encoding.rationalRow.encode right++suffix) [] counter [] [] [] [] header status [])
      (6*right.length.bits.length+4)
      (file left (Encoding.sequence (Encoding.framed Encoding.rational) right++suffix) [] counter [] [] [] [] header status []) := by
  let base := file left (Encoding.rationalRow.encode right++suffix) [] counter [] [] [] [] header status []
  let rest := Encoding.sequence (Encoding.framed Encoding.rational) right++suffix
  have start : unframeConfig 33 1 33 7 0 base (Encoding.frame right.length.bits++rest) [] [] =
      (⟨0,base⟩ : Config (unframeProgram 33 1 33 7)) := by
    apply congrArg (Config.mk _)
    change (fun r : Fin 36 => _) = base
    funext r; fin_cases r <;> simp [base,rest,file,Encoding.rationalRow,Encoding.list,Encoding.natural,List.append_assoc]
  have ran := unframe_frames 33 1 33 7 (by decide) (by decide) (by decide) base right.length.bits rest []
  rw [start] at ran
  have parsed : Executes (ofProgram (unframeProgram 33 1 33 7)) base (5*right.length.bits.length+2)
      (file left rest [] counter [] [] [] [] header status right.length.bits) := by
    refine ⟨unframeConfig 33 1 33 7 7 base rest (right.length.bits++[]) [],ran,(unframe_halted _ _ _ _ _ _ _ _).1,?_⟩
    change (fun r : Fin 36 => _) = _
    funext r; fin_cases r <;> simp [unframeConfig,base,file]
  have cleared := clear_executes (registers:=34) 33 (file left rest [] counter [] [] [] [] header status right.length.bits)
  have clearedStore : Function.update (file left rest [] counter [] [] [] [] header status right.length.bits) 33 [] =
      file left rest [] counter [] [] [] [] header status [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes (clear 33) _ (right.length.bits.length+1)
    (Function.update (file left rest [] counter [] [] [] [] header status right.length.bits) 33 []) at cleared
  rw [clearedStore] at cleared
  have combined := parsed.sequence cleared
  change Executes dropRightHeader base (5*right.length.bits.length+2+1+(right.length.bits.length+1))
    (file left rest [] counter [] [] [] [] header status []) at combined
  convert combined using 1
  omega
theorem readHeaders_executes (pairs : List (Rat×Rat)) (leftSuffix rightSuffix : List Bool) :
    ∃ time ≤ 1800*((Encoding.rationalRow.encode (pairs.map Prod.fst)++leftSuffix).length+1)^3+
      6*pairs.length.bits.length+5,
      Executes readHeaders (file (Encoding.rationalRow.encode (pairs.map Prod.fst)++leftSuffix)
        (Encoding.rationalRow.encode (pairs.map Prod.snd)++rightSuffix) [] [] [] [] [] [] [] [] []) time
        (file (Encoding.sequence (Encoding.framed Encoding.rational) (pairs.map Prod.fst)++leftSuffix)
          (Encoding.sequence (Encoding.framed Encoding.rational) (pairs.map Prod.snd)++rightSuffix) []
          (List.replicate pairs.length true) [] [] [] [] (Encoding.natural.encode pairs.length) [true] []) := by
  obtain ⟨time,bounded,ran⟩ := readLeftHeader_executes (pairs.map Prod.fst) leftSuffix
    (Encoding.rationalRow.encode (pairs.map Prod.snd)++rightSuffix)
  have dropped := dropRightHeader_executes
    (Encoding.sequence (Encoding.framed Encoding.rational) (pairs.map Prod.fst)++leftSuffix)
    (pairs.map Prod.snd) rightSuffix (List.replicate pairs.length true) (Encoding.natural.encode pairs.length) [true]
  simp only [List.length_map] at ran dropped
  exact ⟨_,by omega,ran.sequence dropped⟩
end Counting.StackMachine.RowAdd
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RowDot
open Routine RowAdd GaussianBits
abbrev initializeAccumulator : Routine 34 := prepend 2 (Encoding.rational.encode 0)
abbrev finish : Routine 34 := sequence (clear 6) (clear 32)
abbrev dotRoutine : Routine 34 := sequence readHeaders
  (sequence initializeAccumulator (sequence loop finish))
theorem initializeAccumulator_executes (left right counter header status : List Bool) :
    Executes initializeAccumulator (file left right [] counter [] [] [] [] header status []) 10
      (file left right (Encoding.rational.encode 0) counter [] [] [] [] header status []) := by
  have ran := prepend_executes (registers:=34) 2 (Encoding.rational.encode 0)
    (file left right [] counter [] [] [] [] header status [])
  have changed : Function.update (file left right [] counter [] [] [] [] header status []) 2
      (Encoding.rational.encode 0++[]) =
      file left right (Encoding.rational.encode 0) counter [] [] [] [] header status [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes initializeAccumulator _ (2*(Encoding.rational.encode 0).length)
    (Function.update (file left right [] counter [] [] [] [] header status []) 2 (Encoding.rational.encode 0++[])) at ran
  rw [changed] at ran
  exact ran
theorem finish_executes (left right accumulator header status : List Bool) :
    Executes finish (file left right accumulator [] [] [] [] [] header status [])
      (header.length+status.length+3) (file left right accumulator [] [] [] [] [] [] [] []) := by
  have first := clear_executes (registers:=34) 6 (file left right accumulator [] [] [] [] [] header status [])
  have firstStore : Function.update (file left right accumulator [] [] [] [] [] header status []) 6 [] =
      file left right accumulator [] [] [] [] [] [] status [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes (clear 6) _ (header.length+1)
    (Function.update (file left right accumulator [] [] [] [] [] header status []) 6 []) at first
  rw [firstStore] at first
  have second := clear_executes (registers:=34) 32 (file left right accumulator [] [] [] [] [] [] status [])
  have secondStore : Function.update (file left right accumulator [] [] [] [] [] [] status []) 32 [] =
      file left right accumulator [] [] [] [] [] [] [] [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes (clear 32) _ (status.length+1)
    (Function.update (file left right accumulator [] [] [] [] [] [] status []) 32 []) at second
  rw [secondStore] at second
  convert first.sequence second using 1
  omega
theorem dot_executes (pairs : List (Rat×Rat)) (leftSuffix rightSuffix : List Bool) :
    ∃ time ≤ 1800*((Encoding.rationalRow.encode (pairs.map Prod.fst)++leftSuffix).length+1)^3+
      6*pairs.length.bits.length+pairs.length*(stepBudget (dotEnvelope pairs 0)+2)+
      (Encoding.natural.encode pairs.length).length+30,
      Executes dotRoutine
        (file (Encoding.rationalRow.encode (pairs.map Prod.fst)++leftSuffix)
          (Encoding.rationalRow.encode (pairs.map Prod.snd)++rightSuffix) [] [] [] [] [] [] [] [] []) time
        (file leftSuffix rightSuffix (Encoding.rational.encode ((pairs.map (fun pair => pair.1*pair.2)).sum))
          [] [] [] [] [] [] [] []) := by
  obtain ⟨headerTime,headerBound,headers⟩ := readHeaders_executes pairs leftSuffix rightSuffix
  have initialized := initializeAccumulator_executes
    (Encoding.sequence (Encoding.framed Encoding.rational) (pairs.map Prod.fst)++leftSuffix)
    (Encoding.sequence (Encoding.framed Encoding.rational) (pairs.map Prod.snd)++rightSuffix)
    (List.replicate pairs.length true) (Encoding.natural.encode pairs.length) [true]
  obtain ⟨loopTime,loopBound,looped⟩ := loop_executes pairs 0 leftSuffix rightSuffix
    (Encoding.natural.encode pairs.length) [true] (dotEnvelope pairs 0) (by rfl)
  rw [dotAcc_eq_sum,zero_add] at looped
  have finished := finish_executes leftSuffix rightSuffix
    (Encoding.rational.encode ((pairs.map (fun pair => pair.1*pair.2)).sum))
    (Encoding.natural.encode pairs.length) [true]
  refine ⟨_,?_,headers.sequence (initialized.sequence (looped.sequence finished))⟩
  simp only [List.length_cons,List.length_nil] at *
  omega
end Counting.StackMachine.RowDot
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RowDot
open Routine RowAdd GaussianBits
theorem heights_le_fields (pairs : List (Rat×Rat)) :
    (pairs.map (fun pair => rationalHeight pair.1+rationalHeight pair.2+3)).sum ≤
      (Encoding.sequence (Encoding.framed Encoding.rational) (pairs.map Prod.fst)).length+
      (Encoding.sequence (Encoding.framed Encoding.rational) (pairs.map Prod.snd)).length := by
  induction pairs with
  | nil => simp [Encoding.sequence]
  | cons pair rest ih =>
    have first := rationalHeight_le_encoded pair.1
    have second := rationalHeight_le_encoded pair.2
    have positive := Encoding.rational_field_length_pos pair.1
    simp only [List.map_cons,List.sum_cons,Encoding.sequence,List.length_append,Encoding.framed_length]
    omega
theorem envelope_le_rows (pairs : List (Rat×Rat)) :
    dotEnvelope pairs 0 ≤ (Encoding.rationalRow.encode (pairs.map Prod.fst)).length+
      (Encoding.rationalRow.encode (pairs.map Prod.snd)).length+1 := by
  have fields := heights_le_fields pairs
  dsimp only [dotEnvelope]
  rw [rationalHeight_zero]
  change _ ≤ (Encoding.natural.encode (pairs.map Prod.fst).length++_).length+
    (Encoding.natural.encode (pairs.map Prod.snd).length++_).length+1
  simp only [List.length_append]
  omega
theorem result_length_le_rows (pairs : List (Rat×Rat)) :
    (Encoding.rational.encode ((pairs.map (fun pair => pair.1*pair.2)).sum)).length ≤
      4*((Encoding.rationalRow.encode (pairs.map Prod.fst)).length+
        (Encoding.rationalRow.encode (pairs.map Prod.snd)).length+1)+3 := by
  have height := dotAcc_height pairs 0
  change rationalHeight (dotAcc pairs 0) ≤ dotEnvelope pairs 0 at height
  rw [dotAcc_eq_sum,zero_add] at height
  have envelope := envelope_le_rows pairs
  have encoded := encoded_le_rationalHeight ((pairs.map (fun pair => pair.1*pair.2)).sum)
  omega
theorem dot_executes_polynomial (pairs : List (Rat×Rat)) (leftSuffix rightSuffix : List Bool) :
    ∃ time ≤ 10000000000000*((Encoding.rationalRow.encode (pairs.map Prod.fst)).length+
      (Encoding.rationalRow.encode (pairs.map Prod.snd)).length+leftSuffix.length+rightSuffix.length+1)^4,
      Executes dotRoutine
        (file (Encoding.rationalRow.encode (pairs.map Prod.fst)++leftSuffix)
          (Encoding.rationalRow.encode (pairs.map Prod.snd)++rightSuffix) [] [] [] [] [] [] [] [] []) time
        (file leftSuffix rightSuffix (Encoding.rational.encode ((pairs.map (fun pair => pair.1*pair.2)).sum))
          [] [] [] [] [] [] [] []) := by
  let leftSize := (Encoding.rationalRow.encode (pairs.map Prod.fst)).length
  let rightSize := (Encoding.rationalRow.encode (pairs.map Prod.snd)).length
  let total := leftSize+rightSize+leftSuffix.length+rightSuffix.length
  obtain ⟨time,bounded,ran⟩ := dot_executes pairs leftSuffix rightSuffix
  refine ⟨time,?_,ran⟩
  have envelope := envelope_le_rows pairs
  have count := RowScale.fields_count_le (pairs.map Prod.fst)
  simp only [List.length_map] at count
  have rowEq : leftSize = (Encoding.natural.encode pairs.length).length+
      (Encoding.sequence (Encoding.framed Encoding.rational) (pairs.map Prod.fst)).length := by
    change (Encoding.natural.encode (pairs.map Prod.fst).length++_).length = _
    rw [List.length_map,List.length_append]
  have countBound : pairs.length ≤ total+1 := by omega
  have headerBound : (Encoding.natural.encode pairs.length).length ≤ total := by omega
  have bitsBound : pairs.length.bits.length ≤ total := by
    change (Encoding.frame pairs.length.bits).length ≤ total at headerBound
    rw [Encoding.frame_length] at headerBound
    omega
  have loopPower := Nat.pow_le_pow_left (show 8*dotEnvelope pairs 0+10 ≤ 18*(total+1) by
    change dotEnvelope pairs 0 ≤ leftSize+rightSize+1 at envelope
    omega) 3
  have stepBound : stepBudget (dotEnvelope pairs 0) ≤ 5832000000000*(total+1)^3 := by
    dsimp only [stepBudget]
    nlinarith [Nat.mul_le_mul_left 1000000000 loopPower]
  have loopBound := Nat.mul_le_mul countBound
    (show stepBudget (dotEnvelope pairs 0)+2 ≤ 5832000000000*(total+1)^3+2 by omega)
  have inputCube := Nat.pow_le_pow_left (show (Encoding.rationalRow.encode (pairs.map Prod.fst)++leftSuffix).length+1 ≤ total+1 by
    simp only [List.length_append]; change leftSize+leftSuffix.length+1 ≤ _; omega) 3
  have positive := Nat.one_le_pow' 3 total
  have linear : total+1 ≤ (total+1)^3 := by
    have square := Nat.one_le_pow' 2 total
    have product := Nat.mul_le_mul_left (total+1) square
    nlinarith
  change time ≤ 10000000000000*(total+1)^4
  rw [show (total+1)^4=(total+1)^3*(total+1) by ring]
  nlinarith
end Counting.StackMachine.RowDot
end
section
namespace Counting.StackMachine.GaussianNormal
open Routine RowAdd
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
def bank (workspace : Fin 36 → List Bool) (matrix count first second left right result : List Bool) : Fin 44 → List Bool :=
  fun r => if small : r.val<36 then workspace ⟨r.val,small⟩
    else if r=36 then matrix else if r=37 then count else if r=38 then first else if r=39 then second
    else if r=40 then left else if r=41 then right else if r=42 then result else []
def ready (matrix count first second left right result : List Bool) : Fin 44 → List Bool :=
  bank (fun _ => []) matrix count first second left right result
def firstRoles : Fin 16 ↪ Fin 44 := ⟨![0,40,2,3,4,5,6,7,8,9,10,11,12,36,38,37],by decide⟩
def secondRoles : Fin 16 ↪ Fin 44 := ⟨![0,41,2,3,4,5,6,7,8,9,10,11,12,36,39,37],by decide⟩
def dotRoles : Fin 36 ↪ Fin 44 := ⟨fun r => ⟨r.val,by omega⟩,
  by intro a b equal;apply Fin.ext;exact congrArg (fun r : Fin 44 => r.val) equal⟩
abbrev readFirst : Routine 42 := relocate MatrixColumn.readColumn firstRoles
abbrev readSecond : Routine 42 := relocate MatrixColumn.readColumn secondRoles
abbrev compute : Routine 42 := sequence (move 41 40 0 43) (sequence (move 41 41 1 43)
  (sequence (relocate RowDot.dotRoutine dotRoles) (move 41 2 42 43)))
abbrev entry : Routine 42 := sequence readFirst (sequence readSecond compute)
theorem readFirst_executes (rows : List (List Rat)) (values : List Rat) (column : Nat)
    (selected : List.Forall₂ (fun row value => row[column]?=some value) rows values) (otherIndex : List Bool) :
    ∃ time ≤ 2020*((Encoding.rationalMatrix.encode rows).length+column+2)^2,
      Executes readFirst
        (ready (Encoding.rationalMatrix.encode rows) (List.replicate rows.length true) (List.replicate (column+1) true) otherIndex [] [] []) time
        (ready (Encoding.rationalMatrix.encode rows) (List.replicate rows.length true) (List.replicate (column+1) true) otherIndex (Encoding.rationalRow.encode values) [] []) := by
  obtain ⟨time,bounded,ran⟩ := MatrixColumn.readColumn_executes rows values column selected
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame MatrixColumn.readColumn firstRoles _ _ _ _ time _ _ _ ran
  · funext r;fin_cases r <;> simp [ready,bank,firstRoles,MatrixColumn.file]
  · intro r;fin_cases r <;> simp [ready,bank,firstRoles,MatrixColumn.file]
  · intro r outside
    by_cases same : r=40
    · subst r;exact False.elim (outside 1 rfl)
    · simp [ready,bank,same]
theorem readSecond_executes (rows : List (List Rat)) (values : List Rat) (column : Nat)
    (selected : List.Forall₂ (fun row value => row[column]?=some value) rows values) (otherIndex left : List Bool) :
    ∃ time ≤ 2020*((Encoding.rationalMatrix.encode rows).length+column+2)^2,
      Executes readSecond
        (ready (Encoding.rationalMatrix.encode rows) (List.replicate rows.length true) otherIndex (List.replicate (column+1) true) left [] []) time
        (ready (Encoding.rationalMatrix.encode rows) (List.replicate rows.length true) otherIndex (List.replicate (column+1) true) left (Encoding.rationalRow.encode values) []) := by
  obtain ⟨time,bounded,ran⟩ := MatrixColumn.readColumn_executes rows values column selected
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame MatrixColumn.readColumn secondRoles _ _ _ _ time _ _ _ ran
  · funext r;fin_cases r <;> simp [ready,bank,secondRoles,MatrixColumn.file]
  · intro r;fin_cases r <;> simp [ready,bank,secondRoles,MatrixColumn.file]
  · intro r outside
    by_cases same : r=41
    · subst r;exact False.elim (outside 1 rfl)
    · simp [ready,bank,same]
theorem compute_executes (pairs : List (Rat×Rat)) (matrix count first second : List Bool) :
    ∃ time ≤ 10000000000000*((Encoding.rationalRow.encode (pairs.map Prod.fst)).length+
        (Encoding.rationalRow.encode (pairs.map Prod.snd)).length+1)^4+
      6*(Encoding.rationalRow.encode (pairs.map Prod.fst)).length+
      6*(Encoding.rationalRow.encode (pairs.map Prod.snd)).length+
      6*(Encoding.rational.encode ((pairs.map (fun pair => pair.1*pair.2)).sum)).length+15,
      Executes compute
        (ready matrix count first second (Encoding.rationalRow.encode (pairs.map Prod.fst))
          (Encoding.rationalRow.encode (pairs.map Prod.snd)) []) time
        (ready matrix count first second [] [] (Encoding.rational.encode ((pairs.map (fun pair => pair.1*pair.2)).sum))) := by
  let left := Encoding.rationalRow.encode (pairs.map Prod.fst)
  let right := Encoding.rationalRow.encode (pairs.map Prod.snd)
  let result := Encoding.rational.encode ((pairs.map (fun pair => pair.1*pair.2)).sum)
  let initial := ready matrix count first second left right []
  let firstStore := bank (file left [] [] [] [] [] [] [] [] [] []) matrix count first second [] right []
  let secondStore := bank (file left right [] [] [] [] [] [] [] [] []) matrix count first second [] [] []
  let thirdStore := bank (file [] [] result [] [] [] [] [] [] [] []) matrix count first second [] [] []
  have a := move_executes 41 (40 : Fin 44) 0 43 (by decide) (by decide) (by decide) initial rfl
  have aStore : Function.update (Function.update initial 0 (left++[])) 40 []=firstStore := by
    funext r;fin_cases r <;> simp [initial,firstStore,ready,bank,file]
  change Executes _ initial (6*left.length+4) (Function.update (Function.update initial 0 (left++[])) 40 []) at a
  rw [aStore] at a
  have b := move_executes 41 (41 : Fin 44) 1 43 (by decide) (by decide) (by decide) firstStore rfl
  have bStore : Function.update (Function.update firstStore 1 (right++[])) 41 []=secondStore := by
    funext r;fin_cases r <;> simp [firstStore,secondStore,bank,file]
  change Executes _ firstStore (6*right.length+4) (Function.update (Function.update firstStore 1 (right++[])) 41 []) at b
  rw [bStore] at b
  obtain ⟨dotTime,dotBound,dotted⟩ := RowDot.dot_executes_polynomial pairs [] []
  simp only [List.append_nil,List.length_nil,Nat.add_zero] at dotted dotBound
  have c : Executes (relocate RowDot.dotRoutine dotRoles) secondStore dotTime thirdStore := by
    apply relocate_executes_frame RowDot.dotRoutine dotRoles _ _ _ _ dotTime _ _ _ dotted
    · funext r;fin_cases r <;> simp [secondStore,bank,file,dotRoles,left,right]
    · intro r;fin_cases r <;> simp [thirdStore,bank,file,dotRoles,result]
    · intro r outside
      have large : 36≤ r.val := by
        by_contra bad
        exact outside ⟨r.val,by omega⟩ (Fin.ext rfl)
      simp [secondStore,thirdStore,bank,show ¬r.val<36 by omega]
  have d := move_executes 41 (2 : Fin 44) 42 43 (by decide) (by decide) (by decide) thirdStore rfl
  have dStore : Function.update (Function.update thirdStore 42 (result++[])) 2 []=
      ready matrix count first second [] [] result := by
    funext r;fin_cases r <;> simp [thirdStore,ready,bank,file]
  change Executes _ thirdStore (6*result.length+4) (Function.update (Function.update thirdStore 42 (result++[])) 2 []) at d
  rw [dStore] at d
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence d))⟩
  dsimp only [left,right,result]
  omega
theorem entry_executes (rows : List (List Rat)) (left right : List Rat) (first second : Nat)
    (leftSelected : List.Forall₂ (fun row value => row[first]?=some value) rows left)
    (rightSelected : List.Forall₂ (fun row value => row[second]?=some value) rows right) :
    ∃ time ≤ 200000000000000*((Encoding.rationalMatrix.encode rows).length+first+second+3)^4,
      Executes entry
        (ready (Encoding.rationalMatrix.encode rows) (List.replicate rows.length true)
          (List.replicate (first+1) true) (List.replicate (second+1) true) [] [] []) time
        (ready (Encoding.rationalMatrix.encode rows) (List.replicate rows.length true)
          (List.replicate (first+1) true) (List.replicate (second+1) true) [] []
          (Encoding.rational.encode ((List.zipWith (·*·) left right).sum))) := by
  let size := (Encoding.rationalMatrix.encode rows).length
  let total := size+first+second+3
  have equal : left.length=right.length := leftSelected.length_eq.symm.trans rightSelected.length_eq
  have paired : (left.zip right).map (fun pair => pair.1*pair.2)=List.zipWith (·*·) left right := by
    rw [List.map_zip_eq_zipWith]
    rfl
  obtain ⟨leftTime,leftBound,a⟩ := readFirst_executes rows left first leftSelected (List.replicate (second+1) true)
  obtain ⟨rightTime,rightBound,b⟩ := readSecond_executes rows right second rightSelected
    (List.replicate (first+1) true) (Encoding.rationalRow.encode left)
  obtain ⟨dotTime,dotBound,c⟩ := compute_executes (left.zip right) (Encoding.rationalMatrix.encode rows)
    (List.replicate rows.length true) (List.replicate (first+1) true) (List.replicate (second+1) true)
  simp only [List.map_fst_zip equal.le,List.map_snd_zip equal.ge,paired] at dotBound c
  refine ⟨_,?_,a.sequence (b.sequence c)⟩
  have leftSize := MatrixColumn.column_length_le rows left first leftSelected
  have rightSize := MatrixColumn.column_length_le rows right second rightSelected
  have resultSize := RowDot.result_length_le_rows (left.zip right)
  simp only [List.map_fst_zip equal.le,List.map_snd_zip equal.ge,paired] at resultSize
  have leftPower := Nat.pow_le_pow_left (show size+first+2 ≤ total by omega) 2
  have rightPower := Nat.pow_le_pow_left (show size+second+2 ≤ total by omega) 2
  have dotPower := Nat.pow_le_pow_left (show (Encoding.rationalRow.encode left).length+
    (Encoding.rationalRow.encode right).length+1 ≤ 2*total by omega) 4
  have squares : total^2 ≤ total^4 := Nat.pow_le_pow_right (by omega) (by decide : 2≤4)
  have linear : total ≤ total^4 := Nat.le_self_pow (by decide : 4≠0) total
  change leftTime ≤ 2020*(size+first+2)^2 at leftBound
  change rightTime ≤ 2020*(size+second+2)^2 at rightBound
  have sizeBound : size≤ total := by omega
  change (Encoding.rationalRow.encode left).length ≤ size at leftSize
  change (Encoding.rationalRow.encode right).length ≤ size at rightSize
  have scaledPower : ((Encoding.rationalRow.encode left).length+(Encoding.rationalRow.encode right).length+1)^4 ≤ 16*total^4 := by
    nlinarith [dotPower]
  have positive : 1≤ total^4 := Nat.one_le_pow 4 total (by omega)
  change _ ≤ 200000000000000*total^4
  omega
end Counting.StackMachine.GaussianNormal
end
section
namespace Counting.StackMachine.GaussianNormal
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
abbrev emitScalar : Routine 51 := sequence (frameRoutine 50 42 51 43)
  (ofProgram (ListPrograms.reverseProgram 51 51 47))
theorem emitScalar_executes (store : Fin 53 → List Bool)
    (temporary : store 51=[]) (scratch : store 43=[]) :
    Executes emitScalar store (9*(store 42).length+8)
      (Function.update (Function.update store 42 []) 47 ((Encoding.frame (store 42)).reverse++store 47)) := by
  have a := frame_executes_updates 50 (42 : Fin 53) 51 43 (by decide) (by decide) (by decide) store scratch
  let framed := Function.update (Function.update store 42 []) 51 (Encoding.frame (store 42))
  have aStore : Function.update (Function.update store 42 []) 51 (Encoding.frame (store 42)++store 51)=framed := by
    simp [framed,temporary]
  rw [aStore] at a
  have b := reverse_executes 51 (51 : Fin 53) 47 (by decide) framed
  have bStore : Function.update (Function.update framed 51 []) 47 ((framed 51).reverse++framed 47)=
      Function.update (Function.update store 42 []) 47 ((Encoding.frame (store 42)).reverse++store 47) := by
    funext r
    by_cases source : r=42
    · subst r;simp [framed]
    · by_cases target : r=47
      · subst r;simp [framed]
      · by_cases work : r=51
        · subst r;simp [framed,temporary]
        · simp [framed,source,target,work]
  rw [bStore] at b
  change Executes _ _ (2*(Encoding.frame (store 42)).length+1) _ at b
  convert a.sequence b using 1
  rw [Encoding.frame_length]
  omega
end Counting.StackMachine.GaussianNormal
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.GaussianPivot
open DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem Routine
def searchResult (value : Nat → Rat) (count start : Nat) : Option Nat :=
  if (search value count start).2 then none else some (search value count start).1
theorem searchResult_find (value : Nat → Rat) (count start : Nat) :
    searchResult value count start=(List.range' start count).find? (fun row=>decide (value row≠0)) := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    by_cases zero : value start=0
    · simpa [searchResult,search,zero,List.range'_succ] using ih (start+1)
    · simp [searchResult,search,zero,List.range'_succ]
def columnValue {q : Nat} (system : RationalSystem q) (column : Fin q) (row : Nat) : Rat :=
  if bounded : row<q then system.coeff ⟨row,bounded⟩ column else 0
@[simp] theorem columnValue_fin {q : Nat} (system : RationalSystem q) (column row : Fin q) :
    columnValue system column row.val=system.coeff row column := by simp [columnValue,row.isLt]
private theorem map_finRange_val (q : Nat) : (List.finRange q).map Fin.val=List.range q := by
  apply List.ext_getElem (by simp)
  intro i leftBound rightBound
  simp
private theorem range_find_from (value : Nat → Rat) (q start : Nat) (bounded : start≤ q) :
    (List.range q).find? (fun row=>decide (start≤ row ∧ value row≠0))=
      (List.range' start (q-start)).find? (fun row=>decide (value row≠0)) := by
  have split : List.range q=List.range start++List.range' start (q-start) := by
    simpa only [List.range_eq_range',Nat.zero_add,Nat.add_sub_of_le bounded] using
      (List.range'_append_1 (s:=0) (m:=start) (n:=q-start)).symm
  rw [split,List.find?_append]
  have noEarlier : (List.range start).find? (fun row=>decide (start≤ row ∧ value row≠0))=none := by
    rw [List.find?_eq_none]
    intro row member
    have lower := List.mem_range.mp member
    simp only [Bool.not_eq_true,decide_eq_false_iff_not,not_and]
    omega
  rw [noEarlier,Option.none_or]
  apply List.find?_congr
  intro row member
  obtain ⟨offset,_,equal⟩ := List.mem_range'.mp member
  have lower : start≤ row := by omega
  simp [lower]
theorem searchResult_findPivot {q : Nat} (system : RationalSystem q) (pivot : Fin q) :
    searchResult (columnValue system pivot) (q-pivot.val) pivot.val=
      (findPivot? system pivot).map Fin.val := by
  rw [searchResult_find,← range_find_from _ q pivot.val (Nat.le_of_lt pivot.isLt)]
  rw [← map_finRange_val,List.find?_map]
  congr 1
  apply List.find?_congr
  intro row _
  simp [columnValue_fin]
theorem augmented_entries {q : Nat} (system : RationalSystem q) (pivot : Fin q)
    (row : Fin (StoredGaussian.augmentedMatrix system).length) :
    (StoredGaussian.augmentedMatrix system)[row.val][pivot.val]?=
      some (columnValue system pivot row.val) := by
  have bounded : row.val<q := by simpa using row.isLt
  simp [StoredGaussian.augmentedMatrix,StoredGaussian.augmentedRow,columnValue,bounded,
    pivot.isLt]
theorem findPivot_executes {q : Nat} (system : RationalSystem q) (pivot : Fin q) :
    ∃ time result exhausted,
      time ≤ (q-pivot.val)*(5000*((Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)).length+
        q+pivot.val+(q-pivot.val)+7)+2)+1 ∧
      Executes loop (state (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system))
        pivot.val pivot.val (List.replicate (q-pivot.val) true) true) time
        (state (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)) result pivot.val [] exhausted) ∧
      (if exhausted then none else some result)=(findPivot? system pivot).map Fin.val := by
  obtain ⟨time,bounded,ran⟩ := loop_executes (StoredGaussian.augmentedMatrix system) pivot.val
    (columnValue system pivot) (augmented_entries system pivot) (q-pivot.val) pivot.val
    (by simp)
  exact ⟨time,_,_,by simpa using bounded,ran,searchResult_findPivot system pivot⟩
end Counting.StackMachine.GaussianPivot
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RowAdd
open Routine
abbrev finish : Routine 34 := sequence (ofProgram (ListPrograms.reverseProgram 34 2 8))
  (sequence (move 33 6 8 7) (sequence (move 33 8 2 7) (clear 32)))
abbrev addRoutine : Routine 34 := sequence readHeaders (sequence loop finish)
theorem finish_executes (left right coefficients header : List Bool) :
    Executes finish (file left right coefficients.reverse [] [] [] [] [] header [true] [])
      (8*coefficients.length+12*header.length+14)
      (file left right (header++coefficients) [] [] [] [] [] [] [] []) := by
  have reversed := reverse_executes 34 2 8 (by decide)
    (file left right coefficients.reverse [] [] [] [] [] header [true] [])
  have reversedStore : Function.update (Function.update (file left right coefficients.reverse [] [] [] [] [] header [true] []) 2 [])
      8 (coefficients.reverse.reverse++[]) = file left right [] [] [] [] coefficients [] header [true] [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes _ _ (2*coefficients.reverse.length+1)
    (Function.update (Function.update (file left right coefficients.reverse [] [] [] [] [] header [true] []) 2 [])
      8 (coefficients.reverse.reverse++[])) at reversed
  rw [List.length_reverse,reversedStore] at reversed
  have prepended := move_executes 33 6 8 7 (by decide) (by decide) (by decide)
    (file left right [] [] [] [] coefficients [] header [true] []) rfl
  have prependedStore : Function.update (Function.update (file left right [] [] [] [] coefficients [] header [true] []) 8
      (header++coefficients)) 6 [] = file left right [] [] [] [] (header++coefficients) [] [] [true] [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes _ _ (6*header.length+4)
    (Function.update (Function.update (file left right [] [] [] [] coefficients [] header [true] []) 8
      (header++coefficients)) 6 []) at prepended
  rw [prependedStore] at prepended
  have moved := move_executes 33 8 2 7 (by decide) (by decide) (by decide)
    (file left right [] [] [] [] (header++coefficients) [] [] [true] []) rfl
  have movedStore : Function.update (Function.update (file left right [] [] [] [] (header++coefficients) [] [] [true] []) 2
      ((header++coefficients)++[])) 8 [] = file left right (header++coefficients) [] [] [] [] [] [] [true] [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes _ _ (6*(header++coefficients).length+4)
    (Function.update (Function.update (file left right [] [] [] [] (header++coefficients) [] [] [true] []) 2
      ((header++coefficients)++[])) 8 []) at moved
  rw [movedStore] at moved
  have cleared := clear_executes (registers := 34) 32 (file left right (header++coefficients) [] [] [] [] [] [] [true] [])
  have clearedStore : Function.update (file left right (header++coefficients) [] [] [] [] [] [] [true] []) 32 [] =
      file left right (header++coefficients) [] [] [] [] [] [] [] [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes (clear 32) _ 2 (Function.update (file left right (header++coefficients) [] [] [] [] [] [] [true] []) 32 []) at cleared
  rw [clearedStore] at cleared
  convert reversed.sequence (prepended.sequence (moved.sequence cleared)) using 1
  simp only [List.length_append]
  omega
theorem add_executes (pairs : List (Rat×Rat)) (leftSuffix rightSuffix : List Bool)
    (limit : Nat) (bounded : ∀ pair∈pairs,
      (Encoding.rational.encode pair.1).length+(Encoding.rational.encode pair.2).length≤ limit) :
    ∃ time ≤ 1800*((Encoding.rationalRow.encode (pairs.map Prod.fst)++leftSuffix).length+1)^3+
      6*pairs.length.bits.length+pairs.length*(700000000*(limit+1)^3+2)+
      8*(Encoding.sequence (Encoding.framed Encoding.rational) (pairs.map (fun pair => pair.1+pair.2))).length+
      12*(Encoding.natural.encode pairs.length).length+22,
      Executes addRoutine (file (Encoding.rationalRow.encode (pairs.map Prod.fst)++leftSuffix)
        (Encoding.rationalRow.encode (pairs.map Prod.snd)++rightSuffix) [] [] [] [] [] [] [] [] []) time
        (file leftSuffix rightSuffix (Encoding.rationalRow.encode (pairs.map (fun pair => pair.1+pair.2)))
          [] [] [] [] [] [] [] []) := by
  obtain ⟨headerTime,headerBound,headerRun⟩ := readHeaders_executes pairs leftSuffix rightSuffix
  obtain ⟨loopTime,loopBound,loopRun⟩ := loop_executes pairs leftSuffix rightSuffix [] (Encoding.natural.encode pairs.length) [true] limit bounded
  simp only [List.append_nil] at loopRun
  have finalRun := finish_executes leftSuffix rightSuffix
    (Encoding.sequence (Encoding.framed Encoding.rational) (pairs.map (fun pair => pair.1+pair.2))) (Encoding.natural.encode pairs.length)
  have result : Encoding.natural.encode pairs.length++Encoding.sequence (Encoding.framed Encoding.rational) (pairs.map (fun pair => pair.1+pair.2)) =
      Encoding.rationalRow.encode (pairs.map (fun pair => pair.1+pair.2)) := by
    simp only [Encoding.rationalRow,Encoding.list,List.length_map]
  rw [result] at finalRun
  exact ⟨_,by omega,headerRun.sequence (loopRun.sequence finalRun)⟩
end Counting.StackMachine.RowAdd
end


