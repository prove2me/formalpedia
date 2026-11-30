-- Prove2me | Definitions.hex_9c.hex_a7.Def_ADDN_A04_006
-- name    : ADDN_A04_006
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:22:39.117056+00:00
-- url     : https://prove2.me/theorems/9ca7a16e-be04-5ae4-ba59-bb6af7c40749
-- title:
--   ADDN library part A04_006
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.MachineRowScaleGaussian`, `Counting.MachineMatrixSwapGaussian`, `Counting.GaussianNormalMatrix`, `Counting.AnchorMatrixSpec`, `Counting.StackAnchorRowLoop`, `Counting.StackAnchorRowFinish`, `Counting.StackAnchorRow`, `Counting.StackAnchorRowBounds`, `Counting.StackAnchorMatrixBank`, `Counting.StackAnchorMatrixInput`, `Counting.StackAnchorMatrixFlow`, `Counting.StackAnchorMatrixSelect`, `Counting.StackGaussianRhsLoop`, `Counting.StackGaussianRhsFinish`, `Counting.StackRationalAddProducts` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A03_003`, `Definitions.Def_ADDN_Q01_03`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_da.hex_47.Def_ADDN_A03_003
import Definitions.hex_f1.hex_41.Def_ADDN_Q01_03

section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StoredGaussian
open DirectedCounting.VerifiedGaussianAnchorSolver
open RationalSystem
def augmentedRow {q : Nat} (system : RationalSystem q) (row : Fin q) : List Rat :=
  List.ofFn (system.coeff row)++[system.rhs row]
@[simp] theorem augmentedRow_length {q : Nat} (system : RationalSystem q) (row : Fin q) :
    (augmentedRow system row).length = q+1 := by simp [augmentedRow]
theorem scale_augmentedRow {q : Nat} (system : RationalSystem q) (row : Fin q) (factor : Rat) :
    augmentedRow (materialize (system.applyRowOp (.scale row factor))) row =
      (augmentedRow system row).map (factor*·) := by
  simp [augmentedRow,applyRowOp,RowOp.transform,List.map_ofFn,Function.comp_def]
theorem scale_other_augmentedRow {q : Nat} (system : RationalSystem q) (row other : Fin q)
    (different : other≠row) (factor : Rat) :
    augmentedRow (materialize (system.applyRowOp (.scale row factor))) other = augmentedRow system other := by
  simp [augmentedRow,applyRowOp,RowOp.transform,different]
theorem scale_augmentedRow_clean {q : Nat} (system : RationalSystem q) (row : Fin q) (factor : Rat) :
    ∃ time output,
      time ≤ (20*(3000000000+30+5)^2)*
        ((StackMachine.RowScale.inputCodec.encode (factor,augmentedRow system row)).length+1)^8 ∧
      Machine.HaltsAt Machine.rowScaleProgram
        (StackMachine.RowScale.inputCodec.encode (factor,augmentedRow system row)) time output ∧
      output.tape.denotes = Turing.Tape.mk₁
        ((Encoding.rationalRow.encode (augmentedRow (materialize (system.applyRowOp (.scale row factor))) row)).map Machine.bitSymbol) := by
  simpa only [scale_augmentedRow] using Machine.rowScale_clean factor (augmentedRow system row)
end Counting.StoredGaussian
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StoredGaussian
open DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem
def augmentedMatrix {q : Nat} (system : RationalSystem q) : List (List Rat) :=
  List.ofFn (augmentedRow system)
@[simp] theorem augmentedMatrix_length {q : Nat} (system : RationalSystem q) :
    (augmentedMatrix system).length=q := by simp [augmentedMatrix]
@[simp] theorem augmentedMatrix_getElem {q : Nat} (system : RationalSystem q) (row : Fin q) :
    (augmentedMatrix system)[row.val]'(by simp [row.isLt])=augmentedRow system row := by
  simp [augmentedMatrix]
theorem swap_augmentedMatrix {q : Nat} (system : RationalSystem q) (first second : Fin q) :
    augmentedMatrix (materialize (system.applyRowOp (.swap first second)))=
      ((augmentedMatrix system).set first.val (augmentedRow system second)).set second.val (augmentedRow system first) := by
  apply List.ext_getElem (by simp)
  intro index leftBound _rightBound
  have inside : index<q := by simpa using leftBound
  by_cases same : first=second
  · subst second
    by_cases selected : index=first.val
    · simp [augmentedMatrix,augmentedRow,applyRowOp,RowOp.transform,Fin.ext_iff,selected]
    · simp [augmentedMatrix,augmentedRow,applyRowOp,RowOp.transform,Fin.ext_iff,selected,Ne.symm selected]
  · have different : first.val≠second.val := fun h => same (Fin.ext h)
    by_cases atFirst : index=first.val
    · simp [augmentedMatrix,augmentedRow,applyRowOp,RowOp.transform,Fin.ext_iff,atFirst,Ne.symm different]
    · by_cases atSecond : index=second.val
      · simp [augmentedMatrix,augmentedRow,applyRowOp,RowOp.transform,Fin.ext_iff,atSecond,Ne.symm different]
      · simp [augmentedMatrix,augmentedRow,applyRowOp,RowOp.transform,Fin.ext_iff,atFirst,atSecond,
          Ne.symm atFirst,Ne.symm atSecond]
theorem swap_augmentedMatrix_clean {q : Nat} (system : RationalSystem q) (first second : Fin q) :
    ∃ time output,
      time ≤ (20*513^2)*((StackMachine.MatrixSwap.inputWord (augmentedMatrix system) first.val second.val).length+1)^2 ∧
      Machine.HaltsAt Machine.matrixSwapProgram
        (StackMachine.MatrixSwap.inputWord (augmentedMatrix system) first.val second.val) time output ∧
      output.tape.denotes=Turing.Tape.mk₁
        ((Encoding.rationalMatrix.encode (augmentedMatrix (materialize (system.applyRowOp (.swap first second))))).map Machine.bitSymbol) := by
  have checked := Machine.matrixSwap_clean (augmentedMatrix system)
    ⟨first.val,by simp [first.isLt]⟩ ⟨second.val,by simp [second.isLt]⟩
  simpa only [swap_augmentedMatrix,augmentedMatrix_getElem] using checked
end Counting.StoredGaussian
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.GaussianNormalMatrix
open Counting.Executable
open DirectedCounting.VerifiedGaussianAnchorSolver
def equationRow (width : Nat) (row : Equation) : List Rat :=
  List.ofFn (fun i : Fin width => row.1[i.val]?.getD 0) ++ [row.2]
def equationMatrix (width : Nat) (rows : List Equation) : List (List Rat) :=
  rows.map (equationRow width)
def column (matrix : List (List Rat)) (j : Nat) : List Rat :=
  matrix.map (fun row => row[j]?.getD 0)
def dot (left right : List Rat) : Rat := (List.zipWith (·*·) left right).sum
@[simp] theorem equationRow_length (width : Nat) (row : Equation) :
    (equationRow width row).length = width+1 := by simp [equationRow]
@[simp] theorem equationMatrix_length (width : Nat) (rows : List Equation) :
    (equationMatrix width rows).length = rows.length := by simp [equationMatrix]
@[simp] theorem column_length (matrix : List (List Rat)) (j : Nat) :
    (column matrix j).length = matrix.length := by simp [column]
theorem equationRow_coeff (width : Nat) (row : Equation) (j : Fin width) :
    (equationRow width row)[j.val]? = some (row.1[j.val]?.getD 0) := by
  rw [equationRow,List.getElem?_append_left (by simp)]
  simp only [List.getElem?_ofFn,dif_pos j.isLt]
theorem equationRow_rhs (width : Nat) (row : Equation) :
    (equationRow width row)[width]? = some row.2 := by
  rw [equationRow,List.getElem?_append_right (by simp)]
  simp
theorem equationRow_of_size (width : Nat) (row : Equation) (sized : row.1.size=width) :
    equationRow width row = row.1.toList ++ [row.2] := by
  unfold equationRow
  congr 1
  apply List.ext_getElem (by simp [sized])
  intro index leftBound _rightBound
  have inside : index < row.1.size := by simpa only [List.length_ofFn,sized] using leftBound
  simp only [List.getElem_ofFn,Array.getElem_toList,Array.getElem?_eq_getElem inside,Option.getD_some]
theorem equationMatrix_of_sized (width : Nat) (rows : List Equation) (sized : RowsSized width rows) :
    equationMatrix width rows = rows.map (fun row => row.1.toList ++ [row.2]) := by
  apply List.map_congr_left
  intro row member
  exact equationRow_of_size width row (sized row member)
theorem column_coeff (width : Nat) (rows : List Equation) (j : Fin width) :
    column (equationMatrix width rows) j.val = rows.map (fun row => row.1[j.val]?.getD 0) := by
  simp only [column,equationMatrix,List.map_map,Function.comp_def,equationRow_coeff,Option.getD_some]
theorem column_rhs (width : Nat) (rows : List Equation) :
    column (equationMatrix width rows) width = rows.map Prod.snd := by
  simp only [column,equationMatrix,List.map_map,Function.comp_def,equationRow_rhs,Option.getD_some]
theorem equationMatrix_column_selected (width : Nat) (rows : List Equation) (j : Fin (width+1)) :
    List.Forall₂ (fun row value => row[j.val]? = some value)
      (equationMatrix width rows) (column (equationMatrix width rows) j.val) := by
  induction rows with
  | nil => exact List.Forall₂.nil
  | cons row rows ih =>
    apply List.Forall₂.cons _ ih
    by_cases coefficient : j.val < width
    · simp only [equationRow_coeff width row ⟨j.val,coefficient⟩,Option.getD_some]
    · have last : j.val=width := by omega
      simp only [last,equationRow_rhs,Option.getD_some]
theorem dot_map {α : Type} (rows : List α) (left right : α → Rat) :
    dot (rows.map left) (rows.map right) = (rows.map (fun row => left row*right row)).sum := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    change left row*right row + dot (rows.map left) (rows.map right) =
      left row*right row + (rows.map (fun row => left row*right row)).sum
    rw [ih]
theorem normal_coeff_dot (width : Nat) (rows : List Equation) (i j : Fin width) :
    (normalSystem width rows).coeff i j =
      dot (column (equationMatrix width rows) i.val) (column (equationMatrix width rows) j.val) := by
  rw [column_coeff,column_coeff,dot_map]
  rfl
theorem normal_rhs_dot (width : Nat) (rows : List Equation) (i : Fin width) :
    (normalSystem width rows).rhs i =
      dot (column (equationMatrix width rows) i.val) (column (equationMatrix width rows) width) := by
  rw [column_coeff,column_rhs,dot_map]
  rfl
theorem augmentedRow_coeff {width : Nat} (system : RationalSystem width) (i j : Fin width) :
    (StoredGaussian.augmentedRow system i)[j.val]? = some (system.coeff i j) := by
  rw [StoredGaussian.augmentedRow,List.getElem?_append_left (by simp)]
  simp only [List.getElem?_ofFn,dif_pos j.isLt]
theorem augmentedRow_rhs {width : Nat} (system : RationalSystem width) (i : Fin width) :
    (StoredGaussian.augmentedRow system i)[width]? = some (system.rhs i) := by
  rw [StoredGaussian.augmentedRow,List.getElem?_append_right (by simp)]
  simp
theorem normal_row_dot (width : Nat) (rows : List Equation) (i : Fin width) (j : Fin (width+1)) :
    (StoredGaussian.augmentedRow (normalSystem width rows) i)[j.val]? =
      some (dot (column (equationMatrix width rows) i.val) (column (equationMatrix width rows) j.val)) := by
  by_cases coefficient : j.val < width
  · rw [augmentedRow_coeff _ i ⟨j.val,coefficient⟩,normal_coeff_dot]
  · have last : j.val=width := by omega
    rw [last,augmentedRow_rhs,normal_rhs_dot]
theorem normal_row_ofFn (width : Nat) (rows : List Equation) (i : Fin width) :
    StoredGaussian.augmentedRow (normalSystem width rows) i =
      List.ofFn (fun j : Fin (width+1) =>
        dot (column (equationMatrix width rows) i.val) (column (equationMatrix width rows) j.val)) := by
  apply List.ext_getElem?
  intro j
  by_cases inside : j < width+1
  · rw [normal_row_dot width rows i ⟨j,inside⟩]
    simp only [List.getElem?_ofFn,dif_pos inside]
  · rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by simp;omega)]
theorem normalMatrix_ofFn (width : Nat) (rows : List Equation) :
    StoredGaussian.augmentedMatrix (normalSystem width rows) =
      List.ofFn (fun i : Fin width => List.ofFn (fun j : Fin (width+1) =>
        dot (column (equationMatrix width rows) i.val) (column (equationMatrix width rows) j.val))) := by
  unfold StoredGaussian.augmentedMatrix
  apply congrArg List.ofFn
  funext i
  exact normal_row_ofFn width rows i
theorem normal_dot_integral (width : Nat) (rows : List Equation)
    (coeffIntegral : ∀ r i, (rowMatrix width rows r i).den=1)
    (rhsIntegral : ∀ r, (rowRhs rows r).den=1)
    (i : Fin width) (j : Fin (width+1)) :
    (dot (column (equationMatrix width rows) i.val) (column (equationMatrix width rows) j.val)).den=1 := by
  by_cases coefficient : j.val < width
  · rw [←normal_coeff_dot width rows i ⟨j.val,coefficient⟩,
      GaussianBits.normal_coeff_cast width rows coeffIntegral]
    exact Rat.den_intCast _
  · have last : j.val=width := by omega
    rw [last,←normal_rhs_dot width rows i,
      GaussianBits.normal_rhs_cast width rows coeffIntegral rhsIntegral]
    exact Rat.den_intCast _
theorem original_equation_dot (width : Nat) (row : Equation) (solution : Fin width → Rat) :
    dot (List.ofFn (fun i : Fin width => row.1[i.val]?.getD 0)) (List.ofFn solution) =
      ((List.finRange width).map (fun i => (row.1[i.val]?.getD 0)*solution i)).sum := by
  rw [List.ofFn_eq_map,List.ofFn_eq_map,dot_map]
theorem original_equation_dot_sized (width : Nat) (row : Equation) (sized : row.1.size=width)
    (solution : Fin width → Rat) :
    dot row.1.toList (List.ofFn solution) =
      ((List.finRange width).map (fun i => (row.1[i.val]?.getD 0)*solution i)).sum := by
  have coefficients : List.ofFn (fun i : Fin width => row.1[i.val]?.getD 0) = row.1.toList := by
    have equality := equationRow_of_size width row sized
    exact List.append_cancel_right equality
  rw [←coefficients]
  exact original_equation_dot width row solution
end Counting.GaussianNormalMatrix
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AnchorCoefficient
theorem coefficient_eq (node : Executable.Node) (parent : Nat) :
    coefficient node parent = (Executable.countFrom node parent : Rat) -
      if node.parent == some parent then (node.degree : Rat) else 0 := by
  unfold coefficient chargedDegree
  split <;> simp
def selectedNodes (nodes : List Executable.Node) (level : Nat) : List Executable.Node :=
  nodes.filter (fun node => node.level == level)
def flowRow (nodes : List Executable.Node) (anchor parent : Nat) : List Rat :=
  (selectedNodes nodes anchor).map (fun node => coefficient node parent) ++ [0]
def leaderRow (nodes : List Executable.Node) (anchor leaders : Nat) : List Rat :=
  (selectedNodes nodes anchor).map (fun node => if node.leader then 1 else 0) ++ [(leaders : Rat)]
def matrix (vista : Executable.Vista) (anchor leaders : Nat) : List (List Rat) :=
  ((Executable.levelNodes vista (anchor-1)).map (flowRow vista.nodes.toList anchor)) ++
    [leaderRow vista.nodes.toList anchor leaders]
theorem range_nodes (vista : Executable.Vista) :
    (List.range vista.nodes.size).map vista.node = vista.nodes.toList := by
  apply List.ext_getElem
  · simp
  · intro i leftBound rightBound
    simp only [List.length_map,List.length_range] at leftBound
    simp [Executable.Vista.node,Array.getElem?_eq_getElem leftBound]
theorem selectedNodes_eq (vista : Executable.Vista) (level : Nat) :
    selectedNodes vista.nodes.toList level =
      (Executable.levelNodes vista level).map vista.node := by
  rw [selectedNodes,←range_nodes]
  simp only [List.filter_map,Executable.levelNodes,Function.comp_def]
theorem matrix_eq_anchorRows (vista : Executable.Vista) (anchor leaders : Nat) :
    matrix vista anchor leaders = GaussianNormalMatrix.equationMatrix
      (Executable.levelNodes vista anchor).length (Executable.anchorRows vista anchor leaders) := by
  rw [GaussianNormalMatrix.equationMatrix_of_sized _ _ (Executable.anchorRows_sized _ _ _)]
  simp [matrix,flowRow,leaderRow,selectedNodes_eq,Executable.anchorRows,coefficient_eq,
    List.map_map,Function.comp_def]
end Counting.StackMachine.AnchorCoefficient
end
section
namespace Counting.StackMachine.AnchorRow
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
abbrev loop : Routine 38 := forEach 37 item
theorem unary_append_cons (n : Nat) (suffix : List Bool) :
    List.replicate n true++true::suffix=true::(List.replicate n true++suffix) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ,List.cons_append] using congrArg (List.cons true) ih
def values (nodes : List Executable.Node) (query anchor : Nat) : List Rat :=
  (AnchorCoefficient.selectedNodes nodes anchor).map (fun node=>AnchorCoefficient.coefficient node query)
theorem loop_executes (nodes : List Executable.Node) (query anchor : Nat)
    (suffix reversed width : List Bool) (limit : Nat)
    (inputBound : (Encoding.sequence Encoding.node nodes++suffix).length ≤ limit) :
    ∃ time ≤ nodes.length*(200000*(limit+query.size+anchor.size+1)^3+2)+1,
      Executes loop
        (file (Encoding.sequence Encoding.node nodes++suffix) query.bits anchor.bits [] [] reversed width
          (List.replicate nodes.length true) []) time
        (file suffix query.bits anchor.bits [] []
          ((Encoding.sequence (Encoding.framed Encoding.rational) (values nodes query anchor)).reverse++reversed)
          (List.replicate (values nodes query anchor).length true++width) [] []) := by
  induction nodes generalizing reversed width with
  | nil =>
    obtain ⟨ran,halted⟩ := repeat_empty (37:Fin 40) item
      (file suffix query.bits anchor.bits [] [] reversed width [] []) rfl
    refine ⟨1,by simp,⟨1,_⟩,ran,halted,?_⟩
    simp [values,AnchorCoefficient.selectedNodes,Encoding.sequence]
  | cons node nodes ih =>
    let source := Encoding.sequence Encoding.node nodes++suffix
    let counter := List.replicate nodes.length true
    let start := file (Encoding.node.encode node++source) query.bits anchor.bits [] [] reversed width (true::counter) []
    let nextRev := nextReversed node query anchor reversed
    let nextCount := nextWidth node anchor width
    have popped : Function.update start 37 counter=
        file (Encoding.node.encode node++source) query.bits anchor.bits [] [] reversed width counter [] := by
      funext r;fin_cases r <;> simp [start,file]
    obtain ⟨bodyTime,bodyBound,bodyFinish,bodyRun,bodyHalt,bodyStore⟩ :=
      item_executes node query anchor source reversed width counter
    have nextInput : (Encoding.sequence Encoding.node nodes++suffix).length ≤ limit := by
      simp only [Encoding.sequence,List.length_append] at inputBound ⊢
      omega
    obtain ⟨tailTime,tailBound,tailFinish,tailRun,tailHalt,tailStore⟩ := ih nextRev nextCount nextInput
    have firstRun := repeat_iteration (37:Fin 40) item start true counter rfl bodyTime bodyFinish
      (by rw [popped];exact bodyRun) bodyHalt
    refine ⟨bodyTime+2+tailTime,?_,tailFinish,?_,tailHalt,?_⟩
    · have bodyLimit : bodyTime ≤ 200000*(limit+query.size+anchor.size+1)^3 := by
        apply bodyBound.trans
        gcongr
        simpa only [Encoding.sequence,List.append_assoc,source] using inputBound
      simp only [List.length_cons]
      nlinarith
    · simp only [Encoding.sequence,List.append_assoc,List.length_cons,List.replicate_succ]
      change Machine.run (step loop.program) (bodyTime+2+tailTime) ⟨0,start⟩=some tailFinish
      rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
      exact tailRun
    · rw [tailStore]
      by_cases equal : node.level=anchor
      · simp [values,AnchorCoefficient.selectedNodes,equal,Encoding.sequence,Encoding.framed,
          nextRev,nextCount,nextReversed,nextWidth,word,List.reverse_append,List.append_assoc,
          List.replicate_succ,unary_append_cons]
      · simp [values,AnchorCoefficient.selectedNodes,equal,
          nextRev,nextCount,nextReversed,nextWidth]
end Counting.StackMachine.AnchorRow
end
section
namespace Counting.StackMachine.AnchorRow
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
abbrev finish : Routine 38 := sequence (ofProgram (Unary.toBinaryProgram 37 36 38 39))
  (sequence (frameRoutine 37 38 39 22)
    (sequence (ofProgram (ListPrograms.reverseProgram 38 35 22)) (move 37 39 22 38)))
theorem finish_executes (store : Store 38) (stream : List Bool)
    (outputEmpty : store 22=[]) (binaryEmpty : store 38=[]) (scratchEmpty : store 39=[])
    (reversed : store 35=stream.reverse) :
    ∃ time ≤ 4*(store 36).length*((store 36).length+1)+
        17*(store 36).length+2*stream.length+20,
      Executes finish store time
        (Function.update (Function.update (Function.update store 36 []) 35 []) 22
          (Encoding.natural.encode (store 36).length++stream)) := by
  obtain ⟨time,bounded,a⟩ := toBinary_executes 37 (36:Fin 40) 38 39 (by decide) (by decide) (by decide)
    store 0 binaryEmpty scratchEmpty
  simp only [Nat.zero_add] at a bounded
  let binary := Function.update (Function.update store 36 []) 38 (store 36).length.bits
  change Executes _ store time binary at a
  have b := frame_executes_updates 37 (38:Fin 40) 39 22 (by decide) (by decide) (by decide) binary
    (by simp [binary,outputEmpty])
  let framed := Function.update (Function.update store 36 []) 39 (Encoding.natural.encode (store 36).length)
  have bs : Function.update (Function.update binary 38 []) 39 (Encoding.frame (binary 38)++binary 39)=framed := by
    funext r
    by_cases r36 : r=36
    · subst r;simp [binary,framed]
    · by_cases r38 : r=38
      · subst r;simp [binary,framed,binaryEmpty]
      · by_cases r39 : r=39
        · subst r;simp [binary,framed,scratchEmpty,Encoding.natural]
        · simp [binary,framed,r36,r38,r39]
  rw [bs] at b
  change Executes _ binary (5*(store 36).length.bits.length+4) framed at b
  have c := reverse_executes 38 (35:Fin 40) 22 (by decide) framed
  let forward := Function.update (Function.update framed 35 []) 22 stream
  have cs : Function.update (Function.update framed 35 []) 22 ((framed 35).reverse++framed 22)=forward := by
    simp [forward,framed,reversed,outputEmpty]
  rw [cs] at c
  have readStream : framed 35=stream.reverse := by simp [framed,reversed]
  rw [readStream] at c
  have d := move_executes 37 (39:Fin 40) 22 38 (by decide) (by decide) (by decide) forward
    (by simp [forward,framed,binaryEmpty])
  have ds : Function.update (Function.update forward 22 (forward 39++forward 22)) 39 []=
      Function.update (Function.update (Function.update store 36 []) 35 []) 22
        (Encoding.natural.encode (store 36).length++stream) := by
    funext r
    by_cases r22 : r=22
    · subst r;simp [forward,framed]
    · by_cases r35 : r=35
      · subst r;simp [forward,framed]
      · by_cases r36 : r=36
        · subst r;simp [forward,framed]
        · by_cases r39 : r=39
          · subst r;simp [forward,framed,scratchEmpty]
          · simp [forward,framed,r22,r35,r36,r39]
  rw [ds] at d
  change Executes _ forward (6*(Encoding.natural.encode (store 36).length).length+4) _ at d
  have composed := a.sequence (b.sequence (c.sequence d))
  refine ⟨_,?_,composed⟩
  have size : (store 36).length.size ≤ (store 36).length := Nat.size_le.mpr (store 36).length.lt_two_pow_self
  simp only [Encoding.bits_length,Encoding.natural_length,List.length_reverse]
  omega
end Counting.StackMachine.AnchorRow
end
section
namespace Counting.StackMachine.AnchorRow
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
abbrev appendZero : Routine 38 := sequence (prepend 22 (Encoding.rational.encode 0)) emit
abbrev row : Routine 38 := sequence loop (sequence appendZero finish)
theorem appendZero_executes (input query anchor reversed width counter : List Bool) :
    Executes appendZero (file input query anchor [] [] reversed width counter []) 66
      (file input query anchor [] []
        ((Encoding.frame (Encoding.rational.encode 0)).reverse++reversed) (true::width) counter []) := by
  have a := prepend_executes (22:Fin 40) (Encoding.rational.encode 0)
    (file input query anchor [] [] reversed width counter [])
  let prepared := file input query anchor (Encoding.rational.encode 0) [] reversed width counter []
  have as' : Function.update (file input query anchor [] [] reversed width counter []) 22
      (Encoding.rational.encode 0++[])=prepared := by funext r;fin_cases r <;> simp [prepared,file]
  change Executes _ _ (2*(Encoding.rational.encode 0).length)
    (Function.update (file input query anchor [] [] reversed width counter []) 22
      (Encoding.rational.encode 0++[])) at a
  have zeroLength : (Encoding.rational.encode 0).length=5 := rfl
  rw [zeroLength] at a
  rw [as'] at a
  have b := emit_executes prepared rfl rfl
  have bs : Function.update (Function.update (Function.update prepared 22 []) 35
      ((Encoding.frame (prepared 22)).reverse++prepared 35)) 36 (true::prepared 36)=
      file input query anchor [] []
        ((Encoding.frame (Encoding.rational.encode 0)).reverse++reversed) (true::width) counter [] := by
    funext r;fin_cases r <;> simp [prepared,file]
  rw [bs] at b
  change Executes _ prepared (9*(Encoding.rational.encode 0).length+10) _ at b
  rw [zeroLength] at b
  exact a.sequence b
def rowBudget (nodes : List Executable.Node) (query anchor limit : Nat) : Nat :=
  nodes.length*(200000*(limit+query.size+anchor.size+1)^3+2)+1+1+
    (66+1+(4*((values nodes query anchor).length+1)*((values nodes query anchor).length+2)+
      17*((values nodes query anchor).length+1)+
      2*(Encoding.sequence (Encoding.framed Encoding.rational) (values nodes query anchor++[0])).length+20))
theorem row_executes (nodes : List Executable.Node) (query anchor : Nat) (suffix : List Bool)
    (limit : Nat) (inputBound : (Encoding.sequence Encoding.node nodes++suffix).length ≤ limit) :
    ∃ time ≤ rowBudget nodes query anchor limit,
      Executes row
        (file (Encoding.sequence Encoding.node nodes++suffix) query.bits anchor.bits [] [] [] []
          (List.replicate nodes.length true) []) time
        (file suffix query.bits anchor.bits
          (Encoding.rationalRow.encode (AnchorCoefficient.flowRow nodes anchor query)) [] [] [] [] []) := by
  obtain ⟨loopTime,loopBound,loopRun⟩ := loop_executes nodes query anchor suffix [] [] limit inputBound
  simp only [List.append_nil] at loopRun
  let coefficients := values nodes query anchor
  let stream := Encoding.sequence (Encoding.framed Encoding.rational) (coefficients++[0])
  have zeroRun := appendZero_executes suffix query.bits anchor.bits
    (Encoding.sequence (Encoding.framed Encoding.rational) coefficients).reverse
    (List.replicate coefficients.length true) []
  let finished := file suffix query.bits anchor.bits [] [] stream.reverse
    (List.replicate (coefficients.length+1) true) [] []
  have zeroStore : file suffix query.bits anchor.bits [] []
      ((Encoding.frame (Encoding.rational.encode 0)).reverse++
        (Encoding.sequence (Encoding.framed Encoding.rational) coefficients).reverse)
      (true::List.replicate coefficients.length true) [] []=finished := by
    have append : Encoding.sequence (Encoding.framed Encoding.rational) (coefficients++[0])=
        Encoding.sequence (Encoding.framed Encoding.rational) coefficients++Encoding.frame (Encoding.rational.encode 0) := by
      induction coefficients with
      | nil => simp [Encoding.sequence,Encoding.framed]
      | cons value values ih => simp only [List.cons_append,Encoding.sequence,ih,List.append_assoc]
    simp only [finished,stream,append,List.reverse_append,List.replicate_succ]
  rw [zeroStore] at zeroRun
  obtain ⟨finishTime,finishBound,finishRun⟩ := finish_executes finished stream rfl rfl rfl rfl
  have finishStore : Function.update (Function.update (Function.update finished 36 []) 35 []) 22
      (Encoding.natural.encode (finished 36).length++stream)=
      file suffix query.bits anchor.bits
        (Encoding.rationalRow.encode (AnchorCoefficient.flowRow nodes anchor query)) [] [] [] [] [] := by
    have width : (finished 36).length=coefficients.length+1 := by simp [finished,file]
    rw [width]
    have code : Encoding.natural.encode (coefficients.length+1)++stream=
        Encoding.rationalRow.encode (AnchorCoefficient.flowRow nodes anchor query) := by
      simp [Encoding.rationalRow,Encoding.list,AnchorCoefficient.flowRow,coefficients,values,stream]
    rw [code]
    funext r;fin_cases r <;> simp [finished,file]
  rw [finishStore] at finishRun
  have composed := loopRun.sequence (zeroRun.sequence finishRun)
  refine ⟨loopTime+1+(66+1+finishTime),?_,composed⟩
  change finishTime ≤ 4*(List.replicate (coefficients.length+1) true).length*
    ((List.replicate (coefficients.length+1) true).length+1)+
    17*(List.replicate (coefficients.length+1) true).length+2*stream.length+20 at finishBound
  simp only [List.length_replicate] at finishBound
  dsimp only [rowBudget]
  dsimp only [coefficients,stream] at finishBound
  have assoc : (values nodes query anchor).length+1+1=(values nodes query anchor).length+2 := by omega
  rw [assoc] at finishBound
  omega
end Counting.StackMachine.AnchorRow
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AnchorRow
private theorem sequence_length_bound {α : Type} (codec : Encoding.Codec α) (values : List α) (bound : Nat)
    (bounded : ∀ value∈values,(codec.encode value).length ≤ bound) :
    (Encoding.sequence codec values).length ≤ values.length*bound := by
  induction values with
  | nil => simp [Encoding.sequence]
  | cons value values ih =>
    have head := bounded value (by simp)
    have rest := ih (by intro x member;exact bounded x (List.mem_cons_of_mem value member))
    simp only [Encoding.sequence,List.length_append,List.length_cons]
    nlinarith
private theorem node_length_mem (nodes : List Executable.Node) (node : Executable.Node) (member : node∈nodes) :
    (Encoding.node.encode node).length ≤ (Encoding.sequence Encoding.node nodes).length := by
  induction nodes with
  | nil => simp at member
  | cons first nodes ih =>
    simp only [Encoding.sequence,List.length_append]
    rcases List.mem_cons.mp member with rfl|inside
    · omega
    · have bound := ih inside;omega
theorem values_length (nodes : List Executable.Node) (query anchor : Nat) :
    (values nodes query anchor).length ≤ nodes.length := by
  simpa only [values,List.length_map,AnchorCoefficient.selectedNodes] using
    List.length_filter_le (fun node=>node.level==anchor) nodes
theorem nodes_length (nodes : List Executable.Node) :
    nodes.length ≤ (Encoding.sequence Encoding.node nodes).length := by
  induction nodes with
  | nil => rfl
  | cons node nodes ih =>
    have positive : 0<(Encoding.node.encode node).length := by
      rw [Encoding.node_length];unfold Encoding.nodeBits;omega
    simp only [Encoding.sequence,List.length_append,List.length_cons]
    omega
theorem stream_length (nodes : List Executable.Node) (query anchor limit : Nat)
    (inputBound : (Encoding.sequence Encoding.node nodes).length ≤ limit) :
    (Encoding.sequence (Encoding.framed Encoding.rational) (values nodes query anchor++[0])).length ≤
      ((values nodes query anchor).length+1)*(4000*(limit+1)+1) := by
  have bounded : ∀ value∈values nodes query anchor++[0],
      ((Encoding.framed Encoding.rational).encode value).length ≤ 4000*(limit+1)+1 := by
    intro value member
    rw [Encoding.framed_length]
    rcases List.mem_append.mp member with member|last
    · obtain ⟨node,nodeMember,rfl⟩ := List.mem_map.mp member
      have belongs : node∈nodes := (List.mem_filter.mp nodeMember).1
      have bound := AnchorCoefficient.coefficient_word_length node query
      have encoded := (node_length_mem nodes node belongs).trans inputBound
      omega
    · have zero : value=0 := List.mem_singleton.mp last
      subst value
      have length : (Encoding.rational.encode 0).length=5 := rfl
      rw [length]
      omega
  simpa only [List.length_append,List.length_singleton] using
    sequence_length_bound (Encoding.framed Encoding.rational) (values nodes query anchor++[0]) _ bounded
theorem rowBudget_polynomial (nodes : List Executable.Node) (query anchor limit : Nat)
    (inputBound : (Encoding.sequence Encoding.node nodes).length ≤ limit) :
    rowBudget nodes query anchor limit ≤ 300000*(limit+query.size+anchor.size+1)^4 := by
  have count := (nodes_length nodes).trans inputBound
  have selected := values_length nodes query anchor
  have stream := stream_length nodes query anchor limit inputBound
  let size := limit+query.size+anchor.size+1
  have positive : 1 ≤ size := by dsimp only [size];omega
  have countSize : nodes.length ≤ size := by dsimp only [size];omega
  have selectedSize : (values nodes query anchor).length+1 ≤ size := by dsimp only [size];omega
  have limitSize : limit+1 ≤ size := by dsimp only [size];omega
  have streamBound : (Encoding.sequence (Encoding.framed Encoding.rational) (values nodes query anchor++[0])).length ≤
      size*(4000*size+1) := stream.trans (Nat.mul_le_mul selectedSize (by omega))
  have mainBound : nodes.length*(200000*size^3+2) ≤ size*(200000*size^3+2) :=
    Nat.mul_le_mul_right _ countSize
  have squareBound : ((values nodes query anchor).length+1)*((values nodes query anchor).length+2) ≤ size*(size+1) :=
    Nat.mul_le_mul selectedSize (by omega)
  have linear : size ≤ size^4 := Nat.le_self_pow (by decide) _
  have square : size^2 ≤ size^4 := Nat.pow_le_pow_right positive (by decide)
  change rowBudget nodes query anchor limit ≤ 300000*size^4
  unfold rowBudget
  change nodes.length*(200000*size^3+2)+1+1+(66+1+(4*((values nodes query anchor).length+1)*
    ((values nodes query anchor).length+2)+17*((values nodes query anchor).length+1)+
    2*(Encoding.sequence (Encoding.framed Encoding.rational) (values nodes query anchor++[0])).length+20)) ≤ _
  nlinarith only [mainBound,squareBound,streamBound,linear,square,selectedSize,positive]
end Counting.StackMachine.AnchorRow
end
section
namespace Counting.StackMachine.AnchorMatrix
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def bank (inner : Store 38) (table previous saved count matrix rows outer leaders : List Bool) : Store 48 :=
  fun r=>if h:r.val<40 then inner ⟨r.val,h⟩ else
    match r.val with
    | 40=>table | 41=>previous | 44=>saved | 45=>count
    | 46=>matrix | 47=>rows | 48=>outer | 49=>leaders | _=>[]
def rowRoles : Fin 40 ↪ Fin 50 :=
  ⟨fun r=>⟨r.val,by have:=r.isLt;omega⟩,by intro a b h;exact Fin.ext (congrArg (fun r:Fin 50=>r.val) h)⟩
theorem lift_executes (routine : Routine 38) (before after : Store 38) (time : Nat)
    (table previous saved count matrix rows outer leaders : List Bool)
    (ran : Executes routine before time after) :
    Executes (relocate routine rowRoles) (bank before table previous saved count matrix rows outer leaders) time
      (bank after table previous saved count matrix rows outer leaders) := by
  apply relocate_executes_frame routine rowRoles _ _ _ _ time _ _ _ ran
  · funext r;simp [bank,rowRoles,r.isLt]
  · intro r;simp [bank,rowRoles,r.isLt]
  · intro r outside
    have above : ¬r.val<40 := by
      intro below
      exact outside ⟨r.val,below⟩ (Fin.ext rfl)
    simp [bank,above]
abbrev emit : Routine 48 := sequence (frameRoutine 47 22 38 39)
  (sequence (ofProgram (ListPrograms.reverseProgram 48 38 46)) (pushBit 47 true))
abbrev flow : Routine 48 := sequence (move 47 0 44 39)
  (sequence (ofProgram (ListPrograms.copyProgram 47 40 0 39))
    (sequence (ofProgram (ListPrograms.copyProgram 47 45 37 39))
      (sequence (relocate AnchorRow.row rowRoles)
        (sequence (clear 0) (sequence (move 47 44 0 39) emit)))))
theorem emit_executes (store : Store 48) (frameEmpty : store 38=[]) (scratchEmpty : store 39=[]) :
    Executes emit store (9*(store 22).length+10)
      (Function.update (Function.update (Function.update store 22 []) 46
        ((Encoding.frame (store 22)).reverse++store 46)) 47 (true::store 47)) := by
  have a := frame_executes_updates 47 (22:Fin 50) 38 39 (by decide) (by decide) (by decide) store scratchEmpty
  let framed := Function.update (Function.update store 22 []) 38 (Encoding.frame (store 22))
  have as' : Function.update (Function.update store 22 []) 38 (Encoding.frame (store 22)++store 38)=framed := by
    simp [framed,frameEmpty]
  rw [as'] at a
  have b := reverse_executes 48 (38:Fin 50) 46 (by decide) framed
  let reversed := Function.update (Function.update store 22 []) 46 ((Encoding.frame (store 22)).reverse++store 46)
  have bs : Function.update (Function.update framed 38 []) 46 ((framed 38).reverse++framed 46)=reversed := by
    funext r
    by_cases a : r=22
    · subst r;simp [framed,reversed]
    · by_cases b : r=46
      · subst r;simp [framed,reversed]
      · by_cases c : r=38
        · subst r;simp [framed,reversed,frameEmpty]
        · simp [framed,reversed,a,b,c]
  rw [bs] at b
  have c := pushBit_executes (47:Fin 50) true reversed
  change Executes _ _ 1 (Function.update reversed 47 (true::store 47)) at c
  have composed := a.sequence (b.sequence c)
  convert composed using 1
  simp only [framed,Function.update_self,Encoding.frame_length]
  omega
end Counting.StackMachine.AnchorMatrix
end
section
namespace Counting.StackMachine.AnchorMatrix
set_option maxHeartbeats 2000000
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def inputWord (anchor leaders : Nat) (vista : Executable.Vista) : List Bool :=
  Encoding.natural.encode anchor++Encoding.natural.encode leaders++Encoding.vista.encode vista
def inputFile (input anchor leaders previous table count outer flag : List Bool) : Store 48 :=
  fun r=>if r=0 then input else if r=34 then anchor else if r=49 then leaders
    else if r=41 then previous else if r=40 then table else if r=45 then count
    else if r=48 then outer else if r=1 then flag else []
def inputHeaderRoles : FullListWorkspace 33 :=
  ⟨![0,1,2,3,45,4,5,6,7,8,9,10,11,12,13,14,15],by decide⟩
def predecessorRoles : Binary.PredWorkspace 42 := ⟨![34,41,2,3,4,5,6,7],by decide⟩
abbrev prepareInput : Routine 48 := sequence (ofProgram (unframeProgram 47 0 34 39))
  (sequence (ofProgram (unframeProgram 47 0 49 39))
    (sequence (pushBit 1 true) (sequence (readListHeader 33 inputHeaderRoles)
      (sequence (clear 1) (sequence (Binary.predecessor 42 predecessorRoles)
        (sequence (ofProgram (ListPrograms.copyProgram 47 0 40 39))
          (ofProgram (ListPrograms.copyProgram 47 45 48 39))))))))
theorem initialize_executes (anchor leaders : Nat) (vista : Executable.Vista) :
    ∃ time ≤ 2000*((inputWord anchor leaders vista).length+1)^3,
      Executes prepareInput (inputFile (inputWord anchor leaders vista) [] [] [] [] [] [] []) time
        (bank (AnchorRow.file (Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom)
            [] anchor.bits [] [] [] [] [] [])
          (Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom)
          (anchor-1).bits [] (List.replicate vista.nodes.size true) [] []
          (List.replicate vista.nodes.size true) leaders.bits) := by
  let code := Encoding.vista.encode vista
  let table := Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom
  let count := List.replicate vista.nodes.size true
  let initial := inputFile (inputWord anchor leaders vista) [] [] [] [] [] [] []
  let first := inputFile (Encoding.natural.encode leaders++code) anchor.bits [] [] [] [] [] []
  have a := unframe_canonical_executes 47 (0:Fin 50) 34 39 (by decide) (by decide) (by decide)
    initial anchor.bits (Encoding.natural.encode leaders++code)
    (by simp [initial,inputFile,inputWord,Encoding.natural,code,List.append_assoc]) rfl
  have as' : Function.update (Function.update initial 0 (Encoding.natural.encode leaders++code)) 34
      (anchor.bits++initial 34)=first := by
    funext r;fin_cases r <;> simp [initial,first,inputFile]
  rw [as'] at a
  let parameters := inputFile code anchor.bits leaders.bits [] [] [] [] []
  have b := unframe_canonical_executes 47 (0:Fin 50) 49 39 (by decide) (by decide) (by decide)
    first leaders.bits code rfl rfl
  have bs : Function.update (Function.update first 0 code) 49 (leaders.bits++first 49)=parameters := by
    funext r;fin_cases r <;> simp [first,parameters,inputFile]
  rw [bs] at b
  let ready := inputFile code anchor.bits leaders.bits [] [] [] [] [true]
  have c := pushBit_executes (1:Fin 50) true parameters
  have cs : Function.update parameters 1 (true::parameters 1)=ready := by
    funext r;fin_cases r <;> simp [parameters,ready,inputFile]
  rw [cs] at c
  obtain ⟨headerTime,headerBound,d⟩ := readListHeader_canonical 33 inputHeaderRoles ready true [] rfl
    (by intro i member;fin_cases i <;> simp_all [ready,inputFile,inputHeaderRoles])
    Encoding.node (by intro node;rw [Encoding.node_length];unfold Encoding.nodeBits;omega)
    vista.nodes.toList (Encoding.natural.encode vista.bottom) rfl
  let counted := inputFile table anchor.bits leaders.bits [] [] count [] [true]
  have ds : Function.update (Function.update ready (inputHeaderRoles 0)
      (Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom))
      (inputHeaderRoles 4) (List.replicate vista.nodes.toList.length true)=counted := by
    funext r;fin_cases r <;> simp [ready,counted,inputFile,inputHeaderRoles,table,count]
  rw [ds] at d
  let cleared := inputFile table anchor.bits leaders.bits [] [] count [] []
  have e := clear_executes (1:Fin 50) counted
  have es : Function.update counted 1 []=cleared := by
    funext r;fin_cases r <;> simp [counted,cleared,inputFile]
  rw [es] at e
  change Executes _ counted 2 cleared at e
  obtain ⟨predTime,predBound,f⟩ := Binary.predecessor_executes 42 predecessorRoles cleared anchor rfl
    (by intro i member;fin_cases i <;> simp_all [cleared,inputFile,predecessorRoles])
  let previous := inputFile table anchor.bits leaders.bits (anchor-1).bits [] count [] []
  have fs : Function.update cleared (predecessorRoles 1) (anchor-1).bits=previous := by
    funext r;fin_cases r <;> simp [cleared,previous,inputFile,predecessorRoles]
  rw [fs] at f
  let copied := inputFile table anchor.bits leaders.bits (anchor-1).bits table count [] []
  have g := copy_executes 47 (0:Fin 50) 40 39 (by decide) (by decide) (by decide) previous rfl
  have gs : Function.update previous 40 (previous 0++previous 40)=copied := by
    funext r;fin_cases r <;> simp [previous,copied,inputFile]
  rw [gs] at g
  change Executes _ previous (5*table.length+2) copied at g
  let final := bank (AnchorRow.file table [] anchor.bits [] [] [] [] [] []) table (anchor-1).bits [] count [] [] count leaders.bits
  have h := copy_executes 47 (45:Fin 50) 48 39 (by decide) (by decide) (by decide) copied rfl
  have hs : Function.update copied 48 (copied 45++copied 48)=final := by
    funext r;fin_cases r <;> simp [copied,final,inputFile,bank,AnchorRow.file]
  rw [hs] at h
  change Executes _ copied (5*count.length+2) final at h
  have composed := a.sequence (b.sequence (c.sequence (d.sequence (e.sequence (f.sequence (g.sequence h))))))
  refine ⟨_,?_,composed⟩
  have inputLength : (inputWord anchor leaders vista).length=2*anchor.size+1+(2*leaders.size+1)+code.length := by
    simp [inputWord,code,List.length_append,Encoding.natural_length];omega
  have codeEq : code=Encoding.natural.encode vista.nodes.toList.length++table := by
    simp [code,table,Encoding.vista,Encoding.transport,Encoding.product,Encoding.list,List.append_assoc]
  have tableLength : table.length ≤ code.length := by
    rw [codeEq]
    simp only [List.length_append];omega
  have nodesLength : vista.nodes.size ≤ code.length := by
    have bound := AnchorRow.nodes_length vista.nodes.toList
    simp only [Array.length_toList] at bound
    have bound' : (Encoding.sequence Encoding.node vista.nodes.toList).length ≤ table.length := by
      simp only [table,List.length_append];omega
    omega
  have codeBound : code.length+1 ≤ (inputWord anchor leaders vista).length+1 := by omega
  have raised := headerBound.trans (Nat.mul_le_mul_left 1820 (Nat.pow_le_pow_left codeBound 3))
  have linear : (inputWord anchor leaders vista).length+1 ≤ ((inputWord anchor leaders vista).length+1)^3 :=
    Nat.le_self_pow (by decide) _
  simp only [Encoding.bits_length,count,List.length_replicate]
  omega
theorem inputWord_codec (anchor leaders : Nat) (vista : Executable.Vista) :
    inputWord anchor leaders vista=
      (Encoding.product Encoding.natural (Encoding.product Encoding.natural Encoding.vista)).encode (anchor,leaders,vista) := by
  simp [inputWord,Encoding.product,List.append_assoc]
end Counting.StackMachine.AnchorMatrix
end
section
namespace Counting.StackMachine.AnchorMatrix
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
theorem flow_executes (nodes : List Executable.Node) (query anchor : Nat)
    (tail suffix previous matrix rows outer leaders : List Bool) :
    ∃ time ≤ AnchorRow.rowBudget nodes query anchor (Encoding.sequence Encoding.node nodes++suffix).length+
        12*tail.length+5*(Encoding.sequence Encoding.node nodes++suffix).length+5*nodes.length+
        suffix.length+9*(Encoding.rationalRow.encode (AnchorCoefficient.flowRow nodes anchor query)).length+29,
      Executes flow
        (bank (AnchorRow.file tail query.bits anchor.bits [] [] [] [] [] [])
          (Encoding.sequence Encoding.node nodes++suffix) previous [] (List.replicate nodes.length true) matrix rows outer leaders)
        time
        (bank (AnchorRow.file tail query.bits anchor.bits [] [] [] [] [] [])
          (Encoding.sequence Encoding.node nodes++suffix) previous [] (List.replicate nodes.length true)
          ((Encoding.frame (Encoding.rationalRow.encode (AnchorCoefficient.flowRow nodes anchor query))).reverse++matrix)
          (true::rows) outer leaders) := by
  let table := Encoding.sequence Encoding.node nodes++suffix
  let count := List.replicate nodes.length true
  let inner (input output counter : List Bool) := AnchorRow.file input query.bits anchor.bits output [] [] [] counter []
  let start := bank (inner tail [] []) table previous [] count matrix rows outer leaders
  let saved := bank (inner [] [] []) table previous tail count matrix rows outer leaders
  have a := move_executes 47 (0:Fin 50) 44 39 (by decide) (by decide) (by decide) start rfl
  have as' : Function.update (Function.update start 44 (start 0++start 44)) 0 []=saved := by
    funext r;fin_cases r <;> simp [start,saved,inner,bank,AnchorRow.file]
  rw [as'] at a
  change Executes _ start (6*tail.length+4) saved at a
  let copied := bank (inner table [] []) table previous tail count matrix rows outer leaders
  have b := copy_executes 47 (40:Fin 50) 0 39 (by decide) (by decide) (by decide) saved rfl
  have bs : Function.update saved 0 (saved 40++saved 0)=copied := by
    funext r;fin_cases r <;> simp [saved,copied,inner,bank,AnchorRow.file]
  rw [bs] at b
  change Executes _ saved (5*table.length+2) copied at b
  let ready := bank (inner table [] count) table previous tail count matrix rows outer leaders
  have c := copy_executes 47 (45:Fin 50) 37 39 (by decide) (by decide) (by decide) copied rfl
  have cs : Function.update copied 37 (copied 45++copied 37)=ready := by
    funext r;fin_cases r <;> simp [copied,ready,inner,bank,AnchorRow.file]
  rw [cs] at c
  change Executes _ copied (5*count.length+2) ready at c
  simp only [count,List.length_replicate] at c
  obtain ⟨rowTime,rowBound,rowRun⟩ := AnchorRow.row_executes nodes query anchor suffix table.length (by rfl)
  let result := Encoding.rationalRow.encode (AnchorCoefficient.flowRow nodes anchor query)
  let built := bank (inner suffix result []) table previous tail count matrix rows outer leaders
  have d : Executes (relocate AnchorRow.row rowRoles) ready rowTime built :=
    lift_executes AnchorRow.row _ _ rowTime table previous tail count matrix rows outer leaders rowRun
  have e := clear_executes (0:Fin 50) built
  let erased := bank (inner [] result []) table previous tail count matrix rows outer leaders
  have es : Function.update built 0 []=erased := by
    funext r;fin_cases r <;> simp [built,erased,inner,bank,AnchorRow.file]
  rw [es] at e
  change Executes _ built (suffix.length+1) erased at e
  have f := move_executes 47 (44:Fin 50) 0 39 (by decide) (by decide) (by decide) erased rfl
  let restored := bank (inner tail result []) table previous [] count matrix rows outer leaders
  have fs : Function.update (Function.update erased 0 (erased 44++erased 0)) 44 []=restored := by
    funext r;fin_cases r <;> simp [erased,restored,inner,bank,AnchorRow.file]
  rw [fs] at f
  change Executes _ erased (6*tail.length+4) restored at f
  have g := emit_executes restored rfl rfl
  let final := bank (inner tail [] []) table previous [] count
    ((Encoding.frame result).reverse++matrix) (true::rows) outer leaders
  have gs : Function.update (Function.update (Function.update restored 22 []) 46
      ((Encoding.frame (restored 22)).reverse++restored 46)) 47 (true::restored 47)=final := by
    funext r;fin_cases r <;> simp [restored,final,inner,bank,AnchorRow.file]
  rw [gs] at g
  change Executes _ restored (9*result.length+10) final at g
  have composed := a.sequence (b.sequence (c.sequence (d.sequence (e.sequence (f.sequence g)))))
  refine ⟨_,?_,composed⟩
  dsimp only [table,result] at rowBound ⊢
  omega
end Counting.StackMachine.AnchorMatrix
end
section
namespace Counting.StackMachine.AnchorMatrix
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def oldEqualityRoles : Fin 6 ↪ Fin 50 := ⟨![23,41,32,1,2,3],by decide⟩
abbrev selected : Routine 48 := sequence (clear 23) flow
abbrev dispatch : Routine 48 := sequence (Compare.preservingEquality 44 oldEqualityRoles)
  (branchRoutine 32 selected (clear 23))
def flowBudget (nodes : List Executable.Node) (query anchor : Nat) (tail suffix : List Bool) : Nat :=
  AnchorRow.rowBudget nodes query anchor (Encoding.sequence Encoding.node nodes++suffix).length+
    12*tail.length+5*(Encoding.sequence Encoding.node nodes++suffix).length+5*nodes.length+
    suffix.length+9*(Encoding.rationalRow.encode (AnchorCoefficient.flowRow nodes anchor query)).length+29
theorem selected_executes (nodes : List Executable.Node) (query anchor level previous : Nat)
    (tail suffix matrix rows outer leaders : List Bool) :
    ∃ time ≤ level.size+2+flowBudget nodes query anchor tail suffix,
      Executes selected
        (bank (AnchorRow.file tail query.bits anchor.bits [] level.bits [] [] [] [])
          (Encoding.sequence Encoding.node nodes++suffix) previous.bits [] (List.replicate nodes.length true) matrix rows outer leaders)
        time
        (bank (AnchorRow.file tail query.bits anchor.bits [] [] [] [] [] [])
          (Encoding.sequence Encoding.node nodes++suffix) previous.bits [] (List.replicate nodes.length true)
          ((Encoding.frame (Encoding.rationalRow.encode (AnchorCoefficient.flowRow nodes anchor query))).reverse++matrix)
          (true::rows) outer leaders) := by
  let table := Encoding.sequence Encoding.node nodes++suffix
  let before := bank (AnchorRow.file tail query.bits anchor.bits [] level.bits [] [] [] [])
    table previous.bits [] (List.replicate nodes.length true) matrix rows outer leaders
  have a := clear_executes (23:Fin 50) before
  have as' : Function.update before 23 []=
      bank (AnchorRow.file tail query.bits anchor.bits [] [] [] [] [] [])
        table previous.bits [] (List.replicate nodes.length true) matrix rows outer leaders := by
    funext r;fin_cases r <;> simp [before,bank,AnchorRow.file]
  rw [as'] at a
  change Executes _ before (level.bits.length+1) _ at a
  rw [Encoding.bits_length] at a
  obtain ⟨time,bounded,ran⟩ := flow_executes nodes query anchor tail suffix previous.bits matrix rows outer leaders
  refine ⟨level.size+1+1+time,by dsimp only [flowBudget];omega,a.sequence ran⟩
theorem dispatch_executes (nodes : List Executable.Node) (query anchor level previous : Nat)
    (tail suffix matrix rows outer leaders : List Bool) :
    ∃ time ≤ 7*level.size+6*previous.size+20+flowBudget nodes query anchor tail suffix,
      Executes dispatch
        (bank (AnchorRow.file tail query.bits anchor.bits [] level.bits [] [] [] [])
          (Encoding.sequence Encoding.node nodes++suffix) previous.bits [] (List.replicate nodes.length true) matrix rows outer leaders)
        time
        (bank (AnchorRow.file tail query.bits anchor.bits [] [] [] [] [] [])
          (Encoding.sequence Encoding.node nodes++suffix) previous.bits [] (List.replicate nodes.length true)
          (if level=previous then
            (Encoding.frame (Encoding.rationalRow.encode (AnchorCoefficient.flowRow nodes anchor query))).reverse++matrix else matrix)
          (if level=previous then true::rows else rows) outer leaders) := by
  let table := Encoding.sequence Encoding.node nodes++suffix
  let before := bank (AnchorRow.file tail query.bits anchor.bits [] level.bits [] [] [] [])
    table previous.bits [] (List.replicate nodes.length true) matrix rows outer leaders
  have a := Compare.preservingEquality_executes 44 oldEqualityRoles before rfl rfl rfl
  change Executes _ before (Compare.preservingCost level.bits previous.bits)
    (Function.update before 32 [decide (level.bits=previous.bits)]) at a
  have cost := Compare.preservingCost_le level.bits previous.bits
  simp only [Encoding.bits_length] at cost
  have reset (bit : Bool) : Function.update (Function.update before 32 [bit]) 32 []=before := by
    rw [Function.update_idem]
    have empty : before 32=[] := rfl
    rw [←empty,Function.update_eq_self]
  by_cases equal : level=previous
  · have truth : decide (level.bits=previous.bits)=true := by simp [equal]
    rw [truth] at a
    obtain ⟨time,bounded,ran⟩ := selected_executes nodes query anchor level previous tail suffix matrix rows outer leaders
    have b := branch_executes_true (32:Fin 50) selected (clear 23)
      (Function.update before 32 [true]) _ [] time (by simp)
      (by rw [reset];exact ran)
    have composed := a.sequence b
    refine ⟨Compare.preservingCost level.bits previous.bits+1+(1+time),by omega,?_⟩
    simpa only [dispatch,if_pos equal] using composed
  · have falsity : decide (level.bits=previous.bits)=false := by simp [Encoding.bits_injective.eq_iff,equal]
    rw [falsity] at a
    have cleared := clear_executes (23:Fin 50) before
    have clearedStore : Function.update before 23 []=
        bank (AnchorRow.file tail query.bits anchor.bits [] [] [] [] [] [])
          table previous.bits [] (List.replicate nodes.length true) matrix rows outer leaders := by
      funext r;fin_cases r <;> simp [before,bank,AnchorRow.file]
    rw [clearedStore] at cleared
    change Executes _ before (level.bits.length+1) _ at cleared
    rw [Encoding.bits_length] at cleared
    have b := branch_executes_false (32:Fin 50) selected (clear 23)
      (Function.update before 32 [false]) _ [] _ (by simp) (by rw [reset];exact cleared)
    have composed := a.sequence b
    refine ⟨Compare.preservingCost level.bits previous.bits+1+(1+(level.size+1)),by omega,?_⟩
    simpa only [dispatch,if_neg equal] using composed
end Counting.StackMachine.AnchorMatrix
end
section
namespace Counting.StackMachine.GaussianRhs
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
abbrev loop : Routine 11 := forEach 10 body
theorem loop_executes (rows : List (List Rat)) (values : List Rat) (column : Nat)
    (selected : List.Forall₂ (fun row value => row[column]?=some value) rows values)
    (limit : Nat) (bounded : ∀ row∈rows,(Encoding.rationalRow.encode row).length ≤ limit)
    (suffix output header : List Bool) :
    ∃ time ≤ rows.length*(100*(limit+column+2)+2)+1,
      Executes loop
        (state (Encoding.sequence (Encoding.framed Encoding.rationalRow) rows++suffix) output column
          (List.replicate rows.length true) header) time
        (state suffix ((Encoding.sequence (Encoding.framed Encoding.rational) values).reverse++output) column [] header) := by
  induction selected generalizing suffix output header with
  | nil =>
    have ran := repeat_empty (10 : Fin 13) body (state suffix output column [] header) rfl
    exact ⟨1,by simp,⟨⟨1,_⟩,ran.1,ran.2,rfl⟩⟩
  | @cons row value rows values selected tail ih =>
    let rest := Encoding.sequence (Encoding.framed Encoding.rationalRow) rows++suffix
    let firstCode := Encoding.frame (Encoding.rationalRow.encode row)
    let valueCode := Encoding.frame (Encoding.rational.encode value)
    let initial := state (firstCode++rest) output column (true::List.replicate rows.length true) header
    have popped : Function.update initial 10 (List.replicate rows.length true)=
        state (firstCode++rest) output column (List.replicate rows.length true) header := by
      funext r;fin_cases r <;> simp [initial,state,file]
    obtain ⟨bodyTime,bodyBound,bodyFinish,bodyRun,bodyHalt,bodyStore⟩ :=
      body_executes row value column selected rest output (List.replicate rows.length true) header
    have first := repeat_iteration (10 : Fin 13) body initial true (List.replicate rows.length true) rfl
      bodyTime bodyFinish (by rw [popped];exact bodyRun) bodyHalt
    obtain ⟨tailTime,tailBound,tailFinish,tailRun,tailHalt,tailStore⟩ :=
      ih (fun item present => bounded item (by simp [present])) suffix (valueCode.reverse++output) header
    refine ⟨bodyTime+2+tailTime,?_,⟨tailFinish,?_,?_⟩⟩
    · have firstBound := bounded row (by simp)
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · have combined := Machine.run_add (step loop.program) (bodyTime+2) tailTime ⟨0,initial⟩
      rw [first,Option.bind_some,bodyStore,tailRun] at combined
      simpa only [initial,firstCode,rest,Encoding.sequence,Encoding.framed,List.append_assoc,
        List.length_cons,List.replicate_succ] using combined
    · refine ⟨tailHalt,?_⟩
      simpa only [Encoding.sequence,Encoding.framed,List.reverse_append,List.append_assoc,valueCode] using tailStore
end Counting.StackMachine.GaussianRhs
end
section
namespace Counting.StackMachine.GaussianRhs
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
abbrev readHeader : Routine 11 := sequence (ofProgram (unframeProgram 10 0 12 6)) (frameRoutine 10 12 11 6)
abbrev finish : Routine 11 := sequence (ofProgram (ListPrograms.reverseProgram 11 1 12))
  (sequence (move 10 11 12 6) (move 10 12 1 6))
abbrev extract : Routine 11 := sequence readHeader (sequence loop finish)
theorem readHeader_executes (rows : List (List Rat)) (column : Nat) :
    Executes readHeader (state (Encoding.rationalMatrix.encode rows) [] column (List.replicate rows.length true) [])
      (10*rows.length.bits.length+7)
      (state (Encoding.sequence (Encoding.framed Encoding.rationalRow) rows) [] column
        (List.replicate rows.length true) (Encoding.natural.encode rows.length)) := by
  let source := Encoding.rationalMatrix.encode rows
  let suffix := Encoding.sequence (Encoding.framed Encoding.rationalRow) rows
  let counter := List.replicate rows.length true
  let initial := state source [] column counter []
  let parsed := file suffix [] [] [] (List.replicate (column+1) true) [] counter [] rows.length.bits
  have a := unframe_canonical_executes 10 (0 : Fin 13) 12 6 (by decide) (by decide) (by decide)
    initial rows.length.bits suffix rfl rfl
  have aStore : Function.update (Function.update initial 0 suffix) 12 (rows.length.bits++[]) = parsed := by
    funext r;fin_cases r <;> simp [initial,parsed,state,file]
  change Executes _ initial (5*rows.length.bits.length+2)
    (Function.update (Function.update initial 0 suffix) 12 (rows.length.bits++[])) at a
  rw [aStore] at a
  have b := frame_executes_updates 10 (12 : Fin 13) 11 6 (by decide) (by decide) (by decide) parsed rfl
  have bStore : Function.update (Function.update parsed 12 []) 11 (Encoding.frame rows.length.bits++[])=
      state suffix [] column counter (Encoding.natural.encode rows.length) := by
    funext r;fin_cases r <;> simp [parsed,state,file,Encoding.natural]
  change Executes _ parsed (5*rows.length.bits.length+4)
    (Function.update (Function.update parsed 12 []) 11 (Encoding.frame rows.length.bits++[])) at b
  rw [bStore] at b
  convert a.sequence b using 1
  omega
theorem finish_executes (source output header : List Bool) (column : Nat) :
    Executes finish (state source output.reverse column [] header)
      (8*output.length+12*header.length+11)
      (state source (header++output) column [] []) := by
  let initial := state source output.reverse column [] header
  let reversed := file source [] [] [] (List.replicate (column+1) true) [] [] header output
  let joined := file source [] [] [] (List.replicate (column+1) true) [] [] [] (header++output)
  have a := reverse_executes 11 (1 : Fin 13) 12 (by decide) initial
  have aStore : Function.update (Function.update initial 1 []) 12 (output.reverse.reverse++[])=reversed := by
    funext r;fin_cases r <;> simp [initial,reversed,state,file]
  change Executes _ initial (2*output.reverse.length+1)
    (Function.update (Function.update initial 1 []) 12 (output.reverse.reverse++[])) at a
  rw [aStore,List.length_reverse] at a
  have b := move_executes 10 (11 : Fin 13) 12 6 (by decide) (by decide) (by decide) reversed rfl
  have bStore : Function.update (Function.update reversed 12 (header++output)) 11 []=joined := by
    funext r;fin_cases r <;> simp [reversed,joined,file]
  change Executes _ reversed (6*header.length+4)
    (Function.update (Function.update reversed 12 (header++output)) 11 []) at b
  rw [bStore] at b
  have c := move_executes 10 (12 : Fin 13) 1 6 (by decide) (by decide) (by decide) joined rfl
  have cStore : Function.update (Function.update joined 1 ((header++output)++[])) 12 []=
      state source (header++output) column [] [] := by
    funext r;fin_cases r <;> simp [joined,state,file]
  change Executes _ joined (6*(header++output).length+4)
    (Function.update (Function.update joined 1 ((header++output)++[])) 12 []) at c
  rw [cStore,List.length_append] at c
  convert a.sequence (b.sequence c) using 1
  omega
theorem extract_executes (rows : List (List Rat)) (values : List Rat) (column : Nat)
    (selected : List.Forall₂ (fun row value => row[column]?=some value) rows values)
    (limit : Nat) (bounded : ∀ row∈rows,(Encoding.rationalRow.encode row).length ≤ limit) :
    ∃ time ≤ 10*rows.length.bits.length+7+1+
        (rows.length*(100*(limit+column+2)+2)+1+1+
          (8*(Encoding.sequence (Encoding.framed Encoding.rational) values).length+
            12*(Encoding.natural.encode rows.length).length+11)),
      Executes extract (state (Encoding.rationalMatrix.encode rows) [] column (List.replicate rows.length true) []) time
        (state [] (Encoding.rationalRow.encode values) column [] []) := by
  have a := readHeader_executes rows column
  obtain ⟨loopTime,loopBound,b⟩ := loop_executes rows values column selected limit bounded [] []
    (Encoding.natural.encode rows.length)
  simp only [List.append_nil] at b
  have c := finish_executes [] (Encoding.sequence (Encoding.framed Encoding.rational) values)
    (Encoding.natural.encode rows.length) column
  have final : Encoding.natural.encode rows.length++Encoding.sequence (Encoding.framed Encoding.rational) values=
      Encoding.rationalRow.encode values := by
    rw [selected.length_eq]
    rfl
  rw [final] at c
  exact ⟨_,by omega,a.sequence (b.sequence c)⟩
end Counting.StackMachine.GaussianRhs
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RationalArithmetic.Addition
open Routine
def file (a b c d sa sc left right denominator numerator sign common : List Bool) : Fin 22 → List Bool :=
  ![a,b,c,d,sa,sc,left,right,denominator,numerator,sign,common,[],[],[],[],[],[],[],[],[],[]]
def leftRoles : Fin 13 ↪ Fin 22 := ⟨![0,3,6,12,13,14,15,16,17,18,19,20,21],by decide⟩
def rightRoles : Fin 13 ↪ Fin 22 := ⟨![2,1,7,12,13,14,15,16,17,18,19,20,21],by decide⟩
def denominatorRoles : Fin 13 ↪ Fin 22 := ⟨![1,3,8,12,13,14,15,16,17,18,19,20,21],by decide⟩
abbrev leftRoutine : Routine 20 := relocate NaturalCall.multiplicationRoutine leftRoles
abbrev rightRoutine : Routine 20 := relocate NaturalCall.multiplicationRoutine rightRoles
abbrev denominatorRoutine : Routine 20 := relocate NaturalCall.multiplicationRoutine denominatorRoles
abbrev products : Routine 20 := sequence leftRoutine (sequence rightRoutine denominatorRoutine)
theorem left_executes (a b c d sa sc : List Bool) :
    ∃ time ≤ 82000*(a.length+d.length+1)^3,
      Executes leftRoutine (file a b c d sa sc [] [] [] [] [] []) time
        (file a b c d sa sc (Encoding.value a*Encoding.value d).bits [] [] [] [] []) := by
  obtain ⟨time,bounded,ran⟩ := NaturalCall.multiplication_executes a d
  have restricted : (file a b c d sa sc [] [] [] [] [] []) ∘ leftRoles = NaturalCall.file a d [] [] [] [] [] := by
    funext r; fin_cases r <;> rfl
  have called := NaturalCall.callAt_executes NaturalCall.multiplicationRoutine leftRoles
    (file a b c d sa sc [] [] [] [] [] []) a d _ time restricted ran
  have result : Function.update (file a b c d sa sc [] [] [] [] [] []) (leftRoles 2)
      (Encoding.value a*Encoding.value d).bits = file a b c d sa sc (Encoding.value a*Encoding.value d).bits [] [] [] [] [] := by
    funext r; fin_cases r <;> rfl
  rw [result] at called
  exact ⟨time,bounded,called⟩
theorem right_executes (a b c d sa sc left : List Bool) :
    ∃ time ≤ 82000*(c.length+b.length+1)^3,
      Executes rightRoutine (file a b c d sa sc left [] [] [] [] []) time
        (file a b c d sa sc left (Encoding.value c*Encoding.value b).bits [] [] [] []) := by
  obtain ⟨time,bounded,ran⟩ := NaturalCall.multiplication_executes c b
  have restricted : (file a b c d sa sc left [] [] [] [] []) ∘ rightRoles = NaturalCall.file c b [] [] [] [] [] := by
    funext r; fin_cases r <;> rfl
  have called := NaturalCall.callAt_executes NaturalCall.multiplicationRoutine rightRoles
    (file a b c d sa sc left [] [] [] [] []) c b _ time restricted ran
  have result : Function.update (file a b c d sa sc left [] [] [] [] []) (rightRoles 2)
      (Encoding.value c*Encoding.value b).bits = file a b c d sa sc left (Encoding.value c*Encoding.value b).bits [] [] [] [] := by
    funext r; fin_cases r <;> rfl
  rw [result] at called
  exact ⟨time,bounded,called⟩
theorem denominator_executes (a b c d sa sc left right : List Bool) :
    ∃ time ≤ 82000*(b.length+d.length+1)^3,
      Executes denominatorRoutine (file a b c d sa sc left right [] [] [] []) time
        (file a b c d sa sc left right (Encoding.value b*Encoding.value d).bits [] [] []) := by
  obtain ⟨time,bounded,ran⟩ := NaturalCall.multiplication_executes b d
  have restricted : (file a b c d sa sc left right [] [] [] []) ∘ denominatorRoles = NaturalCall.file b d [] [] [] [] [] := by
    funext r; fin_cases r <;> rfl
  have called := NaturalCall.callAt_executes NaturalCall.multiplicationRoutine denominatorRoles
    (file a b c d sa sc left right [] [] [] []) b d _ time restricted ran
  have result : Function.update (file a b c d sa sc left right [] [] [] []) (denominatorRoles 2)
      (Encoding.value b*Encoding.value d).bits = file a b c d sa sc left right (Encoding.value b*Encoding.value d).bits [] [] [] := by
    funext r; fin_cases r <;> rfl
  rw [result] at called
  exact ⟨time,bounded,called⟩
theorem products_executes (a b c d sa sc : List Bool) :
    ∃ time ≤ 250000*(a.length+b.length+c.length+d.length+1)^3,
      Executes products (file a b c d sa sc [] [] [] [] [] []) time
        (file a b c d sa sc (Encoding.value a*Encoding.value d).bits
          (Encoding.value c*Encoding.value b).bits (Encoding.value b*Encoding.value d).bits [] [] []) := by
  obtain ⟨leftTime,leftBound,leftRan⟩ := left_executes a b c d sa sc
  obtain ⟨rightTime,rightBound,rightRan⟩ := right_executes a b c d sa sc (Encoding.value a*Encoding.value d).bits
  obtain ⟨denTime,denBound,denRan⟩ := denominator_executes a b c d sa sc
    (Encoding.value a*Encoding.value d).bits (Encoding.value c*Encoding.value b).bits
  refine ⟨_,?_,leftRan.sequence (rightRan.sequence denRan)⟩
  have p := Nat.pow_le_pow_left (show a.length+d.length+1 ≤ a.length+b.length+c.length+d.length+1 by omega) 3
  have q := Nat.pow_le_pow_left (show c.length+b.length+1 ≤ a.length+b.length+c.length+d.length+1 by omega) 3
  have r := Nat.pow_le_pow_left (show b.length+d.length+1 ≤ a.length+b.length+c.length+d.length+1 by omega) 3
  have positive := Nat.one_le_pow' 3 (a.length+b.length+c.length+d.length)
  omega
end Counting.StackMachine.RationalArithmetic.Addition
end


