-- Prove2me | Definitions.hex_c7.hex_36.Def_ADDN_A06_009
-- name    : ADDN_A06_009
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:06:37.074051+00:00
-- url     : https://prove2.me/theorems/c736a885-ec7a-5ca3-9356-0f979f60546e
-- title:
--   ADDN library part A06_009
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackAnchorMatrixLeaderComplete`, `Counting.StackAnchorMatrixComplete`, `Counting.StackAnchorMatrixBounds`, `Counting.StackAnchorLeaderBounds`, `Counting.StackAnchorMatrixPolynomial`, `Counting.StackGaussianNormalColumns`, `Counting.StackGaussianPivotHeader`, `Counting.StackGaussianNormalInput`, `Counting.StackAnchorMatrix`, `Counting.StackGaussianNormalColumnLoop`, `Counting.StackGaussianNormalFinishRow`, `Counting.StackGaussianNormalRow`, `Counting.StackGaussianNormalRows`, `Counting.StackGaussianNormalOutput` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A05_007`, `Definitions.Def_ADDN_A05_008`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_fa.hex_53.Def_ADDN_A05_007
import Definitions.hex_4c.hex_79.Def_ADDN_A05_008

section
namespace Counting.StackMachine.AnchorMatrix
open Routine
set_option backward.isDefEq.respectTransparency false
abbrev leaderComplete : Routine 48 := sequence leaderPrepare (sequence measureWidth emit)
def leaderBudget (nodes : List Executable.Node) (anchor leaders : Nat)
    (tail query suffix : List Bool) : Nat :=
  AnchorLeaderRow.rowBudget nodes leaders anchor (Encoding.sequence Encoding.node nodes++suffix).length+
    tail.length+query.length+5*(Encoding.sequence Encoding.node nodes++suffix).length+5*leaders.size+5*nodes.length+
    suffix.length+15+1+
    (2000*((Encoding.rationalRow.encode (AnchorCoefficient.leaderRow nodes anchor leaders)).length+1)^3+1+
      (9*(Encoding.rationalRow.encode (AnchorCoefficient.leaderRow nodes anchor leaders)).length+10))
theorem leaderComplete_executes (nodes : List Executable.Node) (anchor leaders : Nat)
    (tail query suffix previous matrix rows : List Bool) :
    ∃ time ≤ leaderBudget nodes anchor leaders tail query suffix,
      Executes leaderComplete
        (bank (AnchorRow.file tail query anchor.bits [] [] [] [] [] [])
          (Encoding.sequence Encoding.node nodes++suffix) previous [] (List.replicate nodes.length true) matrix rows [] leaders.bits)
        time
        (Function.update
          (bank (AnchorRow.file [] [] anchor.bits [] [] [] [] [] [])
            (Encoding.sequence Encoding.node nodes++suffix) previous [] (List.replicate nodes.length true)
            ((Encoding.frame (Encoding.rationalRow.encode (AnchorCoefficient.leaderRow nodes anchor leaders))).reverse++matrix)
            (true::rows) [] leaders.bits)
          42 (List.replicate (AnchorCoefficient.selectedNodes nodes anchor).length true)) := by
  obtain ⟨rowTime,rowBound,a⟩ := leaderPrepare_executes nodes anchor leaders tail query suffix previous matrix rows
  let result := Encoding.rationalRow.encode (AnchorCoefficient.leaderRow nodes anchor leaders)
  let prepared := bank (AnchorRow.file [] [] anchor.bits result [] [] [] [] [])
    (Encoding.sequence Encoding.node nodes++suffix) previous [] (List.replicate nodes.length true) matrix rows [] leaders.bits
  let coefficients := (AnchorCoefficient.selectedNodes nodes anchor).map (fun node=>if node.leader then (1:Rat) else 0)
  obtain ⟨widthTime,widthBound,b⟩ := measureWidth_executes prepared coefficients (leaders:Rat) rfl rfl rfl rfl
    (by intro i member;fin_cases i <;> simp_all [prepared,bank,AnchorRow.file,widthRoles])
  let measured := Function.update prepared 42 (List.replicate coefficients.length true)
  change Executes _ prepared widthTime measured at b
  have c := emit_executes measured rfl rfl
  have cs : Function.update (Function.update (Function.update measured 22 []) 46
      ((Encoding.frame (measured 22)).reverse++measured 46)) 47 (true::measured 47)=
      Function.update
        (bank (AnchorRow.file [] [] anchor.bits [] [] [] [] [] [])
          (Encoding.sequence Encoding.node nodes++suffix) previous [] (List.replicate nodes.length true)
          ((Encoding.frame result).reverse++matrix) (true::rows) [] leaders.bits)
        42 (List.replicate (AnchorCoefficient.selectedNodes nodes anchor).length true) := by
    funext r;fin_cases r <;> simp [measured,prepared,bank,AnchorRow.file,coefficients]
  rw [cs] at c
  change Executes _ measured (9*result.length+10) _ at c
  have composed := a.sequence (b.sequence c)
  refine ⟨_,?_,composed⟩
  change widthTime ≤ 2000*(result.length+1)^3 at widthBound
  unfold leaderBudget
  dsimp only [result] at widthBound ⊢
  omega
end Counting.StackMachine.AnchorMatrix
end
section
namespace Counting.StackMachine.AnchorMatrix
open Routine
set_option backward.isDefEq.respectTransparency false
def producedRows (nodes : List Executable.Node) (anchor previous leaders : Nat) : List (List Rat) :=
  generatedRows nodes anchor previous 0 nodes++[AnchorCoefficient.leaderRow nodes anchor leaders]
abbrev buildRows : Routine 48 := sequence loop (sequence leaderComplete finish)
def buildBudget (nodes : List Executable.Node) (anchor previous leaders : Nat) (suffix : List Bool) : Nat :=
  let rows := producedRows nodes anchor previous leaders
  loopBudget nodes anchor previous suffix 0 nodes+1+
    (leaderBudget nodes anchor leaders suffix nodes.length.bits suffix+1+
      (4*rows.length*(rows.length+1)+17*rows.length+
        2*(Encoding.sequence (Encoding.framed Encoding.rationalRow) rows).length+20))
theorem buildRows_executes (nodes : List Executable.Node) (anchor previous leaders : Nat) (suffix : List Bool) :
    ∃ time ≤ buildBudget nodes anchor previous leaders suffix,
      Executes buildRows
        (bank (AnchorRow.file (Encoding.sequence Encoding.node nodes++suffix) [] anchor.bits [] [] [] [] [] [])
          (Encoding.sequence Encoding.node nodes++suffix) previous.bits [] (List.replicate nodes.length true)
          [] [] (List.replicate nodes.length true) leaders.bits) time
        (Function.update
          (bank (AnchorRow.file [] [] anchor.bits (Encoding.rationalMatrix.encode (producedRows nodes anchor previous leaders))
              [] [] [] [] [])
            (Encoding.sequence Encoding.node nodes++suffix) previous.bits [] (List.replicate nodes.length true)
            [] [] [] leaders.bits)
          42 (List.replicate (AnchorCoefficient.selectedNodes nodes anchor).length true)) := by
  obtain ⟨loopTime,loopBound,a⟩ := loop_executes nodes nodes 0 anchor previous suffix [] [] leaders.bits
  simp only [Nat.zero_add,List.append_nil] at a
  let flowRows := generatedRows nodes anchor previous 0 nodes
  let matrix := (Encoding.sequence (Encoding.framed Encoding.rationalRow) flowRows).reverse
  obtain ⟨leaderTime,leaderBound,b⟩ := leaderComplete_executes nodes anchor leaders suffix nodes.length.bits suffix
    previous.bits matrix (List.replicate flowRows.length true)
  let rows := producedRows nodes anchor previous leaders
  let finished := Function.update
    (bank (AnchorRow.file [] [] anchor.bits [] [] [] [] [] [])
      (Encoding.sequence Encoding.node nodes++suffix) previous.bits [] (List.replicate nodes.length true)
      (Encoding.sequence (Encoding.framed Encoding.rationalRow) rows).reverse
      (List.replicate rows.length true) [] leaders.bits)
    42 (List.replicate (AnchorCoefficient.selectedNodes nodes anchor).length true)
  have appended : Encoding.sequence (Encoding.framed Encoding.rationalRow) rows=
      Encoding.sequence (Encoding.framed Encoding.rationalRow) flowRows++
        Encoding.frame (Encoding.rationalRow.encode (AnchorCoefficient.leaderRow nodes anchor leaders)) := by
    change Encoding.sequence (Encoding.framed Encoding.rationalRow)
      (flowRows++[AnchorCoefficient.leaderRow nodes anchor leaders])=_
    induction flowRows with
    | nil => simp [Encoding.sequence,Encoding.framed]
    | cons row rest ih => simp only [List.cons_append,Encoding.sequence,ih,List.append_assoc]
  have bs : Function.update
      (bank (AnchorRow.file [] [] anchor.bits [] [] [] [] [] [])
        (Encoding.sequence Encoding.node nodes++suffix) previous.bits [] (List.replicate nodes.length true)
        ((Encoding.frame (Encoding.rationalRow.encode (AnchorCoefficient.leaderRow nodes anchor leaders))).reverse++matrix)
        (true::List.replicate flowRows.length true) [] leaders.bits)
      42 (List.replicate (AnchorCoefficient.selectedNodes nodes anchor).length true)=finished := by
    have count : rows.length=flowRows.length+1 := by simp [rows,producedRows,flowRows]
    simp only [finished,appended,List.reverse_append,count,List.replicate_succ,matrix]
  rw [bs] at b
  obtain ⟨finishTime,finishBound,c⟩ := finish_executes finished rows rfl rfl rfl rfl
    (by simp [finished,bank])
  have cs : Function.update (Function.update (Function.update finished 47 []) 46 []) 22
      (Encoding.rationalMatrix.encode rows)=
      Function.update
        (bank (AnchorRow.file [] [] anchor.bits (Encoding.rationalMatrix.encode rows) [] [] [] [] [])
          (Encoding.sequence Encoding.node nodes++suffix) previous.bits [] (List.replicate nodes.length true)
          [] [] [] leaders.bits)
        42 (List.replicate (AnchorCoefficient.selectedNodes nodes anchor).length true) := by
    funext r;fin_cases r <;> simp [finished,bank,AnchorRow.file]
  rw [cs] at c
  have composed := a.sequence (b.sequence c)
  refine ⟨_,?_,composed⟩
  dsimp only [buildBudget]
  dsimp only [rows] at finishBound
  omega
theorem producedRows_vista (vista : Executable.Vista) (anchor leaders : Nat) :
    producedRows vista.nodes.toList anchor (anchor-1) leaders=AnchorCoefficient.matrix vista anchor leaders := by
  unfold producedRows AnchorCoefficient.matrix
  rw [generatedRows_all]
end Counting.StackMachine.AnchorMatrix
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AnchorMatrix
theorem flowRow_length (nodes : List Executable.Node) (query anchor limit : Nat)
    (inputBound : (Encoding.sequence Encoding.node nodes).length ≤ limit) :
    (Encoding.rationalRow.encode (AnchorCoefficient.flowRow nodes anchor query)).length ≤ 5000*(limit+1)^2 := by
  have count := (AnchorRow.nodes_length nodes).trans inputBound
  have selected := AnchorRow.values_length nodes query anchor
  have stream := AnchorRow.stream_length nodes query anchor limit inputBound
  have width : (AnchorRow.values nodes query anchor).length+1 ≤ limit+1 := by omega
  have bitCount : ((AnchorRow.values nodes query anchor).length+1).size ≤
      (AnchorRow.values nodes query anchor).length+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  change (Encoding.natural.encode (AnchorRow.values nodes query anchor++[0]).length++
    Encoding.sequence (Encoding.framed Encoding.rational) (AnchorRow.values nodes query anchor++[0])).length ≤ _
  rw [List.length_append,Encoding.natural_length,List.length_append,List.length_singleton]
  have streamBound := stream.trans (Nat.mul_le_mul_right _ width)
  nlinarith
theorem stepBudget_polynomial (nodes : List Executable.Node) (node : Executable.Node)
    (query anchor previous limit : Nat) (tail suffix : List Bool)
    (tableBound : (Encoding.sequence Encoding.node nodes++suffix).length ≤ limit)
    (inputBound : (Encoding.node.encode node++tail).length ≤ limit) (queryBound : query ≤ limit) :
    stepBudget nodes node query anchor previous tail suffix ≤
      8000000*(limit+anchor.size+previous.size+1)^4 := by
  have table : (Encoding.sequence Encoding.node nodes).length ≤ limit := by
    simp only [List.length_append] at tableBound;omega
  have count := (AnchorRow.nodes_length nodes).trans table
  have word := AnchorCoefficient.coefficient_word_length node query
  have result := flowRow_length nodes query anchor limit table
  have rowCost := AnchorRow.rowBudget_polynomial nodes query anchor
    (Encoding.sequence Encoding.node nodes++suffix).length (by simp only [List.length_append];omega)
  have queryBits : query.size ≤ limit := (Nat.size_le.mpr Nat.lt_two_pow_self).trans queryBound
  have level : node.level.size ≤ (Encoding.node.encode node).length := by
    rw [Encoding.node_length];unfold Encoding.nodeBits;omega
  let size := limit+anchor.size+previous.size+1
  have one : 1 ≤ size := by dsimp only [size];omega
  have limitSize : limit+1 ≤ size := by dsimp only [size];omega
  have base : (Encoding.node.encode node++tail).length+query.size+1 ≤ 2*size := by dsimp only [size];omega
  have rowBase : (Encoding.sequence Encoding.node nodes++suffix).length+query.size+anchor.size+1 ≤ 2*size := by
    dsimp only [size];omega
  have rowRaised : AnchorRow.rowBudget nodes query anchor (Encoding.sequence Encoding.node nodes++suffix).length ≤
      4800000*size^4 := by
    have bound := rowCost.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rowBase 4))
    nlinarith only [bound]
  have readRaised : 100000*((Encoding.node.encode node++tail).length+query.size+1)^3 ≤ 800000*size^3 := by
    have bound := Nat.mul_le_mul_left 100000 (Nat.pow_le_pow_left base 3)
    nlinarith only [bound]
  have resultRaised : (Encoding.rationalRow.encode (AnchorCoefficient.flowRow nodes anchor query)).length ≤ 5000*size^2 :=
    result.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left limitSize 2))
  have linear : size ≤ size^4 := Nat.le_self_pow (by decide) _
  have square : size^2 ≤ size^4 := Nat.pow_le_pow_right one (by decide)
  have cubic : size^3 ≤ size^4 := Nat.pow_le_pow_right one (by decide)
  have wordBound : (AnchorRow.word node query).length ≤ 2000*size := by
    change (AnchorRow.word node query).length ≤ 2000*((Encoding.node.encode node).length+1) at word
    exact word.trans (by simp only [List.length_append] at inputBound;dsimp only [size];omega)
  have tailBound : tail.length ≤ size := by simp only [List.length_append] at inputBound;dsimp only [size];omega
  have suffixBound : suffix.length ≤ size := by simp only [List.length_append] at tableBound;dsimp only [size];omega
  have levelBound : node.level.size ≤ size := by simp only [List.length_append] at inputBound;dsimp only [size];omega
  have previousBound : previous.size ≤ size := by dsimp only [size];omega
  have querySize : query.size ≤ size := by dsimp only [size];omega
  have tableSize : (Encoding.sequence Encoding.node nodes++suffix).length ≤ size := by dsimp only [size];omega
  have countSize : nodes.length ≤ size := by dsimp only [size];omega
  unfold stepBudget flowBudget
  change _ ≤ 8000000*size^4
  omega
theorem loopBudget_uniform (nodes remaining : List Executable.Node) (start anchor previous limit : Nat)
    (suffix : List Bool)
    (tableBound : (Encoding.sequence Encoding.node nodes++suffix).length ≤ limit)
    (remainingBound : (Encoding.sequence Encoding.node remaining++suffix).length ≤ limit)
    (indexBound : start+remaining.length ≤ limit) :
    loopBudget nodes anchor previous suffix start remaining ≤
      remaining.length*(8000000*(limit+anchor.size+previous.size+1)^4+2)+1 := by
  induction remaining generalizing start with
  | nil => simp [loopBudget]
  | cons node rest ih =>
    have step := stepBudget_polynomial nodes node start anchor previous limit
      (Encoding.sequence Encoding.node rest++suffix) suffix tableBound
      (by simpa only [Encoding.sequence,List.append_assoc] using remainingBound) (by simp only [List.length_cons] at indexBound;omega)
    have nextBound : (Encoding.sequence Encoding.node rest++suffix).length ≤ limit := by
      simp only [Encoding.sequence,List.length_append] at remainingBound ⊢;omega
    have nextIndex : start+1+rest.length ≤ limit := by simp only [List.length_cons] at indexBound;omega
    have tail := ih (start+1) nextBound nextIndex
    simp only [loopBudget,List.length_cons]
    nlinarith only [step,tail]
theorem loopBudget_polynomial (nodes : List Executable.Node) (anchor previous limit : Nat) (suffix : List Bool)
    (tableBound : (Encoding.sequence Encoding.node nodes++suffix).length ≤ limit) :
    loopBudget nodes anchor previous suffix 0 nodes ≤ 9000000*(limit+anchor.size+previous.size+1)^5 := by
  have count : nodes.length ≤ limit := by
    have bounded := AnchorRow.nodes_length nodes
    simp only [List.length_append] at tableBound;omega
  have bounded := loopBudget_uniform nodes nodes 0 anchor previous limit suffix tableBound tableBound (by omega)
  let size := limit+anchor.size+previous.size+1
  have countSize : nodes.length ≤ size := by dsimp only [size];omega
  have one : 1 ≤ size := by dsimp only [size];omega
  have raised := bounded.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ countSize) 1)
  have linear : size ≤ size^5 := Nat.le_self_pow (by decide) _
  change _ ≤ 9000000*size^5
  change loopBudget nodes anchor previous suffix 0 nodes ≤ size*(8000000*size^4+2)+1 at raised
  nlinarith only [raised,linear,one]
end Counting.StackMachine.AnchorMatrix
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AnchorLeaderRow
theorem values_length (nodes : List Executable.Node) (leaders anchor : Nat) :
    (values nodes leaders anchor).length ≤ nodes.length := by
  simpa only [values,List.length_map,AnchorCoefficient.selectedNodes] using
    List.length_filter_le (fun node=>node.level==anchor) nodes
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
theorem stream_length (nodes : List Executable.Node) (leaders anchor : Nat) :
    (Encoding.sequence (Encoding.framed Encoding.rational) (values nodes leaders anchor++[(leaders:Rat)])).length ≤
      ((values nodes leaders anchor).length+1)*(4*leaders.size+15) := by
  have bounded : ∀ value∈values nodes leaders anchor++[(leaders:Rat)],
      ((Encoding.framed Encoding.rational).encode value).length ≤ 4*leaders.size+15 := by
    intro value member
    rw [Encoding.framed_length]
    rcases List.mem_append.mp member with member|last
    · obtain ⟨node,_,rfl⟩ := List.mem_map.mp member
      have bound := word_length node leaders
      change (Encoding.rational.encode (AnchorLeader.value node)).length ≤ 7 at bound
      omega
    · have equal : value=(leaders:Rat) := List.mem_singleton.mp last
      subst value
      rw [RationalArithmetic.rational_nat_encode]
      simp only [List.length_cons,List.length_append,Encoding.natural_length]
      norm_num
      omega
  simpa only [List.length_append,List.length_singleton] using
    sequence_length_bound (Encoding.framed Encoding.rational) (values nodes leaders anchor++[(leaders:Rat)]) _ bounded
theorem rowBudget_polynomial (nodes : List Executable.Node) (leaders anchor limit : Nat)
    (inputBound : (Encoding.sequence Encoding.node nodes).length ≤ limit) :
    rowBudget nodes leaders anchor limit ≤ 300000*(limit+leaders.size+anchor.size+1)^4 := by
  have count := (AnchorRow.nodes_length nodes).trans inputBound
  have selected := values_length nodes leaders anchor
  have stream := stream_length nodes leaders anchor
  let size := limit+leaders.size+anchor.size+1
  have positive : 1 ≤ size := by dsimp only [size];omega
  have countSize : nodes.length ≤ size := by dsimp only [size];omega
  have selectedSize : (values nodes leaders anchor).length+1 ≤ size := by dsimp only [size];omega
  have leaderSize : leaders.size ≤ size := by dsimp only [size];omega
  have streamBound : (Encoding.sequence (Encoding.framed Encoding.rational) (values nodes leaders anchor++[(leaders:Rat)])).length ≤
      size*(4*size+15) := stream.trans (Nat.mul_le_mul selectedSize (by omega))
  have mainBound : nodes.length*(200000*size^3+2) ≤ size*(200000*size^3+2) :=
    Nat.mul_le_mul_right _ countSize
  have squareBound : ((values nodes leaders anchor).length+1)*((values nodes leaders anchor).length+2) ≤ size*(size+1) :=
    Nat.mul_le_mul selectedSize (by omega)
  have linear : size ≤ size^4 := Nat.le_self_pow (by decide) _
  have square : size^2 ≤ size^4 := Nat.pow_le_pow_right positive (by decide)
  change rowBudget nodes leaders anchor limit ≤ 300000*size^4
  unfold rowBudget
  change nodes.length*(200000*size^3+2)+1+1+(23*leaders.size+69+1+(4*((values nodes leaders anchor).length+1)*
    ((values nodes leaders anchor).length+2)+17*((values nodes leaders anchor).length+1)+
    2*(Encoding.sequence (Encoding.framed Encoding.rational) (values nodes leaders anchor++[(leaders:Rat)])).length+20)) ≤ _
  nlinarith only [mainBound,squareBound,streamBound,linear,square,selectedSize,positive,leaderSize]
theorem row_length (nodes : List Executable.Node) (leaders anchor limit : Nat)
    (inputBound : (Encoding.sequence Encoding.node nodes).length ≤ limit) :
    (Encoding.rationalRow.encode (AnchorCoefficient.leaderRow nodes anchor leaders)).length ≤
      30*(limit+leaders.size+1)^2 := by
  have count := (AnchorRow.nodes_length nodes).trans inputBound
  have selected := values_length nodes leaders anchor
  have stream := stream_length nodes leaders anchor
  have bits : ((values nodes leaders anchor).length+1).size ≤
      (values nodes leaders anchor).length+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  change (Encoding.natural.encode (values nodes leaders anchor++[(leaders:Rat)]).length++
    Encoding.sequence (Encoding.framed Encoding.rational) (values nodes leaders anchor++[(leaders:Rat)])).length ≤ _
  rw [List.length_append,Encoding.natural_length,List.length_append,List.length_singleton]
  let size := limit+leaders.size+1
  have positive : 1 ≤ size := by dsimp only [size];omega
  have width : (values nodes leaders anchor).length+1 ≤ size := by dsimp only [size];omega
  have leaderSize : leaders.size ≤ size := by dsimp only [size];omega
  have streamBound := stream.trans (Nat.mul_le_mul width (show 4*leaders.size+15 ≤ 4*size+15 by omega))
  change _ ≤ 30*size^2
  nlinarith only [streamBound,bits,width,positive]
end Counting.StackMachine.AnchorLeaderRow
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AnchorMatrix
set_option maxHeartbeats 2000000
theorem generatedRows_length (nodes remaining : List Executable.Node) (anchor previous start : Nat) :
    (generatedRows nodes anchor previous start remaining).length ≤ remaining.length := by
  induction remaining generalizing start with
  | nil => simp [generatedRows]
  | cons node rest ih =>
    have bound:=ih (start+1)
    simp only [generatedRows]
    split
    · simpa only [List.length_cons] using Nat.add_le_add_right bound 1
    · exact bound.trans (by simp)
theorem generatedRows_member (nodes remaining : List Executable.Node) (anchor previous start : Nat)
    (row : List Rat) (member : row∈generatedRows nodes anchor previous start remaining) :
    ∃ query,row=AnchorCoefficient.flowRow nodes anchor query := by
  induction remaining generalizing start with
  | nil => simp [generatedRows] at member
  | cons node rest ih =>
    simp only [generatedRows] at member
    split at member
    · rcases List.mem_cons.mp member with equal|inside
      · exact ⟨start,equal⟩
      · exact ih (start+1) inside
    · exact ih (start+1) member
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
theorem producedRows_length (nodes : List Executable.Node) (anchor previous leaders : Nat) :
    (producedRows nodes anchor previous leaders).length ≤ nodes.length+1 := by
  have bound := generatedRows_length nodes nodes anchor previous 0
  simpa only [producedRows,List.length_append,List.length_singleton] using Nat.add_le_add_right bound 1
theorem matrix_stream_length (nodes : List Executable.Node) (anchor previous leaders limit : Nat)
    (inputBound : (Encoding.sequence Encoding.node nodes).length ≤ limit) :
    (Encoding.sequence (Encoding.framed Encoding.rationalRow) (producedRows nodes anchor previous leaders)).length ≤
      10001*(limit+leaders.size+1)^3 := by
  let size := limit+leaders.size+1
  have one : 1 ≤ size := by dsimp only [size];omega
  have count := (AnchorRow.nodes_length nodes).trans inputBound
  have rows := producedRows_length nodes anchor previous leaders
  have countSize : (producedRows nodes anchor previous leaders).length ≤ size := by dsimp only [size];omega
  have limitSize : limit+1 ≤ size := by dsimp only [size];omega
  have bounded : ∀ row∈producedRows nodes anchor previous leaders,
      ((Encoding.framed Encoding.rationalRow).encode row).length ≤ 10000*size^2+1 := by
    intro row member
    rw [Encoding.framed_length]
    rcases List.mem_append.mp member with flow|last
    · obtain ⟨query,rfl⟩ := generatedRows_member nodes nodes anchor previous 0 row flow
      have bound := (flowRow_length nodes query anchor limit inputBound).trans
        (Nat.mul_le_mul_left 5000 (Nat.pow_le_pow_left limitSize 2))
      omega
    · have equal := List.mem_singleton.mp last
      subst row
      have bound := AnchorLeaderRow.row_length nodes leaders anchor limit inputBound
      change _ ≤ 30*size^2 at bound
      omega
  have stream := sequence_length_bound (Encoding.framed Encoding.rationalRow)
    (producedRows nodes anchor previous leaders) _ bounded
  have raised := stream.trans (Nat.mul_le_mul_right _ countSize)
  have linear : size ≤ size^3 := Nat.le_self_pow (by decide) _
  change _ ≤ 10001*size^3
  nlinarith only [raised,linear]
theorem matrix_length (nodes : List Executable.Node) (anchor previous leaders limit : Nat)
    (inputBound : (Encoding.sequence Encoding.node nodes).length ≤ limit) :
    (Encoding.rationalMatrix.encode (producedRows nodes anchor previous leaders)).length ≤
      10004*(limit+leaders.size+1)^3 := by
  have stream := matrix_stream_length nodes anchor previous leaders limit inputBound
  have count := (AnchorRow.nodes_length nodes).trans inputBound
  have rows := producedRows_length nodes anchor previous leaders
  have bits : (producedRows nodes anchor previous leaders).length.size ≤
      (producedRows nodes anchor previous leaders).length := Nat.size_le.mpr Nat.lt_two_pow_self
  let size := limit+leaders.size+1
  have one : 1 ≤ size := by dsimp only [size];omega
  have rowBound : (producedRows nodes anchor previous leaders).length ≤ size := by dsimp only [size];omega
  have linear : size ≤ size^3 := Nat.le_self_pow (by decide) _
  change (Encoding.natural.encode (producedRows nodes anchor previous leaders).length++
    Encoding.sequence (Encoding.framed Encoding.rationalRow) (producedRows nodes anchor previous leaders)).length ≤ _
  rw [List.length_append,Encoding.natural_length]
  change _ ≤ 10004*size^3
  change _ ≤ 10001*size^3 at stream
  omega
theorem leaderBudget_polynomial (nodes : List Executable.Node) (anchor previous leaders limit : Nat)
    (suffix : List Bool) (tableBound : (Encoding.sequence Encoding.node nodes++suffix).length ≤ limit) :
    leaderBudget nodes anchor leaders suffix nodes.length.bits suffix ≤
      61000000*(limit+anchor.size+previous.size+leaders.size+1)^6 := by
  have table : (Encoding.sequence Encoding.node nodes).length ≤ limit := by
    simp only [List.length_append] at tableBound;omega
  have count := (AnchorRow.nodes_length nodes).trans table
  have countBits : nodes.length.size ≤ nodes.length := Nat.size_le.mpr Nat.lt_two_pow_self
  have suffixBound : suffix.length ≤ limit := by simp only [List.length_append] at tableBound;omega
  have rowCost := AnchorLeaderRow.rowBudget_polynomial nodes leaders anchor
    (Encoding.sequence Encoding.node nodes++suffix).length (by simp only [List.length_append];omega)
  have rowLength := AnchorLeaderRow.row_length nodes leaders anchor limit table
  let size := limit+anchor.size+previous.size+leaders.size+1
  have one : 1 ≤ size := by dsimp only [size];omega
  have base : (Encoding.sequence Encoding.node nodes++suffix).length+leaders.size+anchor.size+1 ≤ size := by
    dsimp only [size];omega
  have lengthBase : limit+leaders.size+1 ≤ size := by dsimp only [size];omega
  have raisedCost := rowCost.trans (Nat.mul_le_mul_left 300000 (Nat.pow_le_pow_left base 4))
  have raisedLength := rowLength.trans (Nat.mul_le_mul_left 30 (Nat.pow_le_pow_left lengthBase 2))
  have squared : 1 ≤ size^2 := Nat.one_le_pow _ _ one
  have headerBase : (Encoding.rationalRow.encode (AnchorCoefficient.leaderRow nodes anchor leaders)).length+1 ≤ 31*size^2 := by omega
  have headerBound := Nat.mul_le_mul_left 2000 (Nat.pow_le_pow_left headerBase 3)
  have headerRaised : 2000*((Encoding.rationalRow.encode (AnchorCoefficient.leaderRow nodes anchor leaders)).length+1)^3 ≤
      59582000*size^6 := by nlinarith only [headerBound]
  have linear : size ≤ size^6 := Nat.le_self_pow (by decide) _
  have square : size^2 ≤ size^6 := Nat.pow_le_pow_right one (by decide)
  have fourth : size^4 ≤ size^6 := Nat.pow_le_pow_right one (by decide)
  have labels : limit+leaders.size ≤ size := by dsimp only [size];omega
  unfold leaderBudget
  rw [Encoding.bits_length]
  change _ ≤ 61000000*size^6
  omega
theorem buildBudget_polynomial (nodes : List Executable.Node) (anchor previous leaders limit : Nat)
    (suffix : List Bool) (tableBound : (Encoding.sequence Encoding.node nodes++suffix).length ≤ limit) :
    buildBudget nodes anchor previous leaders suffix ≤
      100000000*(limit+anchor.size+previous.size+leaders.size+1)^6 := by
  have table : (Encoding.sequence Encoding.node nodes).length ≤ limit := by
    simp only [List.length_append] at tableBound;omega
  have count := (AnchorRow.nodes_length nodes).trans table
  have rows := producedRows_length nodes anchor previous leaders
  have stream := matrix_stream_length nodes anchor previous leaders limit table
  have outer := loopBudget_polynomial nodes anchor previous limit suffix tableBound
  have leader := leaderBudget_polynomial nodes anchor previous leaders limit suffix tableBound
  let size := limit+anchor.size+previous.size+leaders.size+1
  have one : 1 ≤ size := by dsimp only [size];omega
  have base : limit+anchor.size+previous.size+1 ≤ size := by dsimp only [size];omega
  have streamBase : limit+leaders.size+1 ≤ size := by dsimp only [size];omega
  have outerRaised := outer.trans (Nat.mul_le_mul_left 9000000 (Nat.pow_le_pow_left base 5))
  have streamRaised := stream.trans (Nat.mul_le_mul_left 10001 (Nat.pow_le_pow_left streamBase 3))
  have rowBound : (producedRows nodes anchor previous leaders).length ≤ size := by dsimp only [size];omega
  have squareBound := Nat.mul_le_mul rowBound (Nat.add_le_add_right rowBound 1)
  have linear : size ≤ size^6 := Nat.le_self_pow (by decide) _
  have square : size^2 ≤ size^6 := Nat.pow_le_pow_right one (by decide)
  have cubic : size^3 ≤ size^6 := Nat.pow_le_pow_right one (by decide)
  have fifth : size^5 ≤ size^6 := Nat.pow_le_pow_right one (by decide)
  unfold buildBudget
  change _ ≤ 100000000*size^6
  change _ ≤ 61000000*size^6 at leader
  nlinarith only [outerRaised,streamRaised,rowBound,squareBound,linear,square,cubic,fifth,one,leader]
end Counting.StackMachine.AnchorMatrix
end
section
namespace Counting.StackMachine.GaussianNormal
open Routine GaussianNormalMatrix
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
def outerBank (workspace : Fin 44 → List Bool) (width columns rows rowRev matrixRev rowHeader matrixHeader : List Bool) :
    Fin 53 → List Bool :=
  fun r => if small : r.val<44 then workspace ⟨r.val,small⟩
    else if r=44 then width else if r=45 then columns else if r=46 then rows
    else if r=47 then rowRev else if r=48 then matrixRev else if r=49 then rowHeader
    else if r=50 then matrixHeader else []
def entryRoles : Fin 44 ↪ Fin 53 := ⟨fun r => ⟨r.val,by omega⟩,
  by intro a b equal;apply Fin.ext;exact congrArg (fun r : Fin 53 => r.val) equal⟩
def state (width : Nat) (equations : List Executable.Equation) (first second : Nat)
    (columns rows rowRev matrixRev result : List Bool) : Fin 53 → List Bool :=
  outerBank (ready (Encoding.rationalMatrix.encode (equationMatrix width equations))
    (List.replicate equations.length true) (List.replicate (first+1) true) (List.replicate (second+1) true) [] [] result)
    (List.replicate width true) columns rows rowRev matrixRev
    (Encoding.natural.encode (width+1)) (Encoding.natural.encode width)
def cell (width : Nat) (equations : List Executable.Equation) (first second : Nat) : Rat :=
  dot (column (equationMatrix width equations) first) (column (equationMatrix width equations) second)
abbrev localEntry : Routine 51 := relocate entry entryRoles
abbrev columnBody : Routine 51 := sequence localEntry (sequence emitScalar (pushBit 39 true))
abbrev columnLoop : Routine 51 := forEach 45 columnBody
def columnBudget (size width : Nat) : Nat := 200000000000000*(size+2*width+3)^4+100*(size+1)
theorem localEntry_executes (width : Nat) (equations : List Executable.Equation) (first second : Nat)
    (firstBound : first<width) (secondBound : second<width+1) (columns rows rowRev matrixRev : List Bool) :
    ∃ time ≤ 200000000000000*((Encoding.rationalMatrix.encode (equationMatrix width equations)).length+first+second+3)^4,
      Executes localEntry (state width equations first second columns rows rowRev matrixRev []) time
        (state width equations first second columns rows rowRev matrixRev
          (Encoding.rational.encode (cell width equations first second))) := by
  obtain ⟨time,bounded,ran⟩ := entry_executes (equationMatrix width equations)
    (column (equationMatrix width equations) first) (column (equationMatrix width equations) second) first second
    (equationMatrix_column_selected width equations ⟨first,by omega⟩)
    (equationMatrix_column_selected width equations ⟨second,secondBound⟩)
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame entry entryRoles _ _ _ _ time _ _ _ ran
  · funext r;fin_cases r <;> simp [state,outerBank,entryRoles]
  · intro r;fin_cases r <;> simp [state,outerBank,entryRoles,cell,dot]
  · intro r outside
    have large : 44≤ r.val := by
      by_contra bad
      exact outside ⟨r.val,by omega⟩ (Fin.ext rfl)
    simp [state,outerBank,show ¬r.val<44 by omega]
theorem cell_length_bound (width : Nat) (equations : List Executable.Equation) (first second : Nat)
    (firstBound : first<width+1) (secondBound : second<width+1) :
    (Encoding.rational.encode (cell width equations first second)).length ≤
      8*(Encoding.rationalMatrix.encode (equationMatrix width equations)).length+7 := by
  let left := column (equationMatrix width equations) first
  let right := column (equationMatrix width equations) second
  have equal : left.length=right.length := by simp [left,right]
  have paired : (left.zip right).map (fun pair => pair.1*pair.2)=List.zipWith (·*·) left right := by
    rw [List.map_zip_eq_zipWith]
    rfl
  have result := RowDot.result_length_le_rows (left.zip right)
  simp only [List.map_fst_zip equal.le,List.map_snd_zip equal.ge,paired] at result
  have leftSize := MatrixColumn.column_length_le (equationMatrix width equations) left first
    (equationMatrix_column_selected width equations ⟨first,firstBound⟩)
  have rightSize := MatrixColumn.column_length_le (equationMatrix width equations) right second
    (equationMatrix_column_selected width equations ⟨second,secondBound⟩)
  change (Encoding.rational.encode (cell width equations first second)).length ≤ _ at result
  omega
theorem columnBody_executes (width : Nat) (equations : List Executable.Equation) (first second : Nat)
    (firstBound : first<width) (secondBound : second<width+1) (columns rows rowRev matrixRev : List Bool) :
    ∃ time ≤ columnBudget (Encoding.rationalMatrix.encode (equationMatrix width equations)).length width,
      Executes columnBody (state width equations first second columns rows rowRev matrixRev []) time
        (state width equations first (second+1) columns rows
          ((Encoding.frame (Encoding.rational.encode (cell width equations first second))).reverse++rowRev) matrixRev []) := by
  let value := Encoding.rational.encode (cell width equations first second)
  let initial := state width equations first second columns rows rowRev matrixRev value
  let emitted := state width equations first second columns rows ((Encoding.frame value).reverse++rowRev) matrixRev []
  obtain ⟨entryTime,entryBound,a⟩ := localEntry_executes width equations first second firstBound secondBound columns rows rowRev matrixRev
  have b := emitScalar_executes initial rfl rfl
  have bStore : Function.update (Function.update initial 42 []) 47 ((Encoding.frame (initial 42)).reverse++initial 47)=emitted := by
    funext r;fin_cases r <;> simp [initial,emitted,state,outerBank,ready,bank]
  rw [bStore] at b
  change Executes _ initial (9*value.length+8) emitted at b
  have c := pushBit_executes (39 : Fin 53) true emitted
  have cStore : Function.update emitted 39 (true::emitted 39)=
      state width equations first (second+1) columns rows ((Encoding.frame value).reverse++rowRev) matrixRev [] := by
    funext r;fin_cases r <;> simp [emitted,state,outerBank,ready,bank,List.replicate_succ]
  rw [cStore] at c
  refine ⟨_,?_,a.sequence (b.sequence c)⟩
  have resultBound := cell_length_bound width equations first second (by omega) secondBound
  have power := Nat.pow_le_pow_left (show (Encoding.rationalMatrix.encode (equationMatrix width equations)).length+first+second+3 ≤
    (Encoding.rationalMatrix.encode (equationMatrix width equations)).length+2*width+3 by omega) 4
  dsimp only [columnBudget,value]
  omega
end Counting.StackMachine.GaussianNormal
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.GaussianPivot
open Routine EncodingPrograms
abbrev seed (matrix pivot counter : List Bool) : Fin 31 → List Bool :=
  file matrix pivot [] [] [] [] [] [] counter []
def headerRoles : FullListWorkspace 14 := ⟨![3,4,5,6,29,7,8,9,10,11,12,13,14,15,16,17,18],by decide⟩
abbrev copyMatrix : Routine 29 := ofProgram (ListPrograms.copyProgram 28 0 3 5)
abbrev parseHeader : Routine 29 := readListHeader 14 headerRoles
abbrev readCount : Routine 29 := sequence copyMatrix (sequence (pushBit 4 true)
  (sequence parseHeader (sequence (clear 3) (clear 4))))
theorem readCount_executes (rows : List (List Rat)) (pivot : List Bool) :
    ∃ time ≤ 1900*((Encoding.rationalMatrix.encode rows).length+1)^3,
      Executes readCount (seed (Encoding.rationalMatrix.encode rows) pivot []) time
        (seed (Encoding.rationalMatrix.encode rows) pivot (List.replicate rows.length true)) := by
  let matrix := Encoding.rationalMatrix.encode rows
  let suffix := Encoding.sequence (Encoding.framed Encoding.rationalRow) rows
  let initial := seed matrix pivot []
  let copied := file matrix pivot [] matrix [] [] [] [] [] []
  let ready := file matrix pivot [] matrix [true] [] [] [] [] []
  let parsed := file matrix pivot [] suffix [true] [] [] [] (List.replicate rows.length true) []
  let erased := file matrix pivot [] [] [true] [] [] [] (List.replicate rows.length true) []
  have copy := copy_executes 28 (0 : Fin 31) 3 5 (by decide) (by decide) (by decide) initial rfl
  have copyResult : Function.update initial 3 (initial 0++initial 3)=copied := by
    funext r;fin_cases r <;> simp [initial,copied,file]
  change Executes _ initial (5*matrix.length+2) (Function.update initial 3 (initial 0++initial 3)) at copy
  rw [copyResult] at copy
  have status := pushBit_executes (4 : Fin 31) true copied
  have statusResult : Function.update copied 4 (true::copied 4)=ready := by
    funext r;fin_cases r <;> simp [copied,ready,file]
  rw [statusResult] at status
  have empty (i : Fin 17) (member : i∈({2,3,4,5,8,11,12,13,14,15,16}:Finset (Fin 17))) : ready (headerRoles i)=[] := by
    fin_cases i <;> simp_all [ready,headerRoles,file]
  obtain ⟨headerTime,headerBound,header⟩ := readListHeader_canonical 14 headerRoles ready true [] rfl empty
    (Encoding.framed Encoding.rationalRow) (by intro row;simp [Encoding.framed_length]) rows [] (by simp [ready,headerRoles,file,matrix,Encoding.rationalMatrix])
  have headerResult : Function.update (Function.update ready (headerRoles 0) (suffix++[]))
      (headerRoles 4) (List.replicate rows.length true)=parsed := by
    funext r;fin_cases r <;> simp [ready,parsed,headerRoles,file]
  rw [headerResult] at header
  have eraseSuffix := clear_executes (3 : Fin 31) parsed
  have eraseResult : Function.update parsed 3 []=erased := by
    funext r;fin_cases r <;> simp [parsed,erased,file]
  rw [eraseResult] at eraseSuffix
  have eraseStatus := clear_executes (4 : Fin 31) erased
  have final : Function.update erased 4 []=seed matrix pivot (List.replicate rows.length true) := by
    funext r;fin_cases r <;> simp [erased,file]
  rw [final] at eraseStatus
  change Executes _ parsed (suffix.length+1) erased at eraseSuffix
  change Executes _ erased 2 (seed matrix pivot (List.replicate rows.length true)) at eraseStatus
  refine ⟨5*matrix.length+2+1+(1+1+(headerTime+1+(suffix.length+1+1+2))),?_,
    copy.sequence (status.sequence (header.sequence (eraseSuffix.sequence eraseStatus)))⟩
  have suffixBound : suffix.length ≤ matrix.length := by
    change suffix.length≤(Encoding.frame rows.length.bits++suffix).length
    simp
  change headerTime≤1820*(matrix.length+1)^3 at headerBound
  have linear := Nat.le_self_pow (by decide : 3≠0) (matrix.length+1)
  change _ ≤1900*(matrix.length+1)^3
  omega
end Counting.StackMachine.GaussianPivot
end
section
namespace Counting.StackMachine.GaussianNormal
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
def inputWord (width : Nat) (matrix : List (List Rat)) : List Bool :=
  Encoding.frame (List.replicate width true)++Encoding.rationalMatrix.encode matrix
def inputBank (input matrix width count first second rows rowHeader matrixHeader : List Bool) : Fin 53 → List Bool :=
  fun r => if r=0 then input else if r=36 then matrix else if r=37 then count
    else if r=38 then first else if r=39 then second else if r=44 then width else if r=46 then rows
    else if r=49 then rowHeader else if r=50 then matrixHeader else []
def countRoles : Fin 31 ↪ Fin 53 :=
  ⟨![36,38,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,37,30],by decide⟩
abbrev parseInput : Routine 51 := sequence (move 50 0 36 52) (ofProgram (unframeProgram 50 36 44 52))
abbrev readCount : Routine 51 := relocate GaussianPivot.readCount countRoles
abbrev seedIndices : Routine 51 := sequence (ofProgram (ListPrograms.copyProgram 50 44 46 52))
  (sequence (pushBit 38 true) (pushBit 39 true))
abbrev prepareInput : Routine 51 := sequence parseInput (sequence readCount (sequence seedIndices emitHeaders))
theorem parseInput_executes (width : Nat) (matrix : List (List Rat)) :
    Executes parseInput (inputBank (inputWord width matrix) [] [] [] [] [] [] [] [])
      (6*(inputWord width matrix).length+5*width+7)
      (inputBank [] (Encoding.rationalMatrix.encode matrix) (List.replicate width true) [] [] [] [] [] []) := by
  let initial := inputBank (inputWord width matrix) [] [] [] [] [] [] [] []
  let moved := inputBank [] (inputWord width matrix) [] [] [] [] [] [] []
  have a := move_executes 50 (0 : Fin 53) 36 52 (by decide) (by decide) (by decide) initial rfl
  have aStore : Function.update (Function.update initial 36 (inputWord width matrix++[])) 0 []=moved := by
    funext r;fin_cases r <;> simp [initial,moved,inputBank]
  change Executes _ initial (6*(inputWord width matrix).length+4)
    (Function.update (Function.update initial 36 (inputWord width matrix++[])) 0 []) at a
  rw [aStore] at a
  have b := unframe_canonical_executes 50 (36 : Fin 53) 44 52 (by decide) (by decide) (by decide) moved
    (List.replicate width true) (Encoding.rationalMatrix.encode matrix) rfl rfl
  have bStore : Function.update (Function.update moved 36 (Encoding.rationalMatrix.encode matrix)) 44 (List.replicate width true++[])=
      inputBank [] (Encoding.rationalMatrix.encode matrix) (List.replicate width true) [] [] [] [] [] [] := by
    funext r;fin_cases r <;> simp [moved,inputBank]
  change Executes _ moved (5*(List.replicate width true).length+2)
    (Function.update (Function.update moved 36 (Encoding.rationalMatrix.encode matrix)) 44 (List.replicate width true++[])) at b
  rw [bStore] at b
  simp only [List.length_replicate] at b
  convert a.sequence b using 1
  omega
theorem readCount_executes (width : List Bool) (matrix : List (List Rat)) :
    ∃ time ≤ 1900*((Encoding.rationalMatrix.encode matrix).length+1)^3,
      Executes readCount (inputBank [] (Encoding.rationalMatrix.encode matrix) width [] [] [] [] [] []) time
        (inputBank [] (Encoding.rationalMatrix.encode matrix) width (List.replicate matrix.length true) [] [] [] [] []) := by
  obtain ⟨time,bounded,ran⟩ := GaussianPivot.readCount_executes matrix []
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame GaussianPivot.readCount countRoles _ _ _ _ time _ _ _ ran
  · funext r;fin_cases r <;> simp [inputBank,countRoles,GaussianPivot.file]
  · intro r;fin_cases r <;> simp [inputBank,countRoles,GaussianPivot.file]
  · intro r outside
    by_cases same : r=37
    · subst r;exact False.elim (outside 29 rfl)
    · simp [inputBank,same]
theorem seedIndices_executes (matrix width count : List Bool) :
    Executes seedIndices (inputBank [] matrix width count [] [] [] [] []) (5*width.length+6)
      (inputBank [] matrix width count [true] [true] width [] []) := by
  let initial := inputBank [] matrix width count [] [] [] [] []
  let copied := inputBank [] matrix width count [] [] width [] []
  let first := inputBank [] matrix width count [true] [] width [] []
  have a := copy_executes 50 (44 : Fin 53) 46 52 (by decide) (by decide) (by decide) initial rfl
  have aStore : Function.update initial 46 (width++[])=copied := by
    funext r;fin_cases r <;> simp [initial,copied,inputBank]
  change Executes _ initial (5*width.length+2) (Function.update initial 46 (width++[])) at a
  rw [aStore] at a
  have b := pushBit_executes (38 : Fin 53) true copied
  have bStore : Function.update copied 38 (true::copied 38)=first := by
    funext r;fin_cases r <;> simp [copied,first,inputBank]
  rw [bStore] at b
  have c := pushBit_executes (39 : Fin 53) true first
  have cStore : Function.update first 39 (true::first 39)=inputBank [] matrix width count [true] [true] width [] [] := by
    funext r;fin_cases r <;> simp [first,inputBank]
  rw [cStore] at c
  convert a.sequence (b.sequence c) using 1
theorem prepareInput_executes (width : Nat) (equations : List Executable.Equation) :
    ∃ time ≤ 2200*((Encoding.rationalMatrix.encode (GaussianNormalMatrix.equationMatrix width equations)).length+2*width+3)^3,
      Executes prepareInput
        (inputBank (inputWord width (GaussianNormalMatrix.equationMatrix width equations)) [] [] [] [] [] [] [] []) time
        (state width equations 0 0 [] (List.replicate width true) [] [] []) := by
  let matrix := GaussianNormalMatrix.equationMatrix width equations
  let code := Encoding.rationalMatrix.encode matrix
  let unary := List.replicate width true
  let count := List.replicate matrix.length true
  let seeded := inputBank [] code unary count [true] [true] unary [] []
  have a := parseInput_executes width matrix
  obtain ⟨countTime,countBound,b⟩ := readCount_executes unary matrix
  have c := seedIndices_executes code unary count
  obtain ⟨headerTime,headerBound,d⟩ := emitHeaders_executes seeded rfl rfl rfl rfl rfl
  have final : Function.update (Function.update seeded 50 (Encoding.natural.encode (seeded 44).length))
      49 (Encoding.natural.encode ((seeded 44).length+1))=state width equations 0 0 [] unary [] [] [] := by
    funext r;fin_cases r <;> simp [seeded,inputBank,unary,count,matrix,code,state,outerBank,ready,bank]
  rw [final] at d
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence d))⟩
  let size := code.length+2*width+3
  have inputLength : (inputWord width matrix).length=2*width+1+code.length := by
    simp [inputWord,Encoding.frame_length,code]
  change countTime ≤ 1900*(code.length+1)^3 at countBound
  change headerTime ≤ 50*(unary.length+2)^2 at headerBound
  simp only [unary,List.length_replicate] at headerBound ⊢
  have firstPower := Nat.pow_le_pow_left (show code.length+1≤ size by omega) 3
  have secondPower := Nat.pow_le_pow_left (show width+2≤ size by omega) 2
  have squares : size^2≤ size^3 := Nat.pow_le_pow_right (by omega) (by decide : 2≤3)
  have linear : size≤ size^3 := Nat.le_self_pow (by decide : 3≠0) size
  have positive : 1≤ size^3 := Nat.one_le_pow 3 size (by omega)
  change _ ≤ 2200*size^3
  rw [inputLength]
  omega
end Counting.StackMachine.GaussianNormal
end
section
namespace Counting.StackMachine.AnchorMatrix
set_option maxHeartbeats 2000000
open Routine
set_option backward.isDefEq.respectTransparency false
abbrev complete : Routine 48 := sequence prepareInput (sequence buildRows emitInput)
def outputWord (anchor leaders : Nat) (vista : Executable.Vista) : List Bool :=
  GaussianNormal.inputWord (Executable.levelNodes vista anchor).length
    (GaussianNormalMatrix.equationMatrix (Executable.levelNodes vista anchor).length (Executable.anchorRows vista anchor leaders))
theorem outputWord_eq (anchor leaders : Nat) (vista : Executable.Vista) :
    outputWord anchor leaders vista=
      Encoding.frame (List.replicate (AnchorCoefficient.selectedNodes vista.nodes.toList anchor).length true)++
        Encoding.rationalMatrix.encode (producedRows vista.nodes.toList anchor (anchor-1) leaders) := by
  rw [producedRows_vista,AnchorCoefficient.matrix_eq_anchorRows]
  simp [outputWord,GaussianNormal.inputWord,AnchorCoefficient.selectedNodes_eq]
theorem outputWord_length (anchor leaders : Nat) (vista : Executable.Vista) :
    (outputWord anchor leaders vista).length ≤ 10007*((inputWord anchor leaders vista).length+1)^3 := by
  let nodes := vista.nodes.toList
  let limit := (Encoding.sequence Encoding.node nodes).length
  have matrixBound := matrix_length nodes anchor (anchor-1) leaders limit (by rfl)
  have count := AnchorRow.nodes_length nodes
  have width : (AnchorCoefficient.selectedNodes nodes anchor).length ≤ nodes.length := by
    simpa only [AnchorCoefficient.selectedNodes] using List.length_filter_le (fun node=>node.level==anchor) nodes
  have inputBound : limit+leaders.size+1 ≤ (inputWord anchor leaders vista).length+1 := by
    simp only [inputWord,Encoding.vista,Encoding.transport,Encoding.product,Encoding.list,
      List.length_append,Encoding.natural_length]
    dsimp only [limit,nodes]
    omega
  have raised := matrixBound.trans (Nat.mul_le_mul_left 10004 (Nat.pow_le_pow_left inputBound 3))
  have linear : (inputWord anchor leaders vista).length+1 ≤ ((inputWord anchor leaders vista).length+1)^3 :=
    Nat.le_self_pow (by decide) _
  rw [outputWord_eq,List.length_append,Encoding.frame_length,List.length_replicate]
  dsimp only [limit] at inputBound
  dsimp only [nodes] at count width raised inputBound
  omega
theorem complete_executes (anchor leaders : Nat) (vista : Executable.Vista) :
    ∃ time ≤ 7000000000*((inputWord anchor leaders vista).length+1)^6,
      Executes complete (inputFile (inputWord anchor leaders vista) [] [] [] [] [] [] []) time
        (outputFile (outputWord anchor leaders vista)) := by
  let nodes := vista.nodes.toList
  let suffix := Encoding.natural.encode vista.bottom
  let table := Encoding.sequence Encoding.node nodes++suffix
  let rows := producedRows nodes anchor (anchor-1) leaders
  let width := (AnchorCoefficient.selectedNodes nodes anchor).length
  obtain ⟨inputTime,inputBound,a⟩ := initialize_executes anchor leaders vista
  obtain ⟨buildTime,buildBound,b⟩ := buildRows_executes nodes anchor (anchor-1) leaders suffix
  simp only [nodes,Array.length_toList] at b
  have c := emitInput_executes (Encoding.rationalMatrix.encode rows) (List.replicate width true)
    anchor.bits table (anchor-1).bits (List.replicate vista.nodes.size true) leaders.bits
  have result : Encoding.frame (List.replicate width true)++Encoding.rationalMatrix.encode rows=
      outputWord anchor leaders vista := (outputWord_eq anchor leaders vista).symm
  rw [result] at c
  have composed := a.sequence (b.sequence c)
  refine ⟨_,?_,composed⟩
  let length := (inputWord anchor leaders vista).length
  have codeLength : length=2*anchor.size+1+(2*leaders.size+1)+
      (2*vista.nodes.size.size+1)+table.length := by
    simp only [length,inputWord,Encoding.vista,Encoding.transport,Encoding.product,Encoding.list,
      List.length_append,Encoding.natural_length,Array.length_toList]
    dsimp only [table,nodes,suffix]
    simp only [List.length_append,Encoding.natural_length]
    omega
  have predecessorSize : (anchor-1).size ≤ anchor.size := Nat.size_le_size (Nat.sub_le _ _)
  have nodeBound : nodes.length ≤ table.length := by
    have bound:=AnchorRow.nodes_length nodes
    simp only [table,List.length_append];omega
  have widthBound : width ≤ nodes.length := by
    simpa only [width,AnchorCoefficient.selectedNodes] using List.length_filter_le (fun node=>node.level==anchor) nodes
  have tableBound : (Encoding.sequence Encoding.node nodes).length ≤ table.length := by
    simp only [table,List.length_append];omega
  have matrixBound := matrix_length nodes anchor (anchor-1) leaders table.length tableBound
  have inputCodeBound : table.length+leaders.size+1 ≤ length+1 := by omega
  have matrixRaised := matrixBound.trans (Nat.mul_le_mul_left 10004 (Nat.pow_le_pow_left inputCodeBound 3))
  have outputLength : (outputWord anchor leaders vista).length ≤ 10007*(length+1)^3 := by
    rw [outputWord_eq]
    change (Encoding.frame (List.replicate width true)++Encoding.rationalMatrix.encode rows).length ≤ _
    rw [List.length_append,Encoding.frame_length,List.length_replicate]
    have linear : length+1 ≤ (length+1)^3 := Nat.le_self_pow (by decide) _
    change (Encoding.rationalMatrix.encode rows).length ≤ 10004*(length+1)^3 at matrixRaised
    omega
  have buildPolynomial := buildBudget_polynomial nodes anchor (anchor-1) leaders table.length suffix (by rfl)
  have sizeBound : table.length+anchor.size+(anchor-1).size+leaders.size+1 ≤ 2*(length+1) := by omega
  have buildRaised := buildBound.trans (buildPolynomial.trans
    (Nat.mul_le_mul_left 100000000 (Nat.pow_le_pow_left sizeBound 6)))
  have buildFinal : buildTime ≤ 6400000000*(length+1)^6 := by nlinarith only [buildRaised]
  have cubic : (length+1)^3 ≤ (length+1)^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have linear : length+1 ≤ (length+1)^6 := Nat.le_self_pow (by decide) _
  have positive : 1 ≤ (length+1)^6 := Nat.one_le_pow' _ _
  simp only [Encoding.bits_length,List.length_replicate]
  change inputTime ≤ 2000*(length+1)^3 at inputBound
  change _ ≤ 7000000000*(length+1)^6
  simp only [nodes,Array.length_toList] at nodeBound widthBound
  omega
theorem complete_halts (anchor leaders : Nat) (vista : Executable.Vista) :
    ∃ steps output,
      steps ≤ 7000000000*((inputWord anchor leaders vista).length+1)^6 ∧
      HaltsAt complete.program (inputWord anchor leaders vista) steps output ∧
      output.store 1=outputWord anchor leaders vista := by
  obtain ⟨steps,bounded,last,ran,halted,stored⟩ := complete_executes anchor leaders vista
  refine ⟨steps,last,bounded,⟨?_,halted⟩,?_⟩
  · have start : initial complete.program (inputWord anchor leaders vista)=
        ⟨0,inputFile (inputWord anchor leaders vista) [] [] [] [] [] [] []⟩ := by
      apply congrArg (Config.mk _)
      funext r;fin_cases r <;> simp [inputFile]
    rw [start]
    exact ran
  · rw [stored]
    simp [outputFile]
end Counting.StackMachine.AnchorMatrix
end
section
namespace Counting.StackMachine.GaussianNormal
open Routine GaussianNormalMatrix
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
def columnValues (width : Nat) (equations : List Executable.Equation) (first start count : Nat) : List Rat :=
  (List.range' start count).map (cell width equations first)
@[simp] theorem columnValues_length (width : Nat) (equations : List Executable.Equation) (first start count : Nat) :
    (columnValues width equations first start count).length=count := by simp [columnValues]
theorem columnValues_full (width : Nat) (equations : List Executable.Equation) (first : Fin width) :
    columnValues width equations first.val 0 (width+1)=
      StoredGaussian.augmentedRow (Executable.normalSystem width equations) first := by
  rw [normal_row_ofFn]
  apply List.ext_getElem (by simp)
  intro index leftBound rightBound
  simp only [columnValues,List.getElem_map,List.getElem_range',Nat.one_mul,Nat.zero_add,List.getElem_ofFn,cell]
theorem columnLoop_executes (width : Nat) (equations : List Executable.Equation) (first start count : Nat)
    (firstBound : first<width) (inside : start+count≤ width+1) (rows rowRev matrixRev : List Bool) :
    ∃ time ≤ count*(columnBudget (Encoding.rationalMatrix.encode (equationMatrix width equations)).length width+2)+1,
      Executes columnLoop (state width equations first start (List.replicate count true) rows rowRev matrixRev []) time
        (state width equations first (start+count) [] rows
          ((Encoding.sequence (Encoding.framed Encoding.rational) (columnValues width equations first start count)).reverse++rowRev)
          matrixRev []) := by
  induction count generalizing start rowRev with
  | zero =>
    have ran := repeat_empty (45 : Fin 53) columnBody (state width equations first start [] rows rowRev matrixRev []) rfl
    exact ⟨1,by simp,⟨⟨1,_⟩,ran.1,ran.2,rfl⟩⟩
  | succ count ih =>
    let tailCounter := List.replicate count true
    let initial := state width equations first start (true::tailCounter) rows rowRev matrixRev []
    let nextRev := (Encoding.frame (Encoding.rational.encode (cell width equations first start))).reverse++rowRev
    have popped : Function.update initial 45 tailCounter=
        state width equations first start tailCounter rows rowRev matrixRev [] := by
      funext r;fin_cases r <;> simp [initial,state,outerBank]
    obtain ⟨bodyTime,bodyBound,bodyFinish,bodyRun,bodyHalt,bodyStore⟩ :=
      columnBody_executes width equations first start firstBound (by omega) tailCounter rows rowRev matrixRev
    have firstRun := repeat_iteration (45 : Fin 53) columnBody initial true tailCounter rfl bodyTime bodyFinish
      (by rw [popped];exact bodyRun) bodyHalt
    obtain ⟨tailTime,tailBound,tailFinish,tailRun,tailHalt,tailStore⟩ :=
      ih (start+1) (by omega) nextRev
    refine ⟨bodyTime+2+tailTime,?_,⟨tailFinish,?_,tailHalt,?_⟩⟩
    · nlinarith
    · have combined := Machine.run_add (step columnLoop.program) (bodyTime+2) tailTime ⟨0,initial⟩
      rw [firstRun,Option.bind_some,bodyStore,tailRun] at combined
      simpa only [initial,tailCounter,List.replicate_succ] using combined
    · rw [tailStore]
      simp only [columnValues,List.range'_succ,List.map_cons,Encoding.sequence,Encoding.framed,
        List.reverse_append,List.append_assoc]
      simp only [nextRev,Nat.add_comm,Nat.add_left_comm]
end Counting.StackMachine.GaussianNormal
end
section
namespace Counting.StackMachine.GaussianNormal
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
abbrev finishRow : Routine 51 := sequence (ofProgram (ListPrograms.reverseProgram 51 47 51))
  (sequence (ofProgram (ListPrograms.copyProgram 50 49 51 52))
    (sequence (frameRoutine 50 51 42 43) (ofProgram (ListPrograms.reverseProgram 51 42 48))))
theorem finishRow_executes (store : Fin 53 → List Bool) (temporary : store 51=[])
    (scalar : store 42=[]) (scratch : store 43=[]) (transfer : store 52=[]) :
    Executes finishRow store (11*(store 47).length+14*(store 49).length+13)
      (Function.update (Function.update store 47 []) 48
        ((Encoding.frame (store 49++(store 47).reverse)).reverse++store 48)) := by
  let reversed := Function.update (Function.update store 47 []) 51 (store 47).reverse
  let joined := Function.update (Function.update store 47 []) 51 (store 49++(store 47).reverse)
  let framed := Function.update (Function.update store 47 []) 42 (Encoding.frame (store 49++(store 47).reverse))
  have a := reverse_executes 51 (47 : Fin 53) 51 (by decide) store
  have aStore : Function.update (Function.update store 47 []) 51 ((store 47).reverse++store 51)=reversed := by
    simp [reversed,temporary]
  rw [aStore] at a
  change Executes (ofProgram (ListPrograms.reverseProgram 51 47 51)) store (2*(store 47).length+1) reversed at a
  have b := copy_executes 50 (49 : Fin 53) 51 52 (by decide) (by decide) (by decide) reversed
    (by simp [reversed,transfer])
  have bStore : Function.update reversed 51 (reversed 49++reversed 51)=joined := by
    simp [reversed,joined]
  rw [bStore] at b
  change Executes _ reversed (5*(store 49).length+2) joined at b
  have c := frame_executes_updates 50 (51 : Fin 53) 42 43 (by decide) (by decide) (by decide) joined
    (by simp [joined,scratch])
  have cStore : Function.update (Function.update joined 51 []) 42 (Encoding.frame (joined 51)++joined 42)=framed := by
    funext r;fin_cases r <;> simp [joined,framed,temporary,scalar]
  rw [cStore] at c
  change Executes _ joined (5*(store 49++(store 47).reverse).length+4) framed at c
  have d := reverse_executes 51 (42 : Fin 53) 48 (by decide) framed
  have dStore : Function.update (Function.update framed 42 []) 48 ((framed 42).reverse++framed 48)=
      Function.update (Function.update store 47 []) 48
        ((Encoding.frame (store 49++(store 47).reverse)).reverse++store 48) := by
    funext r;fin_cases r <;> simp [framed,scalar]
  rw [dStore] at d
  change Executes _ framed (2*(Encoding.frame (store 49++(store 47).reverse)).length+1) _ at d
  convert a.sequence (b.sequence (c.sequence d)) using 1
  · rfl
  · simp only [Encoding.frame_length,List.length_append,List.length_reverse]
    omega
end Counting.StackMachine.GaussianNormal
end
section
namespace Counting.StackMachine.GaussianNormal
open Routine GaussianNormalMatrix
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
abbrev initializeColumns : Routine 51 := sequence (ofProgram (ListPrograms.copyProgram 50 44 45 52)) (pushBit 45 true)
abbrev resetColumn : Routine 51 := sequence (clear 39) (pushBit 39 true)
abbrev rowBody : Routine 51 := sequence initializeColumns (sequence columnLoop
  (sequence finishRow (sequence resetColumn (pushBit 38 true))))
def rowBudget (size width : Nat) : Nat :=
  (width+1)*(columnBudget size width+2)+11*(width+1)*(16*size+15)+100*(width+1)+100
theorem initializeColumns_executes (width : Nat) (equations : List Executable.Equation) (first : Nat)
    (rows matrixRev : List Bool) :
    Executes initializeColumns (state width equations first 0 [] rows [] matrixRev []) (5*width+4)
      (state width equations first 0 (List.replicate (width+1) true) rows [] matrixRev []) := by
  let initial := state width equations first 0 [] rows [] matrixRev []
  let copied := state width equations first 0 (List.replicate width true) rows [] matrixRev []
  have a := copy_executes 50 (44 : Fin 53) 45 52 (by decide) (by decide) (by decide) initial rfl
  have aStore : Function.update initial 45 (initial 44++initial 45)=copied := by
    funext r;fin_cases r <;> simp [initial,copied,state,outerBank]
  rw [aStore] at a
  change Executes _ initial (5*(List.replicate width true).length+2) copied at a
  rw [List.length_replicate] at a
  have b := pushBit_executes (45 : Fin 53) true copied
  have bStore : Function.update copied 45 (true::copied 45)=
      state width equations first 0 (List.replicate (width+1) true) rows [] matrixRev [] := by
    funext r;fin_cases r <;> simp [copied,state,outerBank,List.replicate_succ]
  rw [bStore] at b
  convert a.sequence b using 1
theorem resetColumn_executes (width : Nat) (equations : List Executable.Equation) (first second : Nat)
    (rows matrixRev : List Bool) :
    Executes resetColumn (state width equations first second [] rows [] matrixRev []) (second+4)
      (state width equations first 0 [] rows [] matrixRev []) := by
  let initial := state width equations first second [] rows [] matrixRev []
  have a := clear_executes (39 : Fin 53) initial
  let cleared := Function.update initial 39 []
  have b := pushBit_executes (39 : Fin 53) true cleared
  have final : Function.update cleared 39 (true::cleared 39)=state width equations first 0 [] rows [] matrixRev [] := by
    funext r;fin_cases r <;> simp [cleared,initial,state,outerBank,ready,bank]
  rw [final] at b
  have combined := a.sequence b
  convert combined using 1
  simp [initial,state,outerBank,ready,bank]
theorem columnValues_fields_bound (width : Nat) (equations : List Executable.Equation) (first start count : Nat)
    (firstBound : first<width+1) (inside : start+count≤ width+1) :
    (Encoding.sequence (Encoding.framed Encoding.rational) (columnValues width equations first start count)).length ≤
      count*(16*(Encoding.rationalMatrix.encode (equationMatrix width equations)).length+15) := by
  induction count generalizing start with
  | zero => simp [columnValues,Encoding.sequence]
  | succ count ih =>
    have tailBound := ih (start+1) (by omega)
    have current := cell_length_bound width equations first start firstBound (by omega)
    simp only [columnValues,List.range'_succ,List.map_cons,Encoding.sequence,List.length_append,Encoding.framed_length] at *
    nlinarith
theorem rowBody_executes (width : Nat) (equations : List Executable.Equation) (first : Fin width)
    (rows matrixRev : List Bool) :
    ∃ time ≤ rowBudget (Encoding.rationalMatrix.encode (equationMatrix width equations)).length width,
      Executes rowBody (state width equations first.val 0 [] rows [] matrixRev []) time
        (state width equations (first.val+1) 0 [] rows []
          ((Encoding.frame (Encoding.rationalRow.encode (StoredGaussian.augmentedRow (Executable.normalSystem width equations) first))).reverse++matrixRev) []) := by
  let row := StoredGaussian.augmentedRow (Executable.normalSystem width equations) first
  let fields := Encoding.sequence (Encoding.framed Encoding.rational) row
  let nextMatrix := (Encoding.frame (Encoding.rationalRow.encode row)).reverse++matrixRev
  have a := initializeColumns_executes width equations first.val rows matrixRev
  obtain ⟨loopTime,loopBound,b⟩ := columnLoop_executes width equations first.val 0 (width+1) first.isLt (by omega) rows [] matrixRev
  rw [columnValues_full width equations first] at b
  simp only [Nat.zero_add,List.append_nil] at b
  let afterLoop := state width equations first.val (width+1) [] rows fields.reverse matrixRev []
  have c := finishRow_executes afterLoop rfl rfl rfl rfl
  have rowEncoding : Encoding.natural.encode (width+1)++fields=Encoding.rationalRow.encode row := by
    have length : row.length=width+1 := by simp [row]
    change _=Encoding.natural.encode row.length++fields
    rw [length]
  have cStore : Function.update (Function.update afterLoop 47 []) 48
      ((Encoding.frame (afterLoop 49++(afterLoop 47).reverse)).reverse++afterLoop 48)=
      state width equations first.val (width+1) [] rows [] nextMatrix [] := by
    funext r;fin_cases r <;> simp [afterLoop,state,outerBank,ready,bank,nextMatrix,rowEncoding]
  rw [cStore] at c
  change Executes _ afterLoop (11*fields.reverse.length+14*(Encoding.natural.encode (width+1)).length+13) _ at c
  rw [List.length_reverse] at c
  have d := resetColumn_executes width equations first.val (width+1) rows nextMatrix
  have e := pushBit_executes (38 : Fin 53) true (state width equations first.val 0 [] rows [] nextMatrix [])
  have eStore : Function.update (state width equations first.val 0 [] rows [] nextMatrix []) 38
      (true::state width equations first.val 0 [] rows [] nextMatrix [] 38)=
      state width equations (first.val+1) 0 [] rows [] nextMatrix [] := by
    funext r;fin_cases r <;> simp [state,outerBank,ready,bank,List.replicate_succ]
  rw [eStore] at e
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence (d.sequence e)))⟩
  have fieldBound := columnValues_fields_bound width equations first.val 0 (width+1) (by omega) (by omega)
  rw [columnValues_full width equations first] at fieldBound
  have headerBound : (Encoding.natural.encode (width+1)).length ≤ 2*(width+1)+1 := by
    rw [Encoding.natural_length]
    have bits : (width+1).size≤ width+1 := Nat.size_le.mpr Nat.lt_two_pow_self
    omega
  change fields.length ≤ _ at fieldBound
  dsimp only [rowBudget]
  nlinarith
end Counting.StackMachine.GaussianNormal
end
section
namespace Counting.StackMachine.GaussianNormal
open Routine GaussianNormalMatrix
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
abbrev rowsLoop : Routine 51 := forEach 46 rowBody
def matrixRows (width : Nat) (equations : List Executable.Equation) (start count : Nat) : List (List Rat) :=
  (List.range' start count).map (fun first => columnValues width equations first 0 (width+1))
@[simp] theorem matrixRows_length (width : Nat) (equations : List Executable.Equation) (start count : Nat) :
    (matrixRows width equations start count).length=count := by simp [matrixRows]
theorem matrixRows_full (width : Nat) (equations : List Executable.Equation) :
    matrixRows width equations 0 width=StoredGaussian.augmentedMatrix (Executable.normalSystem width equations) := by
  apply List.ext_getElem (by simp)
  intro index leftBound rightBound
  have inside : index<width := by simpa using leftBound
  simp only [matrixRows,List.getElem_map,List.getElem_range',Nat.one_mul,Nat.zero_add,
    StoredGaussian.augmentedMatrix,List.getElem_ofFn]
  exact columnValues_full width equations ⟨index,inside⟩
theorem rowsLoop_executes (width : Nat) (equations : List Executable.Equation) (start count : Nat)
    (inside : start+count≤ width) (matrixRev : List Bool) :
    ∃ time ≤ count*(rowBudget (Encoding.rationalMatrix.encode (equationMatrix width equations)).length width+2)+1,
      Executes rowsLoop (state width equations start 0 [] (List.replicate count true) [] matrixRev []) time
        (state width equations (start+count) 0 [] [] []
          ((Encoding.sequence (Encoding.framed Encoding.rationalRow) (matrixRows width equations start count)).reverse++matrixRev) []) := by
  induction count generalizing start matrixRev with
  | zero =>
    have ran := repeat_empty (46 : Fin 53) rowBody (state width equations start 0 [] [] [] matrixRev []) rfl
    exact ⟨1,by simp,⟨⟨1,_⟩,ran.1,ran.2,rfl⟩⟩
  | succ count ih =>
    let first : Fin width := ⟨start,by omega⟩
    let row := StoredGaussian.augmentedRow (Executable.normalSystem width equations) first
    let tailCounter := List.replicate count true
    let initial := state width equations start 0 [] (true::tailCounter) [] matrixRev []
    let nextRev := (Encoding.frame (Encoding.rationalRow.encode row)).reverse++matrixRev
    have popped : Function.update initial 46 tailCounter=
        state width equations start 0 [] tailCounter [] matrixRev [] := by
      funext r;fin_cases r <;> simp [initial,state,outerBank]
    obtain ⟨bodyTime,bodyBound,bodyFinish,bodyRun,bodyHalt,bodyStore⟩ :=
      rowBody_executes width equations first tailCounter matrixRev
    have firstRun := repeat_iteration (46 : Fin 53) rowBody initial true tailCounter rfl bodyTime bodyFinish
      (by rw [popped];exact bodyRun) bodyHalt
    obtain ⟨tailTime,tailBound,tailFinish,tailRun,tailHalt,tailStore⟩ :=
      ih (start+1) (by omega) nextRev
    refine ⟨bodyTime+2+tailTime,?_,⟨tailFinish,?_,tailHalt,?_⟩⟩
    · nlinarith
    · have combined := Machine.run_add (step rowsLoop.program) (bodyTime+2) tailTime ⟨0,initial⟩
      rw [firstRun,Option.bind_some,bodyStore,tailRun] at combined
      simpa only [initial,tailCounter,List.replicate_succ] using combined
    · rw [tailStore]
      simp only [matrixRows,List.range'_succ,List.map_cons,Encoding.sequence,Encoding.framed,
        List.reverse_append,List.append_assoc]
      rw [columnValues_full width equations first]
      simp only [nextRev,row,Nat.add_comm,Nat.add_left_comm]
end Counting.StackMachine.GaussianNormal
end
section
namespace Counting.StackMachine.GaussianNormal
open Routine GaussianNormalMatrix
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
abbrev finishMatrix : Routine 51 := sequence (ofProgram (ListPrograms.reverseProgram 51 48 51))
  (sequence (move 50 50 51 52) (move 50 51 1 52))
abbrev generate : Routine 51 := sequence rowsLoop finishMatrix
theorem finishMatrix_executes (store : Fin 53 → List Bool) (temporary : store 51=[])
    (outputEmpty : store 1=[]) (scratch : store 52=[]) :
    Executes finishMatrix store (8*(store 48).length+12*(store 50).length+11)
      (Function.update (Function.update (Function.update store 48 []) 50 []) 1 (store 50++(store 48).reverse)) := by
  let reversed := Function.update (Function.update store 48 []) 51 (store 48).reverse
  let joined := Function.update (Function.update (Function.update store 48 []) 50 []) 51 (store 50++(store 48).reverse)
  have a := reverse_executes 51 (48 : Fin 53) 51 (by decide) store
  have aStore : Function.update (Function.update store 48 []) 51 ((store 48).reverse++store 51)=reversed := by
    simp [reversed,temporary]
  rw [aStore] at a
  have b := move_executes 50 (50 : Fin 53) 51 52 (by decide) (by decide) (by decide) reversed
    (by simp [reversed,scratch])
  have bStore : Function.update (Function.update reversed 51 (reversed 50++reversed 51)) 50 []=joined := by
    funext r;fin_cases r <;> simp [reversed,joined]
  rw [bStore] at b
  change Executes _ reversed (6*(store 50).length+4) joined at b
  have c := move_executes 50 (51 : Fin 53) 1 52 (by decide) (by decide) (by decide) joined
    (by simp [joined,scratch])
  have cStore : Function.update (Function.update joined 1 (joined 51++joined 1)) 51 []=
      Function.update (Function.update (Function.update store 48 []) 50 []) 1 (store 50++(store 48).reverse) := by
    funext r;fin_cases r <;> simp [joined,temporary,outputEmpty]
  rw [cStore] at c
  change Executes _ joined (6*(store 50++(store 48).reverse).length+4) _ at c
  convert a.sequence (b.sequence c) using 1
  · rfl
  · simp only [List.length_append,List.length_reverse]
    omega
def outputStore (width : Nat) (equations : List Executable.Equation) : Fin 53 → List Bool :=
  Function.update (Function.update (state width equations width 0 [] [] [] [] []) 50 []) 1
    (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix (Executable.normalSystem width equations)))
theorem generate_executes (width : Nat) (equations : List Executable.Equation) :
    ∃ time ≤ width*(rowBudget (Encoding.rationalMatrix.encode (equationMatrix width equations)).length width+2)+
        8*(Encoding.sequence (Encoding.framed Encoding.rationalRow)
          (StoredGaussian.augmentedMatrix (Executable.normalSystem width equations))).length+
        12*(Encoding.natural.encode width).length+13,
      Executes generate (state width equations 0 0 [] (List.replicate width true) [] [] []) time
        (outputStore width equations) := by
  let result := StoredGaussian.augmentedMatrix (Executable.normalSystem width equations)
  let stream := Encoding.sequence (Encoding.framed Encoding.rationalRow) result
  obtain ⟨loopTime,loopBound,a⟩ := rowsLoop_executes width equations 0 width (by omega) []
  rw [matrixRows_full] at a
  simp only [Nat.zero_add,List.append_nil] at a
  let afterLoop := state width equations width 0 [] [] [] stream.reverse []
  have b := finishMatrix_executes afterLoop rfl rfl rfl
  have encoded : Encoding.natural.encode width++stream=Encoding.rationalMatrix.encode result := by
    have length : result.length=width := by simp [result]
    change _=Encoding.natural.encode result.length++stream
    rw [length]
  have final : Function.update (Function.update (Function.update afterLoop 48 []) 50 []) 1
      (afterLoop 50++(afterLoop 48).reverse)=outputStore width equations := by
    funext r;fin_cases r <;> simp [afterLoop,state,outerBank,ready,bank,outputStore,encoded,result]
  rw [final] at b
  change Executes _ afterLoop (8*stream.reverse.length+12*(Encoding.natural.encode width).length+11) _ at b
  rw [List.length_reverse] at b
  refine ⟨_,?_,a.sequence b⟩
  dsimp only [stream,result]
  omega
end Counting.StackMachine.GaussianNormal
end


