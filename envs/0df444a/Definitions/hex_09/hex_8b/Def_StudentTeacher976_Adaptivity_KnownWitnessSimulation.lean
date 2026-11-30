-- Prove2me | Definitions.hex_09.hex_8b.Def_StudentTeacher976_Adaptivity_KnownWitnessSimulation
-- name    : StudentTeacher976_Adaptivity_KnownWitnessSimulation
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T11:41:59.122587+00:00
-- url     : https://prove2.me/theorems/098b92d5-6788-41f4-83e3-c08a53e91e8a
-- title:
--   Known-witness teacher and bounded witness recognizer
-- statement:
--   Fix a witness presentation $W$, an ordered input tuple $X$, a distinguished word $x\in X$, a tuple student $f$, a query count $q$, and a dictionary $d$ assigning a proposed witness to each stored word. These definitions describe the partial-teacher simulation used by Algorithm1.
--
--   The dictionary teacher examines the normalized current batch. It chooses the first coordinate whose input is different from $x$ and is not witnessed by any candidate in that batch. Its reply places the dictionary value at that coordinate and exact-width zero strings at the others. If no such coordinate exists, it returns no reply. No validity condition on dictionary values is built into this definition.
--
--   The witness recognizer has parameters consisting of a remaining budget $b$, a current round $t$ and a list $Z$ of prior structured replies. It outputs true exactly when its bounded simulation encounters a normalized candidate containing a valid $W$-witness at the distinguished coordinate. Otherwise it follows the dictionary teacher for another round, stopping with false if the budget is exhausted or the teacher has no reply.
--
--   In symbols, writing $\operatorname{Rec}_W(f,q,X,x,d;b,t,Z)$ for the recognizer,
--
--   $$
--   \operatorname{Rec}_W(f,q,X,x,d;0,t,Z)=\mathrm{false}.
--   $$
--
--   For a positive budget it first checks the current candidates, then either accepts or performs the described teacher step with one fewer permitted check. Replies are replicated into all $q$ parallel-query slots when supplied to the student.
--
--   This is a semantic interface for the source's known-witness simulation. Correctness, input promises and machine complexity are separate theorem obligations; no language-hardness assumption, successful run or teacher-honesty assertion is hidden in the definitions.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 pp20–21: fixed teacher and Algorithm1, especially line2 simulation with the stored witnesses and line3 checking a generated witness. Exact extracted operational interface from the locally verified source proof; no correctness theorem included.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdviceSemantic
 noncomputable def knownTeacher {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (X : List Word) (x : Word) (wit : Word → Word) (batch : List (List Word)) : Option TupleReply := by
   classical
   exact ((List.range X.length).find? fun j => decide
     (X.getD j [] ≠ x ∧ ¬ ∃ Y ∈ batch, ValidWitness W (X.getD j []) (Y.getD j []))).map fun j =>
       (j,(List.range X.length).map fun h =>
         if h=j then wit (X.getD j []) else List.replicate (W.length.eval (X.getD h []).length) false)


end StudentTeacher976.Adaptivity.AdviceSemantic
namespace StudentTeacher976.Adaptivity.AdviceRecognizer
 def HasWitness {i : ℕ} {L : Language} (W : WitnessPresentation i L) (X : List Word)
     (x : Word) (G : List (List Word)) : Prop :=
   ∃ Y ∈ G, ValidWitness W x (Y.getD (X.idxOf x) [])
 noncomputable def recognizes {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (f : TupleStudent) (q : ℕ) (X : List Word) (x : Word) (wit : Word → Word) : ℕ → ℕ → List TupleReply → Bool := by
   classical
   exact fun budget => match budget with
   | 0 => fun _ _ => false
   | b+1 => fun t Z =>
       let G := normalize W f X t (Z.map fun z => List.replicate q z)
       if HasWitness W X x G then true
       else match AdviceSemantic.knownTeacher W X x wit G with
       | none => false
       | some z => recognizes W f q X x wit b (t+1) (Z++[z])


end StudentTeacher976.Adaptivity.AdviceRecognizer


