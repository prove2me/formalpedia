-- Prove2me | solution 1 for MetricMSO.Compiled.evaluate_model_machine
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T09:17:07.354624+00:00
-- url     : https://prove2.me/submissions/904f787f-723a-49e6-9c48-3f593ddd760b

import Mathlib
import Definitions.hex_f1.hex_1f.Def_BinaryTreeAutomata_Optimum
import Definitions.hex_73.hex_a6.Def_BinaryTreeAutomata_WeightedMarkings
import Definitions.hex_95.hex_02.Def_MetricMSO_CompiledMachines
import Definitions.hex_da.hex_71.Def_MetricMSO_CompiledModel
import Definitions.hex_08.hex_9c.Def_OAILP_QF_BitStackAdder
import Definitions.hex_0f.hex_0f.Def_OAILP_QF_BitStackBasicProcedures
import Definitions.hex_75.hex_9e.Def_OAILP_QF_BitStackBooleans
import Definitions.hex_a6.hex_14.Def_OAILP_QF_BitStackChoice
import Definitions.hex_4d.hex_02.Def_OAILP_QF_BitStackDivision
import Definitions.hex_a4.hex_ab.Def_OAILP_QF_BitStackIntegers
import Theorems.hex_02.hex_6a.Thm_BinaryTM2_run_bitstack_procedure
import Theorems.hex_ce.hex_de.Thm_BinaryTM2_self_delimiting_arithmetic_codecs

section CourcelleCaseProcedure

-- CourcelleCaseProcedure
namespace MetricMSO.Archive
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure

def caseCode {α δ : Type} (ea : α → List Bool) (ed : δ → List Bool) : α ⊕ δ → List Bool
  | .inl a => false :: ea a
  | .inr d => true :: ed d

/-- Branch between independently encoded input types. The bit-stack proof adapts the
Apache-2.0 implementation of BitStackProgram.Procedure.chooseBit. -/
noncomputable def caseProcedure {α δ β : Type} {ea : α → List Bool} {ed : δ → List Bool}
    {eb : β → List Bool} {f : α → β} {g : δ → β}
    (p : Procedure ea eb f) (q : Procedure ed eb g) :
    Procedure (caseCode ea ed) eb (Sum.elim f g) where
  K:=(p.K ⊕ q.K) ⊕ Fin 2
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=Sum.inr 0
  output:=Sum.inr 0
  program:=.cases (Sum.inr 0) .skip
    (p.shared.program.relabel (leftPublic p.K q.K))
    (q.shared.program.relabel (rightPublic p.K q.K))
  bound:=p.shared.bound+q.shared.bound+1
  runs x:=by
    cases x with
    | inl a =>
      have hpmono:=Procedure.eval_nat_mono p.shared.bound (Nat.le_succ (ea a).length)
      obtain ⟨c,hc,hd⟩:=p.shared.runs a
      have hh:=hd.relabel (leftPublic p.K q.K) (fun _=>[])
      simp only [overlay_singleton] at hh
      have he : leftPublic p.K q.K p.shared.input=Sum.inr 0:=rfl
      rw [he] at hh
      refine ⟨c+1,?_,?_⟩
      · rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one]
        exact Nat.add_le_add_right ((hc.trans hpmono).trans (Nat.le_add_right _ _)) 1
      · have hu : Function.update (singletonStore (Sum.inr 0 : (p.K⊕q.K)⊕Fin 2)
            (false::ea a)) (Sum.inr 0) (ea a)=singletonStore (Sum.inr 0) (ea a):=by
          simp [singletonStore]
        simpa only [hu,caseCode] using Runs.cases_false (p:=Program.skip)
          (r:=q.shared.program.relabel (rightPublic p.K q.K))
          (xs:=ea a) (s:=singletonStore (Sum.inr 0) (false::ea a)) (by simp [singletonStore])
          (by rw [hu];exact hh)
    | inr a =>
      have hqmono:=Procedure.eval_nat_mono q.shared.bound (Nat.le_succ (ed a).length)
      obtain ⟨c,hc,hd⟩:=q.shared.runs a
      have hh:=hd.relabel (rightPublic p.K q.K) (fun _=>[])
      simp only [overlay_singleton] at hh
      have he : rightPublic p.K q.K q.shared.input=Sum.inr 0:=rfl
      rw [he] at hh
      refine ⟨c+1,?_,?_⟩
      · rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one]
        exact Nat.add_le_add_right ((hc.trans hqmono).trans (Nat.le_add_left _ _)) 1
      · have hu : Function.update (singletonStore (Sum.inr 0 : (p.K⊕q.K)⊕Fin 2)
            (true::ed a)) (Sum.inr 0) (ed a)=singletonStore (Sum.inr 0) (ed a):=by
          simp [singletonStore]
        simpa only [hu,caseCode] using Runs.cases_true (p:=Program.skip)
          (q:=p.shared.program.relabel (leftPublic p.K q.K))
          (xs:=ed a) (s:=singletonStore (Sum.inr 0) (true::ed a)) (by simp [singletonStore])
          (by rw [hu];exact hh)


end MetricMSO.Archive

end CourcelleCaseProcedure

section BinaryDelimitedListMachine

-- BinaryDelimitedListMachine
namespace BinaryDelimitedList
open MetricMSO.Archive OAI.ExactQuantumFactoring.BitStackProgram

abbrev Word := List Bool
variable {α β : Type}

def encode (e : α → Word) : List α → Word
  | [] => [false]
  | x::xs => true::pairBits (e x) (encode e xs)

private def decons : List α → Unit ⊕ (α × List α)
  | [] => .inl ()
  | x::xs => .inr (x,xs)

noncomputable def uncons (e : α → Word) (a : α) :
    Procedure (encode e) (prodCode e (encode e)) (fun xs => (xs.headD a,xs.tail)) := by
  let record := prodCode e (encode e)
  let nilP := Procedure.constant (fun _ : Unit => ([] : Word)) record (a,[])
  let P := (caseProcedure nilP (Procedure.identity record)).precompose (decons (α:=α))
  have enc : (fun xs => caseCode (fun _ : Unit => ([] : Word)) record (decons xs)) = encode e := by
    funext xs; cases xs <;> rfl
  have done : Procedure (fun xs => caseCode (fun _ : Unit => ([] : Word)) record (decons xs))
      record (fun xs : List α => (xs.headD a,xs.tail)) := P.congrFun (by intro xs; cases xs <;> rfl)
  rwa [enc] at done

noncomputable def cons (e : α → Word) :
    Procedure (prodCode e (encode e)) (encode e) (fun x => x.1::x.2) :=
  (Procedure.prepend (prodCode e (encode e)) [true]).result (fun _ => rfl)

private def move (f : α → β) : List α × List β → List α × List β
  | ([],acc) => ([],acc)
  | (x::xs,acc) => (xs,f x::acc)

private noncomputable def moveP (ea : α → Word) (eb : β → Word) (a : α)
    {f : α → β} (p : Procedure ea eb f) :
    Procedure (prodCode (encode ea) (encode eb)) (prodCode (encode ea) (encode eb)) (move f) := by
  let input := prodCode (encode ea) (encode eb)
  let rest := Procedure.first (encode ea) (encode eb)
  let acc := Procedure.second (encode ea) (encode eb)
  let record := (uncons ea a).comp rest
  let head := (Procedure.first ea (encode ea)).comp record
  let tail := (Procedure.second ea (encode ea)).comp record
  let next := tail.pair ((cons eb).comp ((p.comp head).pair acc))
  let bits := ((Procedure.identity (id : Word → Word)).precompose (encode ea)).comp rest
  let go := Procedure.head.comp bits
  exact (Procedure.conditional go next (Procedure.identity input)).congrFun (by
    rintro ⟨xs,acc⟩; cases xs <;> rfl)

theorem length_le (e : α → Word) (xs : List α) : xs.length ≤ (encode e xs).length := by
  induction xs with
  | nil => simp
  | cons x xs h => simp only [encode,List.length_cons,pairBits_length]; omega

theorem encode_length_le (e : α → Word) (xs : List α) (L : ℕ) (h : ∀ x∈xs, (e x).length ≤ L) :
    (encode e xs).length ≤ 1+xs.length*(2*L+2) := by
  induction xs with
  | nil => simp [encode]
  | cons x xs ih =>
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have hx := h x (by simp)
    simp only [encode,List.length_cons,pairBits_length,Nat.add_mul,one_mul]
    omega

private theorem finish (f : α → β) (xs : List α) (acc : List β) (n : ℕ) (hn : xs.length≤n) :
    ((move f)^[n] (xs,acc)).2 = (xs.map f).reverse ++ acc := by
  induction n generalizing xs acc with
  | zero =>
    have e : xs=[] := List.length_eq_zero_iff.mp (by omega)
    subst xs; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil => exact ih [] acc (by simp)
    | cons x xs =>
      change ((move f)^[n] (xs,f x::acc)).2 = _
      rw [ih _ _ (by simpa using hn)]
      simp [List.append_assoc]

private noncomputable def reverseMapP (ea : α → Word) (eb : β → Word) (a : α)
    {f : α → β} (p : Procedure ea eb f) (c : ℕ) (hc : ∀ x, (eb (f x)).length ≤ (ea x).length+c) :
    Procedure (encode ea) (encode eb) (fun xs => (xs.map f).reverse) := by
  let data := prodCode (encode ea) (encode eb)
  have growth (s : List α × List β) : (data (move f s)).length ≤ (data s).length+(2*c+1) := by
    rcases s with ⟨xs,acc⟩
    cases xs with
    | nil => simp [move]
    | cons x xs =>
      have hx := hc x
      simp only [move,data,prodCode,pairBits_length,encode,List.length_cons]
      omega
  let raw := (Procedure.identity (id : Word → Word)).precompose (encode ea)
  let start := (Procedure.identity (encode ea)).pair (Procedure.constant (encode ea) (encode eb) [])
  let result := ((moveP ea eb a p).iterateLinear _ growth).comp ((Procedure.length.comp raw).pair start)
  exact ((Procedure.second (encode ea) (encode eb)).comp result).congrFun (fun xs => by
    change ((move f)^[(encode ea xs).length] (xs,[])).2 = _
    rw [finish _ _ _ _ (length_le ea xs),List.append_nil])

noncomputable def reverse (e : α → Word) (a : α) :
    Procedure (encode e) (encode e) List.reverse :=
  (reverseMapP e e a (Procedure.identity e) 0 (by simp)).congrFun (by intro x; simp)

/-- Traverse a delimited list on bit stacks. The output for each record may exceed
its input by a fixed number of bits. Both passes, including restoring the list order,
are part of the polynomial procedure. -/
noncomputable def mapP (ea : α → Word) (eb : β → Word) (a : α) (b : β)
    {f : α → β} (p : Procedure ea eb f) (c : ℕ) (hc : ∀ x, (eb (f x)).length ≤ (ea x).length+c) :
    Procedure (encode ea) (encode eb) (List.map f) := by
  let rev := reverseMapP eb eb b (Procedure.identity eb) 0 (by simp)
  exact (rev.comp (reverseMapP ea eb a p c hc)).congrFun (by intro xs; simp [Function.comp_def])

end BinaryDelimitedList

end BinaryDelimitedListMachine

section BinaryTapeLoops

-- BinaryTapeLoops
namespace OAI.ExactQuantumFactoring.BitStackProgram.Procedure
variable {α β S : Type} {ea : α → List Bool} {es : S → List Bool} {step : S → S}

/-- Specialization of the Apache-2.0 bit-stack iterator from
`OAI/Computability/QuantumFactoring/BitStackIteration.lean`. Only configurations
reached from the supplied input need a polynomial size bound. The loop program
and its bit-step charges are identical to `Procedure.iterate`. -/
noncomputable def iterateOn (p : Procedure es es step) (start : α → ℕ × S) (q : Polynomial ℕ)
    (hgrowth : ∀ x i, i ≤ (start x).1 → (es (step^[i] (start x).2)).length ≤
      q.eval ((start x).1+(es (start x).2).length)) :
    Procedure (fun x => prodCode unaryCode es (start x)) es (fun x => step^[(start x).1] (start x).2) where
  K:=p.inplace.K ⊕ Fin 4
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=Sum.inr 0
  output:=Sum.inl p.inplace.input
  program:=.seq (unquoteMove (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3))
    (.seq (moveWord (Sum.inr 0) (Sum.inl p.inplace.input) (Sum.inr 2))
      (.loop (Sum.inr 1) (p.inplace.program.relabel Sum.inl) (p.inplace.program.relabel Sum.inl)))
  bound:=Polynomial.C 11*Polynomial.X+
    Polynomial.X*(p.inplace.bound.comp q+1)+Polynomial.C 9
  runs z:=by
    let x := start z
    let r:=p.inplace
    let s : Store (r.K ⊕ Fin 4):=singletonStore (Sum.inr 0)
      (prodCode (fun n=>List.replicate n true) es x)
    let u : Store (r.K ⊕ Fin 4):=Function.update (singletonStore (Sum.inr 0) (es x.2))
      (Sum.inr 1) (List.replicate x.1 true)
    let v : Store (r.K ⊕ Fin 4):=sumStore (singletonStore r.input (es x.2))
      (singletonStore 1 (List.replicate x.1 true))
    have hparse : Runs (unquoteMove (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3)) s u
        (7*x.1+6) := by
      have hh:=unquoteMove_runs (Sum.inr 0 : r.K ⊕ Fin 4) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (List.replicate x.1 true) (es x.2) s (by simp [s,singletonStore,prodCode,pairBits])
        (by simp [s,singletonStore]) (by simp [s,singletonStore])
      convert hh using 1
      · funext k; cases k with
        | inl k => simp [s,u,singletonStore,Function.update]
        | inr k => fin_cases k <;> simp [s,u,singletonStore,Function.update]
      · simp
    have hmove : Runs (moveWord (Sum.inr 0) (Sum.inl r.input) (Sum.inr 2)) u v
        (4*(es x.2).length+2) := by
      let emb : Fin 3 ↪ r.K ⊕ Fin 4 :=
        ⟨fun k=>if k=0 then Sum.inr 0 else if k=1 then Sum.inl r.input else Sum.inr 2,
          by intro a b; fin_cases a <;> fin_cases b <;> simp⟩
      have emb0 : emb 0=Sum.inr 0 := rfl
      have emb1 : emb 1=Sum.inl r.input := rfl
      have emb2 : emb 2=Sum.inr 2 := rfl
      have hh:=(moveWord_runs (0 : Fin 3) 1 2 (by decide) (by decide) (by decide) (es x.2)).relabel
        emb (singletonStore (Sum.inr 1) (List.replicate x.1 true))
      -- A framed move has the counter outside its three touched registers.
      have hs' : overlay emb (singletonStore (Sum.inr 1) (List.replicate x.1 true))
          (singletonStore 0 (es x.2))=u := by
        funext k
        cases k with
        | inl k =>
          by_cases hk : k=r.input
          · subst k
            have h:=overlay_at emb (singletonStore (Sum.inr 1) (List.replicate x.1 true))
              (singletonStore 0 (es x.2)) 1
            simpa [emb0,emb1,emb2,u,singletonStore] using h
          · rw [overlay_outside _ _ _ _ (by intro i; fin_cases i <;> simp [emb0,emb1,emb2,Ne.symm hk])]
            simp [u,singletonStore]
        | inr k =>
          fin_cases k
          · simpa [emb0,emb1,emb2,u,singletonStore] using overlay_at emb
              (singletonStore (Sum.inr 1) (List.replicate x.1 true)) (singletonStore 0 (es x.2)) 0
          · rw [overlay_outside _ _ _ _ (by intro i; fin_cases i <;> simp [emb0,emb1,emb2])]
            simp [u,singletonStore]
          · simpa [emb0,emb1,emb2,u,singletonStore] using overlay_at emb
              (singletonStore (Sum.inr 1) (List.replicate x.1 true)) (singletonStore 0 (es x.2)) 2
          · rw [overlay_outside _ _ _ _ (by intro i; fin_cases i <;> simp [emb0,emb1,emb2])]
            simp [u,singletonStore]
      have ht' : overlay emb (singletonStore (Sum.inr 1) (List.replicate x.1 true))
          (singletonStore 1 (es x.2))=v := by
        funext k
        cases k with
        | inl k =>
          by_cases hk : k=r.input
          · subst k
            simpa [emb0,emb1,emb2,v,singletonStore] using overlay_at emb
              (singletonStore (Sum.inr 1) (List.replicate x.1 true)) (singletonStore 1 (es x.2)) 1
          · rw [overlay_outside _ _ _ _ (by intro i; fin_cases i <;> simp [emb0,emb1,emb2,Ne.symm hk])]
            simp [v,singletonStore,hk]
        | inr k =>
          fin_cases k
          · simpa [emb0,emb1,emb2,v,singletonStore] using overlay_at emb
              (singletonStore (Sum.inr 1) (List.replicate x.1 true)) (singletonStore 1 (es x.2)) 0
          · rw [overlay_outside _ _ _ _ (by intro i; fin_cases i <;> simp [emb0,emb1,emb2])]
            simp [v,singletonStore]
          · simpa [emb0,emb1,emb2,v,singletonStore] using overlay_at emb
              (singletonStore (Sum.inr 1) (List.replicate x.1 true)) (singletonStore 1 (es x.2)) 2
          · rw [overlay_outside _ _ _ _ (by intro i; fin_cases i <;> simp [emb0,emb1,emb2])]
            simp [v,singletonStore]
      rw [hs',ht'] at hh
      simpa [moveWord,reverseMove,Program.relabel,emb0,emb1,emb2] using hh
    obtain ⟨cl,hcl,hl⟩:=iterate_loop_runs r rfl (1 : Fin 4) x.1 x.2
      (q.eval (x.1+(es x.2).length)) (hgrowth z)
      (singletonStore 1 (List.replicate x.1 true)) (by simp [singletonStore])
    have hfinal : sumStore (singletonStore r.input (es ((step^[x.1]) x.2)))
        (Function.update (singletonStore (1 : Fin 4) (List.replicate x.1 true)) 1 [])=
        singletonStore (Sum.inl r.input) (es ((step^[x.1]) x.2)) := by
      rw [sumStore_singleton_left]
      congr 1
      funext k; fin_cases k <;> simp [singletonStore,Function.update]
    rw [hfinal] at hl
    refine ⟨cl+(4*(es x.2).length+2)+(7*x.1+6),?_,
      Runs.seq hparse (Runs.seq hmove hl)⟩
    let L:=(prodCode (fun n=>List.replicate n true) es x).length
    have hx : x.1+(es x.2).length≤L:=by simp only [L,prodCode,pairBits_length,List.length_replicate]; omega
    have hm:=eval_nat_mono r.bound (eval_nat_mono q hx)
    dsimp only at hm
    have hmul:=Nat.mul_le_mul (by omega : x.1≤L) (Nat.add_le_add_right hm 1)
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      Polynomial.eval_one,Polynomial.eval_comp]
    change cl+(4*(es x.2).length+2)+(7*x.1+6)≤11*L+L*(r.bound.eval (q.eval L)+1)+9
    omega

/-- Run an initialized loop directly from its original encoding. -/
noncomputable def runLoop {n : α → ℕ} {init : α → S} (driver : Procedure ea unaryCode n)
    (initial : Procedure ea es init) (p : Procedure es es step) (q : Polynomial ℕ)
    (size : ∀ x i, i≤n x → (es (step^[i] (init x))).length ≤ q.eval (n x+(es (init x)).length)) :
    Procedure ea es (fun x => step^[n x] (init x)) := by
  let setup : Procedure ea (fun x => prodCode unaryCode es (n x,init x)) id :=
    (driver.pair initial).result (fun _ => rfl)
  exact (p.iterateOn (fun x => (n x,init x)) q size).comp setup

end OAI.ExactQuantumFactoring.BitStackProgram.Procedure

end BinaryTapeLoops

section BinaryTapeArrays

-- BinaryTapeArrays
namespace BinaryDelimitedList
open OAI.ExactQuantumFactoring.BitStackProgram
variable {A B C : Type}

private abbrev counting (ec : C → Word) (eb : B → Word) := prodCode ec (prodCode Nat.bits (encode eb))

private def fill (f : C × ℕ → B) (s : C × ℕ × List B) :=
  let j := s.2.1-1
  (s.1,j,f (s.1,j)::s.2.2)

private noncomputable def fillP (ec : C → Word) (eb : B → Word) {f : C × ℕ → B}
    (p : Procedure (prodCode ec Nat.bits) eb f) :
    Procedure (counting ec eb) (counting ec eb) (fill f) := by
  let e := counting ec eb
  let ctx := Procedure.first ec (prodCode Nat.bits (encode eb))
  let dataP := Procedure.second ec (prodCode Nat.bits (encode eb))
  let i := (Procedure.first Nat.bits (encode eb)).comp dataP
  let tail := (Procedure.second Nat.bits (encode eb)).comp dataP
  let j := Procedure.binarySub.comp (i.pair (Procedure.constant e Nat.bits 1))
  let item := p.comp (ctx.pair j)
  exact (ctx.pair (j.pair ((cons eb).comp (item.pair tail)))).congrFun (fun _ => rfl)

private theorem fill_prefix (f : C × ℕ → B) (c : C) (n i : ℕ) :
    let s := (fill f)^[i] (c,n,[])
    s.1=c ∧ s.2.1≤n ∧ s.2.2.length=i ∧ ∀ b∈s.2.2, ∃ j≤n, b=f (c,j) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    generalize (fill f)^[i] (c,n,[]) = s at *
    rcases s with ⟨ctx,j,acc⟩
    obtain ⟨rfl,hj,hi,mem⟩ := ih
    change j ≤ n at hj
    change acc.length=i at hi
    refine ⟨rfl,by dsimp [fill]; omega,by simp [fill,hi],?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨j-1,by omega,rfl⟩
    · exact mem b hb

private theorem fill_done (f : C × ℕ → B) (c : C) (n : ℕ) (acc : List B) :
    ((fill f)^[n] (c,n,acc)).2.2 = (List.range n).map (fun j => f (c,j)) ++ acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change ((fill f)^[n] (c,n,f (c,n)::acc)).2.2 = _
    rw [ih]; simp [List.range_succ,List.append_assoc]

/-- Enumerate every index below a unary bound and apply a polynomial bit procedure to
the same context and each binary index. All produced records are physically written. -/
noncomputable def tabulate (ec : C → Word) (eb : B → Word) {f : C × ℕ → B}
    (p : Procedure (prodCode ec Nat.bits) eb f) : Procedure (prodCode unaryCode ec) (encode eb)
      (fun x => (List.range x.1).map (fun i => f (x.2,i))) := by
  let e := prodCode unaryCode ec
  let n := Procedure.first unaryCode ec
  let c := Procedure.second unaryCode ec
  let start := c.pair ((Procedure.unaryToBits.comp n).pair (Procedure.constant e (encode eb) []))
  let Q : Polynomial ℕ := Polynomial.X+2+Polynomial.X*(2*(Polynomial.X+p.bound)+2)
  have size (x : ℕ × C) (i : ℕ) (hi : i≤x.1) :
      (counting ec eb ((fill f)^[i] (x.2,x.1,[]))).length ≤
        Q.eval (x.1+(counting ec eb (x.2,x.1,[])).length) := by
    let N := x.1+(counting ec eb (x.2,x.1,[])).length
    have init : N = x.1+2*(ec x.2).length+2*x.1.bits.length+3 := by
      simp [N,prodCode,pairBits_length,encode]; omega
    have Nn : x.1≤N := by omega
    obtain ⟨hc,hj,hlen,mem⟩ := fill_prefix f x.2 x.1 i
    generalize (fill f)^[i] (x.2,x.1,[]) = s at *
    rcases s with ⟨ctx,j,acc⟩
    change ctx=x.2 at hc; subst ctx
    change j≤x.1 at hj; change acc.length=i at hlen
    have jb := Nat.size_le_size hj
    have L (v : B) (hv : v∈acc) : (eb v).length ≤ N+p.bound.eval N := by
      obtain ⟨k,hk,rfl⟩ := mem v hv
      have kb := Nat.size_le_size hk
      have inp : (prodCode ec Nat.bits (x.2,k)).length≤N := by
        simp only [prodCode,pairBits_length,Nat.size_eq_bits_len] at *; omega
      exact (p.output_length_le _).trans (Nat.add_le_add inp (Procedure.eval_nat_mono _ inp))
    have all := encode_length_le eb acc _ L
    have cnt : acc.length≤N := by omega
    have tail := all.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ cnt) 1)
    change (counting ec eb (x.2,j,acc)).length ≤ Q.eval N
    simp only [counting,prodCode,pairBits_length,Q,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_X,Polynomial.eval_ofNat,Nat.size_eq_bits_len] at *
    omega
  let loop := Procedure.runLoop n start (fillP ec eb p) Q size
  let out := ((Procedure.second Nat.bits (encode eb)).comp
    (Procedure.second ec (prodCode Nat.bits (encode eb)))).comp loop
  exact out.congrFun (fun x => by
    change ((fill f)^[x.1] (x.2,x.1,[])).2.2 = _; rw [fill_done,List.append_nil])

private def skip {A : Type} (s : ℕ × List A) : ℕ × List A :=
  if s.1=0 then s else (s.1-1,s.2.tail)

private theorem skip_iter (j i : ℕ) (xs : List A) :
    skip^[i] (j,xs) = (j-i,xs.drop (min j i)) := by
  induction i generalizing j xs with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    cases j with
    | zero => simpa [skip] using ih 0 xs
    | succ j =>
      change skip^[i] (j,xs.tail) = _
      rw [ih]
      cases xs <;> simp [Nat.succ_min_succ,Nat.succ_sub_succ]

private noncomputable def skipP (e : A → Word) (a : A) :
    Procedure (prodCode Nat.bits (encode e)) (prodCode Nat.bits (encode e)) skip := by
  let enc := prodCode Nat.bits (encode e)
  let n := Procedure.first Nat.bits (encode e)
  let xs := Procedure.second Nat.bits (encode e)
  let rest := ((Procedure.second e (encode e)).comp (uncons e a)).comp xs
  let j := Procedure.binarySub.comp (n.pair (Procedure.constant enc Nat.bits 1))
  exact (Procedure.conditional (Procedure.binaryZero.comp n) (Procedure.identity enc) (j.pair rest)).congrFun
    (by intro x; simp [skip,Function.comp_def])

/-- Binary indices outside the array also terminate in polynomial time and return the default. -/
noncomputable def get (e : A → Word) (a : A) : Procedure (prodCode Nat.bits (encode e)) e
    (fun x => (x.2[x.1]?).getD a) := by
  let enc := prodCode Nat.bits (encode e)
  let xs := Procedure.second Nat.bits (encode e)
  let raw := (Procedure.identity (id : Word → Word)).precompose (encode e)
  let fuel := Procedure.length.comp (raw.comp xs)
  have grow (x : ℕ × List A) : (enc (skip x)).length ≤ (enc x).length+0 := by
    rcases x with ⟨j,xs⟩; by_cases hj : j=0
    · simp [skip,hj]
    · have sub := Nat.size_le_size (Nat.sub_le j 1)
      cases xs <;> simp [enc,skip,hj,encode,prodCode,pairBits_length,Nat.size_eq_bits_len] <;> omega
  let loop := ((skipP e a).iterateLinear 0 grow).comp (fuel.pair (Procedure.identity enc))
  let head := ((Procedure.first e (encode e)).comp (uncons e a)).comp (xs.comp loop)
  exact head.congrFun (fun ⟨j,l⟩ => by
    change (skip^[(encode e l).length] (j,l)).2.headD a = _
    rw [skip_iter]
    have len := length_le e l
    by_cases hj : j≤(encode e l).length
    · rw [min_eq_left hj]; simp [List.headD_eq_head?_getD]
    · have endAt : l.length≤(encode e l).length := len
      simp [min_eq_right (by omega : (encode e l).length≤j),List.drop_eq_nil_iff.mpr endAt,
        List.getElem?_eq_none (by omega : l.length≤j)])

end BinaryDelimitedList

end BinaryTapeArrays

section BinaryTapeGuard

-- BinaryTapeGuard
namespace OAI.ExactQuantumFactoring.BitStackProgram.Procedure
open MetricMSO.Archive
variable {A B : Type} {ea : A → List Bool} {eb : B → List Bool}

/-- Dispatch on a computed bit with access to its proven value in each branch.
The register machine prefixes that bit, inspects it, and runs the corresponding program. -/
noncomputable def guarded {c : A → Bool} {f : A → B} (test : Procedure ea boolCode c)
    (yes : Procedure (fun x : {x // c x=true} => ea x.val) eb (fun x => f x.val))
    (no : Procedure (fun x : {x // c x=false} => ea x.val) eb (fun x => f x.val)) :
    Procedure ea eb f := by
  let tag : (x : A) → {x // c x=false} ⊕ {x // c x=true} := fun x =>
    if h : c x=true then .inr ⟨x,h⟩ else .inl ⟨x,Bool.eq_false_iff.mpr h⟩
  let enc := caseCode (fun x : {x // c x=false} => ea x.val) (fun x : {x // c x=true} => ea x.val)
  let raw := (identity (id : List Bool → List Bool)).precompose ea
  let mark : Procedure ea enc tag := (cons.comp (test.pair raw)).result (fun x => by
    by_cases h : c x=true
    · simp [tag,enc,caseCode,h,Function.comp_def]
    · simp [tag,enc,caseCode,h,Bool.eq_false_iff.mpr h,Function.comp_def])
  exact ((caseProcedure no yes).comp mark).congrFun (fun x => by
    by_cases h : c x=true <;> simp [tag,h,Function.comp_def])

/-- A sum view lets a parser retain the fields specific to the branch it selected. -/
noncomputable def caseView {L R : Type} {f : A → B} (view : A → L ⊕ R) (left : L → A) (right : R → A)
    (restore : ∀ a, Sum.elim left right (view a) = a)
    (select : Procedure ea boolCode (fun a => (view a).isRight))
    (p : Procedure (ea ∘ left) eb (f ∘ left)) (q : Procedure (ea ∘ right) eb (f ∘ right)) :
    Procedure ea eb f := by
  let enc := caseCode (ea ∘ left) (ea ∘ right)
  let raw := (identity (id : List Bool → List Bool)).precompose ea
  let mark : Procedure ea enc view := (cons.comp (select.pair raw)).result (fun a => by
    have eq := restore a
    cases h : view a with
    | inl x => simp only [h,Sum.elim_inl] at eq; simp [enc,caseCode,h,Function.comp_def,eq]
    | inr x => simp only [h,Sum.elim_inr] at eq; simp [enc,caseCode,h,Function.comp_def,eq])
  exact ((caseProcedure p q).comp mark).congrFun (fun a => by
    have eq := restore a
    cases h : view a with
    | inl x => simp only [h,Sum.elim_inl] at eq; simp [h,Function.comp_def,eq]
    | inr x => simp only [h,Sum.elim_inr] at eq; simp [h,Function.comp_def,eq])


end OAI.ExactQuantumFactoring.BitStackProgram.Procedure

end BinaryTapeGuard

section BinaryTapeLengthLists

-- BinaryTapeLengthLists
namespace BinaryDelimitedList
open OAI.ExactQuantumFactoring.BitStackProgram ExponomialAssortment.FPTAS
variable {A : Type}

/-- Flat binary length followed by the concatenation of the element encodings. -/
def flat (wire : A → Word) (xs : List A) := encodeNat xs.length ++ xs.flatMap wire

private abbrev S (A : Type) := List A × Word × List A
private def data (wire : A → Word) (s : S A) := (s.1.length,s.1.flatMap wire ++ s.2.1,s.2.2)
private abbrev fields (e : A → Word) := prodCode Nat.bits (prodCode (id : Word → Word) (encode e))
private def sc (wire e : A → Word) (s : S A) := fields e (data wire s)
private def step : S A → S A
  | ([],tail,acc) => ([],tail,acc)
  | (a::xs,tail,acc) => (xs,tail,a::acc)
private def nilState (x : Word × List A) : S A := ([],x)
private def consState (x : A × S A) : S A := (x.1::x.2.1,x.2.2)
private def view : S A → (Word × List A) ⊕ (A × S A)
  | ([],t) => .inl t
  | (a::xs,t) => .inr (a,xs,t)

private noncomputable def readStep (wire e : A → Word)
    (read : Procedure (fun x : A × Word => wire x.1 ++ x.2) (prodCode e (id : Word → Word)) id) :
    Procedure (sc wire e) (sc wire e) step := by
  let d := (Procedure.identity (fields e)).precompose (data wire)
  let n := (Procedure.first Nat.bits (prodCode (id : Word → Word) (encode e))).comp d
  let rest := (Procedure.second Nat.bits (prodCode (id : Word → Word) (encode e))).comp d
  let raw := (Procedure.first (id : Word → Word) (encode e)).comp rest
  let acc := (Procedure.second (id : Word → Word) (encode e)).comp rest
  let test := Procedure.boolNot.comp (Procedure.binaryZero.comp n)
  apply Procedure.caseView view nilState consState (by rintro ⟨xs,t⟩; cases xs <;> rfl)
  · exact test.congrFun (by rintro ⟨xs,t⟩; cases xs <;> simp [data,view,Function.comp_def])
  · exact (Procedure.identity (sc wire e)).precompose nilState
  · let inp := sc wire e ∘ consState
    let source : Procedure inp (fun x : A × Word => wire x.1 ++ x.2)
        (fun x => (x.1,x.2.1.flatMap wire ++ x.2.2.1)) :=
      (raw.precompose consState).result (by intro x; simp [consState,data,Function.comp_def,List.append_assoc])
    let parsed := read.comp source
    let item := (Procedure.first e (id : Word → Word)).comp parsed
    let tail := (Procedure.second e (id : Word → Word)).comp parsed
    let head := (cons e).comp (item.pair (acc.precompose consState))
    let num := Procedure.binarySub.comp ((n.precompose consState).pair (Procedure.constant inp Nat.bits 1))
    exact (num.pair (tail.pair head)).result (by intro x; rfl)

private theorem orbit (i : ℕ) (xs : List A) (tail : Word) (acc : List A) :
    step^[i] (xs,tail,acc) = (xs.drop i,tail,(xs.take i).reverse++acc) := by
  induction i generalizing xs acc with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil => simpa [step] using ih [] acc
    | cons a xs => simpa [step,List.append_assoc] using ih xs (a::acc)

theorem record_length (wire : A → Word) (xs : List A) (x : A) (h : x∈xs) :
    (wire x).length ≤ (xs.flatMap wire).length := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · simp
    · exact (ih h).trans (by simp)

private theorem count_flat (wire : A → Word) (hw : ∀ x, 0<(wire x).length) (xs : List A) :
    xs.length ≤ (xs.flatMap wire).length := by
  induction xs with
  | nil => simp
  | cons a xs ih => have pos := hw a; simp only [List.length_cons,List.flatMap_cons,List.length_append]; omega

/-- Read a flat length-prefixed list and leave the entire following word accessible.
An arbitrary polynomial element parser can be nested, including for ragged matrices. -/
noncomputable def parseFlat (wire e : A → Word) (a : A) (hw : ∀ x, 0<(wire x).length)
    (read : Procedure (fun x : A × Word => wire x.1 ++ x.2) (prodCode e (id : Word → Word)) id) :
    Procedure (fun x : List A × Word => flat wire x.1 ++ x.2) (prodCode (encode e) (id : Word → Word)) id := by
  let source := fun x : List A × Word => encodeNat x.1.length ++ (x.1.flatMap wire ++ x.2)
  let dec := BinaryTM2.self_delimiting_arithmetic_codecs.1.1.some
  let parsed := dec.precompose (fun x : List A × Word => (x.1.length,x.1.flatMap wire ++ x.2))
  let n := (Procedure.first Nat.bits (id : Word → Word)).comp parsed
  let raw := (Procedure.second Nat.bits (id : Word → Word)).comp parsed
  let start : Procedure source (sc wire e) (fun x => (x.1,x.2,[])) :=
    (n.pair (raw.pair (Procedure.constant source (encode e) []))).result (fun _ => rfl)
  let fuel := Procedure.length.precompose source
  let Q : Polynomial ℕ := 6*Polynomial.X+5+Polynomial.X*(2*(Polynomial.X+read.bound)+2)
  have size (x : List A × Word) (i : ℕ) (_hi : i≤(source x).length) :
      (sc wire e (step^[i] (x.1,x.2,[]))).length ≤
        Q.eval ((source x).length+(sc wire e (x.1,x.2,[])).length) := by
    let N := (source x).length+(sc wire e (x.1,x.2,[])).length
    have rawlen : (x.1.flatMap wire).length+x.2.length ≤ N := by
      dsimp only [N,source]; simp only [List.length_append]; omega
    have xn : x.1.length ≤ N := (count_flat wire hw x.1).trans (by omega)
    have rest : ((x.1.drop i).flatMap wire).length ≤ (x.1.flatMap wire).length := by
      have h := congrArg (fun ys : List A => (ys.flatMap wire).length) (List.take_append_drop i x.1)
      simp only [List.flatMap_append,List.length_append] at h; omega
    have hbound (v) (hv : v∈(x.1.take i).reverse) : (e v).length ≤ N+read.bound.eval N := by
      have mem : v∈x.1 := List.mem_of_mem_take (List.mem_reverse.mp hv)
      have wl := record_length wire x.1 v mem
      have vn : (wire v).length≤N := by omega
      have cap := read.output_length_le (v,[])
      simp only [prodCode,pairBits_length,List.append_nil,List.length_nil,id_eq] at cap
      exact (by omega : (e v).length ≤ (wire v).length+read.bound.eval (wire v).length).trans
        (Nat.add_le_add vn (Procedure.eval_nat_mono _ vn))
    have cnt : (x.1.take i).reverse.length≤N := by simp; omega
    have encoded := (encode_length_le e _ _ hbound).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ cnt) 1)
    have dim : (x.1.drop i).length ≤ N := by simp; omega
    have dimbits : (x.1.drop i).length.bits.length≤N := by
      rw [Nat.size_eq_bits_len]; exact (Nat.size_le.mpr (Nat.lt_two_pow_self (n:=(x.1.drop i).length))).trans dim
    rw [orbit,List.append_nil]
    change (sc wire e (_ ,x.2,_)).length ≤ Q.eval N
    simp only [sc,data,fields,prodCode,pairBits_length,id_eq,List.length_append,Q,Polynomial.eval_mul,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_ofNat]
    omega
  let loop := Procedure.runLoop fuel start (readStep wire e read) Q size
  let d := (Procedure.identity (fields e)).precompose (data wire)
  let payload := (Procedure.second Nat.bits (prodCode (id : Word → Word) (encode e))).comp (d.comp loop)
  let tail := (Procedure.first (id : Word → Word) (encode e)).comp payload
  let acc := (Procedure.second (id : Word → Word) (encode e)).comp payload
  let out := ((reverse e a).comp acc).pair tail
  have done : Procedure source (prodCode (encode e) (id : Word → Word)) id := out.congrFun (fun x => by
    have enough : x.1.length ≤ (source x).length := (count_flat wire hw x.1).trans (by
      simp [source] <;> omega)
    change ((step^[(source x).length] (x.1,x.2,[])).2.2.reverse,
      (data wire (step^[(source x).length] (x.1,x.2,[]))).2.1) = x
    rw [orbit]; simp [data,List.drop_eq_nil_iff.mpr enough,List.take_of_length_le enough])
  exact done.congrEncoding (by intro x; simp [source,flat,List.append_assoc]) (fun _ => rfl)

end BinaryDelimitedList

end BinaryTapeLengthLists

section CourcelleModelHeader

-- CourcelleModelHeader
namespace MetricMSO.Compiled.Header
open OAI.ExactQuantumFactoring.BitStackProgram
open ExponomialAssortment.FPTAS (encodeNat)
open HMBinPacking (OutputsWithin)

private abbrev Word := List Bool
private abbrev U := Bool × ℕ × Word
private abbrev ue := prodCode Procedure.boolCode (prodCode unaryCode (id : Word → Word))
private def afterBit (b : Bool) (s : U) : U :=
  if s.1 then (true,s.2.1,b::s.2.2)
  else if b then (false,s.2.1+1,s.2.2) else (true,s.2.1,s.2.2)

private noncomputable def afterP (b : Bool) : Procedure ue ue (afterBit b) := by
  let flag := Procedure.first Procedure.boolCode (prodCode unaryCode (id : Word → Word))
  let dataP := Procedure.second Procedure.boolCode (prodCode unaryCode (id : Word → Word))
  let n := (Procedure.first unaryCode (id : Word → Word)).comp dataP
  let val := (Procedure.second unaryCode (id : Word → Word)).comp dataP
  let yes := Procedure.constant ue Procedure.boolCode true
  let no := Procedure.constant ue Procedure.boolCode false
  let push := Procedure.cons.comp ((Procedure.constant ue Procedure.boolCode b).pair val)
  let suffix := yes.pair (n.pair push)
  let more := no.pair ((Procedure.unarySuccessor.comp n).pair val)
  let separator := yes.pair (n.pair val)
  cases b
  · exact (Procedure.conditional flag suffix separator).congrFun (by rintro ⟨flag,n,val⟩; cases flag <;> rfl)
  · exact (Procedure.conditional flag suffix more).congrFun (by rintro ⟨flag,n,val⟩; cases flag <;> rfl)

private theorem after_growth (b : Bool) (s : U) : (ue (afterBit b s)).length ≤ (ue s).length+2 := by
  rcases s with ⟨flag,n,v⟩
  cases flag <;> cases b <;> simp [afterBit,prodCode,pairBits_length,unaryCode,Procedure.boolCode] <;> omega

private lemma suffix (xs acc : Word) (n : ℕ) :
    xs.foldl (bitAction (afterBit false) (afterBit true)) (true,n,acc) = (true,n,xs.reverse++acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [List.foldl_cons,bitAction,afterBit,ih,List.append_assoc]

private lemma unary_read (n a : ℕ) (tail : Word) :
    (List.replicate n true ++ false::tail).foldl (bitAction (afterBit false) (afterBit true)) (false,a,[]) =
      (true,a+n,tail.reverse) := by
  induction n generalizing a with
  | zero => simp [bitAction,afterBit,suffix]
  | succ n ih => simp [List.replicate_succ,List.cons_append,bitAction,afterBit,ih,Nat.add_right_comm] <;> omega

private def unaryPlain (x : ℕ × Word) := List.replicate x.1 true ++ false::x.2

private noncomputable def parseUnary : Procedure unaryPlain (prodCode unaryCode (id : Word → Word)) id := by
  let dataP := Procedure.second Procedure.boolCode (prodCode unaryCode (id : Word → Word))
  let n := (Procedure.first unaryCode (id : Word → Word)).comp dataP
  let val := (Procedure.second unaryCode (id : Word → Word)).comp dataP
  let start := (Procedure.identity (id : Word → Word)).pair (Procedure.constant id ue (false,0,[]))
  let scan := (Procedure.foldBitsLinear (afterP false) (afterP true) 2 (after_growth false) (after_growth true)).comp start
  let out := (n.pair (Procedure.reverse.comp val)).comp scan
  exact (out.precompose unaryPlain).congrFun (fun ⟨i,x⟩ => by
    change (((unaryPlain (i,x)).foldl (bitAction (afterBit false) (afterBit true)) (false,0,[])).2.1,
      ((unaryPlain (i,x)).foldl (bitAction (afterBit false) (afterBit true)) (false,0,[])).2.2.reverse) = _
    simp only [unaryPlain,unary_read,Nat.zero_add,List.reverse_reverse,id_eq])

private abbrev S := ℕ × Word × Word
private abbrev se := prodCode Nat.bits (prodCode (id : Word → Word) id)
private def splitBit (b : Bool) (s : S) : S :=
  if s.1=0 then (0,s.2.1,b::s.2.2) else (s.1-1,b::s.2.1,s.2.2)

private noncomputable def splitP (b : Bool) : Procedure se se (splitBit b) := by
  let n := Procedure.first Nat.bits (prodCode (id : Word → Word) id)
  let fields := Procedure.second Nat.bits (prodCode (id : Word → Word) id)
  let l := (Procedure.first (id : Word → Word) (id : Word → Word)).comp fields
  let r := (Procedure.second (id : Word → Word) (id : Word → Word)).comp fields
  let val := Procedure.constant se Procedure.boolCode b
  let low := Procedure.binarySub.comp (n.pair (Procedure.constant se Nat.bits 1))
  let yes := (Procedure.constant se Nat.bits 0).pair (l.pair (Procedure.cons.comp (val.pair r)))
  let no := low.pair ((Procedure.cons.comp (val.pair l)).pair r)
  exact (Procedure.conditional (Procedure.binaryZero.comp n) yes no).congrFun (by
    intro s; simp [splitBit,Function.comp_def])

private lemma split_growth (b : Bool) (s : S) : (se (splitBit b s)).length ≤ (se s).length+2 := by
  rcases s with ⟨n,l,r⟩
  have sub := Nat.size_le_size (Nat.sub_le n 1)
  by_cases h : n=0 <;>
    simp [splitBit,h,prodCode,pairBits_length,Nat.size_eq_bits_len] <;> omega

private lemma split_value (xs : Word) (n : ℕ) (l r : Word) :
    xs.foldl (bitAction (splitBit false) (splitBit true)) (n,l,r) =
      (n-xs.length,(xs.take n).reverse++l,(xs.drop n).reverse++r) := by
  induction xs generalizing n l r with
  | nil => simp
  | cons b xs ih =>
    cases n with
    | zero => cases b <;> simp [bitAction,splitBit,ih,List.append_assoc]
    | succ n => cases b <;> simp [bitAction,splitBit,ih,List.append_assoc]

noncomputable def takeDrop : Procedure (prodCode Nat.bits (id : Word → Word))
    (prodCode (id : Word → Word) id) (fun x => (x.2.take x.1,x.2.drop x.1)) := by
  let e := prodCode Nat.bits (id : Word → Word)
  let n := Procedure.first Nat.bits (id : Word → Word)
  let w := Procedure.second Nat.bits (id : Word → Word)
  let nilP := Procedure.constant e (id : Word → Word) ([] : Word)
  let start := w.pair (n.pair (nilP.pair nilP))
  let scan := (Procedure.foldBitsLinear (splitP false) (splitP true) 2 (split_growth false) (split_growth true)).comp start
  let lr := (Procedure.second Nat.bits (prodCode (id : Word → Word) id)).comp scan
  exact ((Procedure.reverse.parallel Procedure.reverse).comp lr).congrFun (fun ⟨n,w⟩ => by
    change ((w.foldl (bitAction (splitBit false) (splitBit true)) (n,[],[])).2.1.reverse,
      (w.foldl (bitAction (splitBit false) (splitBit true)) (n,[],[])).2.2.reverse) = _
    simp [split_value])

private def underUnary {α : Type} (e : α → Word) (x : ℕ × α) := unaryPlain (x.1,e x.2)
def underNat {α : Type} (e : α → Word) (x : ℕ × α) := encodeNat x.1 ++ e x.2
private def vector (x : Word × Word) := encodeNat x.1.length ++ x.1 ++ x.2

private noncomputable def readVector : Procedure vector (prodCode (id : Word → Word) id) id := by
  let decoder := BinaryTM2.self_delimiting_arithmetic_codecs.1.1.some
  let P := (takeDrop.comp decoder).precompose (fun x : Word × Word => (x.1.length,x.1++x.2))
  have eq : (fun x : Word × Word => encodeNat x.1.length ++ (x.1++x.2)) = vector := by
    funext x; simp [vector,List.append_assoc]
  rw [← eq]; exact P.congrFun (by intro x; simp [Function.comp_def])

private noncomputable def unaryField {α β : Type} {ea : α → Word} {eb : β → Word} {f : α → β}
    (p : Procedure ea eb f) : Procedure (underUnary ea) (prodCode unaryCode eb) (fun x => (x.1,f x.2)) := by
  let q := parseUnary.precompose (fun x : ℕ × α => (x.1,ea x.2))
  let lifted : Procedure (underUnary ea) (prodCode unaryCode ea) id := q.result (fun _ => rfl)
  exact ((Procedure.identity unaryCode).parallel p).comp lifted

noncomputable def natField {α β : Type} {ea : α → Word} {eb : β → Word} {f : α → β}
    (p : Procedure ea eb f) : Procedure (underNat ea) (prodCode Nat.bits eb) (fun x => (x.1,f x.2)) := by
  let dec := BinaryTM2.self_delimiting_arithmetic_codecs.1.1.some
  let q := dec.precompose (fun x : ℕ × α => (x.1,ea x.2))
  let lifted : Procedure (underNat ea) (prodCode Nat.bits ea) id := q.result (fun _ => rfl)
  exact ((Procedure.identity Nat.bits).parallel p).comp lifted

/-- The evaluator's header, with a framed copy of the actual final-state flags and
the unevaluated complete prefix-coded weighted tree. -/
abbrev output := prodCode Nat.bits (prodCode unaryCode (prodCode unaryCode (prodCode (id : Word → Word) id)))

theorem model_header_machine : ∃ (M : Turing.TM2ComputableAux Bool Bool) (t : Polynomial ℕ),
    ∀ (task : Task) (p : Model), OutputsWithin M (p.encode task)
      (output (task.index,p.maxState,p.witnessLength,p.final,encodeTerm p.tree)) (t.eval (p.encode task).length+1) := by
  let P := natField (unaryField (unaryField readVector))
  obtain ⟨M,hM⟩ := BinaryTM2.run_bitstack_procedure P
  refine ⟨M,P.bound,?_⟩
  intro task p
  have eq : p.encode task = underNat (underUnary (underUnary vector))
      (task.index,p.maxState,p.witnessLength,p.final,encodeTerm p.tree) := by
    simp [Model.encode,underNat,underUnary,unaryPlain,vector,List.append_assoc]
    change (List.replicate p.maxState true ++ [false]) ++ ((List.replicate p.witnessLength true ++ [false]) ++ _) = _
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [eq]; exact hM _

def input (x : Task × Model) := x.2.encode x.1
def parts (x : Task × Model) := (x.1.index,x.2.maxState,x.2.witnessLength,x.2.final,encodeTerm x.2.tree)

noncomputable def parse : Procedure input output parts := by
  let P := natField (unaryField (unaryField readVector))
  apply (P.precompose parts).congrEncoding _ (fun _ => rfl)
  intro x
  change underNat (underUnary (underUnary vector)) (parts x) = x.2.encode x.1
  symm
  simp [parts,Model.encode,underNat,underUnary,unaryPlain,vector,List.append_assoc]
  change (List.replicate x.2.maxState true ++ [false]) ++ ((List.replicate x.2.witnessLength true ++ [false]) ++ _) = _
  simp only [List.append_assoc,List.cons_append,List.nil_append]

end MetricMSO.Compiled.Header

end CourcelleModelHeader

section BinaryTapeStreams

-- BinaryTapeStreams
namespace BinaryDelimitedList
open OAI.ExactQuantumFactoring.BitStackProgram
variable {A B C : Type}

/-- Run one fixed indexed table program with a context-dependent unary bound. -/
noncomputable def rangeIn {ec : C → Word} {eb : B → Word} {f : C × ℕ → B} {bound : C → ℕ}
    (n : Procedure ec unaryCode bound) (body : Procedure (prodCode ec Nat.bits) eb f) :
    Procedure ec (encode eb) (fun x => (List.range (bound x)).map (fun i => f (x,i))) :=
  (tabulate ec eb body).comp (n.pair (Procedure.identity ec))

/-- Retain a consumed prefix in its original representation, using the measured length
of the remaining suffix. This preserves even leading zero coordinates. -/
noncomputable def retainPrefix (wire : A → Word)
    (tail : Procedure (fun x : A × Word => wire x.1 ++ x.2) (id : Word → Word) Prod.snd) :
    Procedure (fun x : A × Word => wire x.1 ++ x.2) (prodCode wire (id : Word → Word)) id := by
  let raw := (Procedure.identity (id : Word → Word)).precompose (fun x : A × Word => wire x.1 ++ x.2)
  let n := Procedure.unarySub.comp ((Procedure.length.comp raw).pair (Procedure.length.comp tail))
  let P := MetricMSO.Compiled.Header.takeDrop.comp ((Procedure.unaryToBits.comp n).pair raw)
  exact P.result (fun ⟨a,t⟩ => by simp [Function.comp_def,prodCode])

private def streamData (wire : A → Word) (x : List A × List A) := (x.1.flatMap wire,x.2)
private abbrev accE (e : A → Word) := prodCode (id : Word → Word) (encode e)
private def memE (wire e : A → Word) := accE e ∘ streamData wire
private def advance : List A × List A → List A × List A
  | ([],acc) => ([],acc)
  | (x::xs,acc) => (xs,x::acc)

private def streamView : List A × List A → List A ⊕ (A × List A × List A)
  | ([],acc) => .inl acc
  | (x::xs,acc) => .inr (x,xs,acc)
private def nilS (acc : List A) : List A × List A := ([],acc)
private def consS (s : A × List A × List A) := (s.1::s.2.1,s.2.2)

private noncomputable def stepP (wire e : A → Word) (hw : ∀ x, 0<(wire x).length)
    (read : Procedure (fun x : A × Word => wire x.1 ++ x.2) (prodCode e (id : Word → Word)) id) :
    Procedure (memE wire e) (memE wire e) advance := by
  let p := (Procedure.identity (accE e)).precompose (streamData wire)
  let raw := (Procedure.first (id : Word → Word) (encode e)).comp p
  let acc := (Procedure.second (id : Word → Word) (encode e)).comp p
  let test := Procedure.boolNot.comp (Procedure.isEmpty.comp raw)
  apply Procedure.caseView streamView nilS consS (by rintro ⟨xs,acc⟩; cases xs <;> rfl)
  · exact test.congrFun (by
      rintro ⟨xs,acc⟩
      cases xs with
      | nil => rfl
      | cons a xs =>
        change (!(wire a ++ xs.flatMap wire).isEmpty) = true
        have pos := hw a; cases h : wire a <;> simp_all)
  · exact (Procedure.identity (memE wire e)).precompose nilS
  · let inp := memE wire e ∘ consS
    let src : Procedure inp (fun x : A × Word => wire x.1 ++ x.2) (fun x => (x.1,x.2.1.flatMap wire)) :=
      (raw.precompose consS).result (fun _ => rfl)
    let val := read.comp src
    let a := (Procedure.first e (id : Word → Word)).comp val
    let tail := (Procedure.second e (id : Word → Word)).comp val
    exact (tail.pair ((cons e).comp (a.pair (acc.precompose consS)))).result (fun _ => rfl)

private theorem run (i : ℕ) (xs acc : List A) :
    advance^[i] (xs,acc) = (xs.drop i,(xs.take i).reverse++acc) := by
  induction i generalizing xs acc with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil => simpa [advance] using ih [] acc
    | cons a xs => simpa [advance,List.append_assoc] using ih xs (a::acc)

/-- Tokenize a flat stream with a polynomial prefix reader. No token count is supplied.
Reverse order suits a stack evaluator for prefix-coded binary terms. -/
noncomputable def parseReverse (wire e : A → Word) (hw : ∀ x, 0<(wire x).length)
    (read : Procedure (fun x : A × Word => wire x.1 ++ x.2) (prodCode e (id : Word → Word)) id) :
    Procedure (List.flatMap wire) (encode e) List.reverse := by
  let src := List.flatMap wire
  let raw := (Procedure.identity (id : Word → Word)).precompose src
  let fuel := Procedure.length.comp raw
  let start : Procedure src (memE wire e) (fun xs => (xs,[])) :=
    (raw.pair (Procedure.constant src (encode e) [])).result (fun _ => rfl)
  let Q : Polynomial ℕ := 3*Polynomial.X+4+Polynomial.X*(2*(Polynomial.X+read.bound)+2)
  have count (xs : List A) : xs.length ≤ (src xs).length := by
    induction xs with
    | nil => rfl
    | cons a xs ih => have := hw a; simp only [src,List.flatMap_cons,List.length_append,List.length_cons] at *; omega
  have growth (xs : List A) (i : ℕ) (_ : i≤(src xs).length) :
      (memE wire e (advance^[i] (xs,[]))).length ≤ Q.eval ((src xs).length+(memE wire e (xs,[])).length) := by
    let N := (src xs).length+(memE wire e (xs,[])).length
    have base : (xs.flatMap wire).length≤N := Nat.le_add_right _ _
    have xlen := (count xs).trans base
    have rest : ((xs.drop i).flatMap wire).length≤N := by
      have eq := congrArg (fun ys : List A => (ys.flatMap wire).length) (List.take_append_drop i xs)
      simp only [List.flatMap_append,List.length_append] at eq; omega
    have cell (v) (hv : v∈(xs.take i).reverse) : (e v).length ≤ N+read.bound.eval N := by
      have vn := (record_length wire xs v (List.mem_of_mem_take (List.mem_reverse.mp hv))).trans base
      have cap := read.output_length_le (v,[])
      simp only [prodCode,pairBits_length,List.append_nil,List.length_nil,id_eq] at cap
      exact (by omega : (e v).length ≤ (wire v).length+read.bound.eval (wire v).length).trans
        (Nat.add_le_add vn (Procedure.eval_nat_mono _ vn))
    have nle : (xs.take i).reverse.length≤N := by simp; omega
    have acc := (encode_length_le e _ _ cell).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ nle) 1)
    rw [run,List.append_nil]
    change (memE wire e (_,_)).length ≤ Q.eval N
    simp only [memE,Function.comp_apply,accE,streamData,prodCode,pairBits_length,id_eq,Q,
      Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
    omega
  let loop := Procedure.runLoop fuel start (stepP wire e hw read) Q growth
  let acc := (Procedure.second (id : Word → Word) (encode e)).comp ((Procedure.identity (accE e)).precompose (streamData wire))
  exact (acc.comp loop).congrFun (fun xs => by
    change (advance^[(src xs).length] (xs,[])).2 = _
    rw [run,List.append_nil,List.take_of_length_le (count xs)])

end BinaryDelimitedList

end BinaryTapeStreams

section WeightedTreeAutomatonArithmetic

-- WeightedTreeAutomatonArithmetic
namespace BinaryTreeAutomata.Optimum
open OAI.ExactQuantumFactoring.BitStackProgram
open HMBinPacking (OutputsWithin)

private abbrev Fields := Bool × ℤ × ℕ × ℕ
def fields : Optimum → Fields
  | .impossible => (false,0,0,0)
  | .value c n k => (true,c,n,k)

private abbrev natPair := prodCode Nat.bits Nat.bits
private abbrev payload := prodCode intCode natPair
private abbrev encoding := prodCode Procedure.boolCode payload

/-- A feasibility bit, a signed binary cost, a binary count, and a binary witness key. -/
def binaryCode (x : Optimum) : List Bool := encoding (fields x)

private noncomputable def feasible := (Procedure.first Procedure.boolCode payload).precompose fields
private noncomputable def dataP := (Procedure.second Procedure.boolCode payload).precompose fields
private noncomputable def costP := (Procedure.first intCode natPair).comp dataP
private noncomputable def numbersP := (Procedure.second intCode natPair).comp dataP
private noncomputable def waysP := (Procedure.first Nat.bits Nat.bits).comp numbersP
private noncomputable def keyP := (Procedure.second Nat.bits Nat.bits).comp numbersP

private abbrev inputCode := prodCode binaryCode binaryCode

noncomputable def combineProcedure : Procedure inputCode binaryCode (fun x => combine x.1 x.2) := by
  let a := Procedure.first binaryCode binaryCode
  let b := Procedure.second binaryCode binaryCode
  let has := Procedure.boolAnd.comp ((feasible.comp a).pair (feasible.comp b))
  let c := Procedure.intAdd.comp ((costP.comp a).pair (costP.comp b))
  let n := Procedure.binaryMul.comp ((waysP.comp a).pair (waysP.comp b))
  let k := Procedure.binaryAdd.comp ((keyP.comp a).pair (keyP.comp b))
  let yes := (Procedure.constant inputCode Procedure.boolCode true).pair (c.pair (n.pair k))
  let no := Procedure.constant inputCode encoding (fields .impossible)
  apply (Procedure.conditional has yes no).result
  rintro ⟨x,y⟩
  cases x <;> cases y <;> rfl

noncomputable def chooseProcedure : Procedure inputCode binaryCode (fun x => choose x.1 x.2) := by
  let a := Procedure.first binaryCode binaryCode
  let b := Procedure.second binaryCode binaryCode
  let ca := costP.comp a
  let cb := costP.comp b
  let lt := Procedure.intSign.comp (Procedure.intSub.comp (ca.pair cb))
  let gt := Procedure.intSign.comp (Procedure.intSub.comp (cb.pair ca))
  let na := waysP.comp a
  let nb := waysP.comp b
  let ka := keyP.comp a
  let kb := keyP.comp b
  let n := Procedure.binaryAdd.comp (na.pair nb)
  let k := Procedure.conditional (Procedure.binaryLe.comp (ka.pair kb)) kb ka
  let tied := (Procedure.constant inputCode Procedure.boolCode true).pair (ca.pair (n.pair k))
  let left := ((Procedure.identity encoding).precompose fields).comp a
  let right := ((Procedure.identity encoding).precompose fields).comp b
  let order := Procedure.conditional lt left (Procedure.conditional gt right tied)
  apply (Procedure.conditional (feasible.comp a) (Procedure.conditional (feasible.comp b) order left) right).result
  rintro ⟨x,y⟩
  cases x with
  | impossible => cases y <;> rfl
  | value c n k =>
    cases y with
    | impossible => rfl
    | value d m j =>
      change encoding (if decide (c-d < 0) then fields (.value c n k)
        else if decide (d-c < 0) then fields (.value d m j)
        else (true,c,n+m,if decide (k≤j) then j else k)) =
          encoding (fields (choose (.value c n k) (.value d m j)))
      simp only [decide_eq_true_eq,sub_neg,choose]
      congr 1
      split_ifs <;> simp_all [fields,max_def]

/-- Two fixed finite-alphabet machines perform the two semiring operations, with a
polynomial bound in the total bit length of their operands. -/
theorem binary_arithmetic_machines :
    ∃ (A M : Turing.TM2ComputableAux Bool Bool) (p q : Polynomial ℕ), ∀ x y : Optimum,
      OutputsWithin A (prodCode binaryCode binaryCode (x,y)) (binaryCode (choose x y))
        (p.eval (prodCode binaryCode binaryCode (x,y)).length + 1) ∧
      OutputsWithin M (prodCode binaryCode binaryCode (x,y)) (binaryCode (combine x y))
        (q.eval (prodCode binaryCode binaryCode (x,y)).length + 1) := by
  obtain ⟨A,ha⟩ := BinaryTM2.run_bitstack_procedure chooseProcedure
  obtain ⟨M,hm⟩ := BinaryTM2.run_bitstack_procedure combineProcedure
  exact ⟨A,M,chooseProcedure.bound,combineProcedure.bound,fun x y => ⟨ha (x,y),hm (x,y)⟩⟩

end BinaryTreeAutomata.Optimum

end WeightedTreeAutomatonArithmetic

section CourcelleLeafMachine

-- CourcelleLeafMachine
namespace MetricMSO.Compiled
open BinaryTreeAutomata ExponomialAssortment.FPTAS
open OAI.ExactQuantumFactoring.BitStackProgram
open HMBinPacking (OutputsWithin)

private abbrev Word := List Bool
private abbrev rawRow := ℕ × ℕ × ℤ × ℕ × Word
private def data (l : Leaf) (tail : Word) : rawRow := (l.off,l.on,l.weight,l.key,tail)
private abbrev nums := prodCode Nat.bits (id : Word → Word)
private abbrev costs := prodCode intCode nums
private abbrev second := prodCode Nat.bits costs
private abbrev decoded := prodCode Nat.bits second
def leafWire (l : Leaf) := encodeTerm (.leaf l)

private def underInt {α : Type} (e : α → Word) (x : ℤ × α) := encodeInt x.1 ++ e x.2

private noncomputable def intField {α β : Type} {ea : α → Word} {eb : β → Word} {f : α → β}
    (p : Procedure ea eb f) : Procedure (underInt ea) (prodCode intCode eb) (fun x => (x.1,f x.2)) := by
  let dec := BinaryTM2.self_delimiting_arithmetic_codecs.2.1.1.some
  let q := dec.precompose (fun x : ℤ × α => (x.1,ea x.2))
  let lifted : Procedure (underInt ea) (prodCode intCode ea) id := q.result (fun _ => rfl)
  exact ((Procedure.identity intCode).parallel p).comp lifted

private noncomputable def parseLeaf :
    Procedure (fun x : Leaf × Word => leafWire x.1 ++ x.2) decoded (fun x => data x.1 x.2) := by
  let rest := Procedure.identity (id : Word → Word)
  let fields := Header.natField (Header.natField (intField (Header.natField rest)))
  let code := Header.underNat (Header.underNat (underInt (Header.underNat (id : Word → Word))))
  let parse := (fields.comp (Procedure.unprefix code false)).precompose (fun x : Leaf × Word => data x.1 x.2)
  have eq : (fun x : Leaf × Word => false::code (data x.1 x.2)) = (fun x => leafWire x.1 ++ x.2) := by
    funext x; simp [code,data,leafWire,Header.underNat,underInt,encodeTerm,List.append_assoc]
  rw [← eq]; exact parse

noncomputable def leafTail : Procedure (fun x : Leaf × Word => leafWire x.1 ++ x.2)
    (id : Word → Word) Prod.snd :=
  (Procedure.second Nat.bits (id : Word → Word)).comp
    ((Procedure.second intCode nums).comp ((Procedure.second Nat.bits costs).comp
      ((Procedure.second Nat.bits second).comp parseLeaf)))

private noncomputable def parseOne : Procedure leafWire decoded (fun l => data l []) := by
  let P := parseLeaf.precompose (fun l : Leaf => (l,[]))
  simpa only [List.append_nil] using P

private noncomputable def equalP : Procedure (prodCode Nat.bits Nat.bits) Procedure.boolCode
    (fun x => decide (x.1=x.2)) := by
  let swap := Procedure.swap Nat.bits Nat.bits
  let out := Procedure.boolAnd.comp (Procedure.binaryLe.pair (Procedure.binaryLe.comp swap))
  exact out.congrFun (by
    rintro ⟨a,b⟩
    change (decide (a≤b) && decide (b≤a)) = decide (a=b)
    rcases lt_trichotomy a b with h|rfl|h
    · simp [h.le,not_le_of_gt h,h.ne]
    · simp
    · simp [h.le,not_le_of_gt h,h.ne'])

private abbrev leafInput := prodCode unaryCode (prodCode Nat.bits leafWire)
def scoreAt (weighted maximize : Bool) (s q : ℕ) (l : Leaf) : Optimum :=
  (if l.off%(s+1)=q then .value 0 1 0 else .impossible) +
  (if l.on%(s+1)=q then (if weighted then .value (objective maximize l.weight) 1 l.key else .value 0 1 0) else .impossible)

noncomputable def scoreP (weighted maximize : Bool) : Procedure leafInput Optimum.binaryCode
    (fun x => scoreAt weighted maximize x.1 x.2.1 x.2.2) := by
  let size := (Procedure.unaryToBits.comp (Procedure.first unaryCode (prodCode Nat.bits leafWire)))
  let bound := Procedure.successor.comp size
  let payload := Procedure.second unaryCode (prodCode Nat.bits leafWire)
  let target := (Procedure.first Nat.bits leafWire).comp payload
  let leaf := parseOne.comp ((Procedure.second Nat.bits leafWire).comp payload)
  let off := (Procedure.first Nat.bits second).comp leaf
  let rest := (Procedure.second Nat.bits second).comp leaf
  let on := (Procedure.first Nat.bits costs).comp rest
  let pair := (Procedure.second Nat.bits costs).comp rest
  let cost := (Procedure.first intCode nums).comp pair
  let key := (Procedure.first Nat.bits (id : Word → Word)).comp ((Procedure.second intCode nums).comp pair)
  let offFit := equalP.comp ((Procedure.binaryMod.comp (off.pair bound)).pair target)
  let onFit := equalP.comp ((Procedure.binaryMod.comp (on.pair bound)).pair target)
  let yes := Procedure.constant leafInput Procedure.boolCode true
  let sign := Procedure.constant leafInput Procedure.boolCode maximize
  let money := Procedure.conditional sign (Procedure.intNeg.comp cost) cost
  let one := Procedure.constant leafInput Nat.bits 1
  let value := (yes.pair (money.pair (one.pair key))).result (ec:=Optimum.binaryCode)
    (h:=fun x => Optimum.value (objective maximize x.2.2.weight) 1 x.2.2.key)
    (fun x => by cases maximize <;> rfl)
  let absent := Procedure.constant leafInput Optimum.binaryCode .impossible
  let unit := Procedure.constant leafInput Optimum.binaryCode (.value 0 1 0)
  let a := Procedure.conditional offFit unit absent
  let selected := Procedure.conditional (Procedure.constant leafInput Procedure.boolCode weighted) value unit
  let b := Procedure.conditional onFit selected absent
  exact (Optimum.chooseProcedure.comp (a.pair b)).congrFun (by
    rintro ⟨s,q,l⟩
    simp [Function.comp_def,scoreAt,data]; rfl)

/-- Evaluate a single leaf state directly from its prefix encoding, the unary state
bound and a binary target index. Both transitions are tested, even when their
destinations coincide. Negative weights and the secondary witness key are preserved. -/
theorem encoded_leaf_cell_machine (maximize : Bool) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (t : Polynomial ℕ),
      ∀ (p : Model) (l : Leaf) (q : Fin (p.maxState+1)),
        let w := fun a b => Optimum.value (leafScores maximize a b).1 1 (leafScores maximize a b).2
        let cell := ((p.automaton.weightTable w (.leaf l))[q.val]?).getD 0
        let input := leafInput (p.maxState,q.val,l)
        OutputsWithin M input (Optimum.binaryCode cell) (t.eval input.length+1) := by
  let P := scoreP true maximize
  obtain ⟨M,run⟩ := BinaryTM2.run_bitstack_procedure P
  refine ⟨M,P.bound,?_⟩
  intro p l q
  apply (show scoreAt true maximize p.maxState q.val l =
      (((p.automaton.weightTable (fun a b => Optimum.value (leafScores maximize a b).1 1
        (leafScores maximize a b).2) (.leaf l))[q.val]?).getD 0) from ?_) ▸ run (p.maxState,q.val,l)
  simp [Automaton.weightTable,Model.automaton,List.getElem?_map,
    q.isLt,scoreAt,leafScores,Fin.ext_iff] <;> rfl

end MetricMSO.Compiled

end CourcelleLeafMachine

section CourcelleModelTokens

-- CourcelleModelTokens
namespace MetricMSO.Compiled.Eval
open BinaryTreeAutomata ExponomialAssortment.FPTAS OAI.ExactQuantumFactoring.BitStackProgram
open MetricMSO.Archive

abbrev Word := List Bool
abbrev Token := Leaf ⊕ Rows
abbrev rowCode := BinaryDelimitedList.encode Nat.bits
abbrev matrixCode := BinaryDelimitedList.encode rowCode

private def bare (l : Leaf) := encodeNat l.off ++ encodeNat l.on ++ encodeInt l.weight ++ encodeNat l.key
private abbrev rowWire := BinaryDelimitedList.flat encodeNat
private abbrev matrixWire := BinaryDelimitedList.flat rowWire

def tokenWire := caseCode bare matrixWire
def tokenCode := caseCode leafWire matrixCode

private theorem natPos (n : ℕ) : 0<(encodeNat n).length := by simp [encodeNat]
private theorem rowPos (r : List ℕ) : 0<(rowWire r).length := by
  have := natPos r.length; simp only [rowWire,BinaryDelimitedList.flat,List.length_append]; omega

private noncomputable def readMatrix : Procedure (fun x : Rows × Word => matrixWire x.1 ++ x.2)
    (prodCode matrixCode (id : Word → Word)) id :=
  BinaryDelimitedList.parseFlat rowWire rowCode [] rowPos
    (BinaryDelimitedList.parseFlat encodeNat Nat.bits 0 natPos BinaryTM2.self_delimiting_arithmetic_codecs.1.1.some)

private abbrev leafRaw (x : Leaf × Word) := bare x.1 ++ x.2
private noncomputable def readL : Procedure leafRaw (prodCode tokenCode (id : Word → Word))
    (fun x => (Sum.inl x.1,x.2)) := by
  let attach : Procedure leafRaw (fun x : Leaf × Word => leafWire x.1 ++ x.2) id :=
    (Procedure.prepend leafRaw [false]).result (fun _ => rfl)
  let pair := (BinaryDelimitedList.retainPrefix leafWire leafTail).comp attach
  let head := (Procedure.first leafWire (id : Word → Word)).comp pair
  let label : Procedure leafRaw tokenCode (fun x => Sum.inl x.1) :=
    ((Procedure.prepend leafWire [false]).comp head).result (fun _ => rfl)
  exact label.pair ((Procedure.second leafWire (id : Word → Word)).comp pair)

private abbrev nodeRaw (x : Rows × Word) := matrixWire x.1 ++ x.2
private noncomputable def readN : Procedure nodeRaw (prodCode tokenCode (id : Word → Word))
    (fun x => (Sum.inr x.1,x.2)) := by
  let head := (Procedure.first matrixCode (id : Word → Word)).comp readMatrix
  let label : Procedure nodeRaw tokenCode (fun x => Sum.inr x.1) :=
    ((Procedure.prepend matrixCode [true]).comp head).result (fun _ => rfl)
  exact label.pair ((Procedure.second matrixCode (id : Word → Word)).comp readMatrix)

private noncomputable def tokenReader :
    Procedure (fun x : Token × Word => tokenWire x.1 ++ x.2) (prodCode tokenCode (id : Word → Word)) id := by
  let v : Token × Word → (Leaf × Word) ⊕ (Rows × Word) := fun x => match x.1 with
    | .inl l => .inl (l,x.2) | .inr t => .inr (t,x.2)
  let P := (caseProcedure readL readN).precompose v
  have eq (x : Token × Word) : caseCode leafRaw nodeRaw (v x) = tokenWire x.1 ++ x.2 := by
    rcases x with ⟨l|r,t⟩ <;> rfl
  exact (P.congrEncoding eq (fun _ => rfl)).congrFun (by rintro ⟨l|r,t⟩ <;> rfl)

def preorder : Term Leaf Rows → List Token
  | .leaf l => [.inl l]
  | .node t l r => .inr t :: (preorder l ++ preorder r)

def post (t : Term Leaf Rows) := (preorder t).reverse

theorem prefix_wire (t : Term Leaf Rows) : (preorder t).flatMap tokenWire = encodeTerm t := by
  induction t with
  | leaf l => simp [preorder,tokenWire,caseCode,bare,encodeTerm]
  | node b l r il ir =>
    simp only [preorder,List.flatMap_cons,List.flatMap_append,il,ir]
    change (true :: matrixWire b) ++ (encodeTerm l ++ encodeTerm r) =
      true :: ((matrixWire b ++ encodeTerm l) ++ encodeTerm r)
    simp [List.append_assoc]

/-- Parse every node from the unframed public tree suffix. The output order puts both
children before the parent, with the left child on top of the reduction stack. -/
noncomputable def tokenize : Procedure encodeTerm (BinaryDelimitedList.encode tokenCode) post := by
  have pos (a : Token) : 0<(tokenWire a).length := by cases a <;> simp [tokenWire,caseCode]
  let P := (BinaryDelimitedList.parseReverse tokenWire tokenCode pos tokenReader).precompose preorder
  exact P.congrEncoding prefix_wire (fun _ => rfl)

end MetricMSO.Compiled.Eval

end CourcelleModelTokens

section WeightedTreeAutomatonContraction

-- WeightedTreeAutomatonContraction
namespace BinaryTreeAutomata.Optimum
open MetricMSO.Archive OAI.ExactQuantumFactoring.BitStackProgram
open HMBinPacking (OutputsWithin)

private abbrev Word := List Bool
private abbrev Entry := Optimum × Optimum
private abbrev entryCode := prodCode binaryCode binaryCode

/-- One record for each contributing pair of child states, in iteration order. -/
abbrev rowInput := BinaryDelimitedList.encode entryCode

private def empty : Entry := (.impossible,.impossible)
private abbrev record := prodCode entryCode rowInput
private abbrev state := prodCode rowInput binaryCode

private noncomputable def pop :
    Procedure rowInput record (fun xs => (xs.headD empty,xs.tail)) :=
  BinaryDelimitedList.uncons entryCode empty

private def step (s : List Entry × Optimum) : List Entry × Optimum :=
  let p := s.1.headD empty
  (s.1.tail,choose s.2 (combine p.1 p.2))

private noncomputable def stepP : Procedure state state step := by
  let list := Procedure.first rowInput binaryCode
  let acc := Procedure.second rowInput binaryCode
  let dataP := pop.comp list
  let pair := (Procedure.first entryCode rowInput).comp dataP
  let rest := (Procedure.second entryCode rowInput).comp dataP
  let product := combineProcedure.comp pair
  exact (rest.pair (chooseProcedure.comp (acc.pair product))).congrFun (fun _ => rfl)

theorem binaryCode_value_length (c : ℤ) (n k : ℕ) :
    (binaryCode (.value c n k)).length = 11+2*c.natAbs.size+2*n.size+k.size := by
  simp [binaryCode,fields,prodCode,intCode,intData,Procedure.boolCode,pairBits_length,Nat.size_eq_bits_len]
  omega

private theorem bits_add (a b : ℕ) : (a+b).size ≤ a.size+b.size+1 := by
  apply Nat.size_le.mpr
  have ha : a < 2^(a.size+b.size) := (Nat.lt_size_self a).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hb : b < 2^(a.size+b.size) := (Nat.lt_size_self b).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [pow_succ]; omega

private theorem bits_mul (a b : ℕ) : (a*b).size ≤ a.size+b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact (Nat.mul_le_mul_left a (Nat.lt_size_self b).le).trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self a) (by positivity))

private theorem product_length (a b : Optimum) :
    (binaryCode (combine a b)).length ≤ (binaryCode a).length+(binaryCode b).length := by
  cases a with
  | impossible => simp [combine]
  | value c n k =>
    cases b with
    | impossible => simp [combine]
    | value d m j =>
      have v := (Nat.size_le_size (Int.natAbs_add_le c d)).trans (bits_add c.natAbs d.natAbs)
      have h := bits_mul n m
      have w := bits_add k j
      simp only [combine,binaryCode_value_length]; omega

private theorem choice_length (a b : Optimum) :
    (binaryCode (choose a b)).length ≤ (binaryCode a).length+(binaryCode b).length := by
  cases a with
  | impossible => simp [choose]
  | value c n k =>
    cases b with
    | impossible => simp [choose]
    | value d m j =>
      simp only [choose]
      split_ifs
      · simp
      · simp
      · rw [binaryCode_value_length,binaryCode_value_length,binaryCode_value_length]
        have h := bits_add n m
        rcases le_total k j with le|le <;> simp [max_eq_left,max_eq_right,le] <;> omega

private theorem nochange (acc : Optimum) : step ([],acc) = ([],acc) := by
  cases acc <;> rfl

private theorem grows (s : List Entry × Optimum) : (state (step s)).length ≤ (state s).length+1 := by
  rcases s with ⟨xs,acc⟩
  cases xs with
  | nil => rw [nochange]; omega
  | cons p ps =>
    have h := (choice_length acc (combine p.1 p.2)).trans (Nat.add_le_add_left (product_length p.1 p.2) _)
    simp only [step,List.headD_cons,List.tail_cons,prodCode,pairBits_length,BinaryDelimitedList.encode,List.length_cons]
    simp only [rowInput] at *
    omega

private theorem finish (xs : List Entry) (acc : Optimum) (n : ℕ) (hn : xs.length ≤ n) :
    (step^[n] (xs,acc)).2 = acc+(xs.map (fun x => x.1*x.2)).sum := by
  induction n generalizing xs acc with
  | zero => have e : xs=[] := List.length_eq_zero_iff.mp (by omega); subst xs; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil => rw [nochange]; exact ih [] acc (by simp)
    | cons p ps =>
      change (step^[n] (ps,acc+p.1*p.2)).2 = _
      rw [ih _ _ (by simpa using hn)]
      simp [add_assoc]

noncomputable def contractionProcedure : Procedure rowInput binaryCode
    (fun xs => (xs.map (fun x => x.1*x.2)).sum) := by
  let raw := (Procedure.identity (id : Word → Word)).precompose rowInput
  let count := Procedure.length.comp raw
  let start := (Procedure.identity rowInput).pair (Procedure.constant rowInput binaryCode .impossible)
  let loop := (stepP.iterateLinear 1 grows).comp (count.pair start)
  exact ((Procedure.second rowInput binaryCode).comp loop).congrFun (fun xs => by
    change (step^[(rowInput xs).length] (xs,0)).2 = _
    rw [finish _ _ _ (BinaryDelimitedList.length_le entryCode xs),zero_add])

/-- The materialized result of a contraction has linear bit length even for
arbitrary inputs, without valid-state or preprocessing assumptions. -/
theorem contraction_length (xs : List (Optimum × Optimum)) :
    (binaryCode (xs.map (fun x => x.1*x.2)).sum).length ≤ (rowInput xs).length+11 := by
  induction xs with
  | nil => decide
  | cons p xs ih =>
    let v := (xs.map (fun x => x.1*x.2)).sum
    have b := (choice_length (combine p.1 p.2) v).trans
      (Nat.add_le_add_right (product_length p.1 p.2) _)
    change (binaryCode (choose (combine p.1 p.2) v)).length ≤ _
    change (binaryCode v).length ≤ _ at ih
    simp only [rowInput,BinaryDelimitedList.encode,List.length_cons,prodCode,pairBits_length]
    simp only [rowInput] at *
    omega

/-- Sum a whole row of products on one literal binary machine, including the products
of counts, signed sums, tie handling, and all intermediate buffers. -/
theorem contraction_machine :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (t : Polynomial ℕ), ∀ xs : List (Optimum × Optimum),
      OutputsWithin M (rowInput xs) (binaryCode (xs.map (fun x => x.1*x.2)).sum)
        (t.eval (rowInput xs).length+1) := by
  obtain ⟨M,hm⟩ := BinaryTM2.run_bitstack_procedure contractionProcedure
  exact ⟨M,contractionProcedure.bound,hm⟩

end BinaryTreeAutomata.Optimum

end WeightedTreeAutomatonContraction

section CourcelleDenseTransition

-- CourcelleDenseTransition
namespace MetricMSO.Compiled.Eval
open BinaryTreeAutomata OAI.ExactQuantumFactoring.BitStackProgram

abbrev Table := List Optimum
abbrev tableCode := BinaryDelimitedList.encode Optimum.binaryCode
abbrev childCode := prodCode tableCode tableCode
abbrev branchCode := prodCode matrixCode childCode
abbrev Context := ℕ × Rows × Table × Table
abbrev ctxCode := prodCode unaryCode branchCode
private abbrev qCode := prodCode ctxCode Nat.bits
private abbrev xCode := prodCode qCode Nat.bits
private abbrev yCode := prodCode xCode Nat.bits
private abbrev pairCode := prodCode Optimum.binaryCode Optimum.binaryCode

def lookupD {A : Type} (xs : List A) (n : ℕ) (a : A) := (xs[n]?).getD a

noncomputable def natEq : Procedure (prodCode Nat.bits Nat.bits) Procedure.boolCode
    (fun x => decide (x.1=x.2)) := by
  let swap := Procedure.swap Nat.bits Nat.bits
  let P := Procedure.boolAnd.comp (Procedure.binaryLe.pair (Procedure.binaryLe.comp swap))
  exact P.congrFun (by
    rintro ⟨a,b⟩
    change (decide (a≤b) && decide (b≤a)) = decide (a=b)
    rcases lt_trichotomy a b with h|rfl|h
    · simp [h.le,not_le_of_gt h,h.ne]
    · simp
    · simp [h.le,not_le_of_gt h,h.ne'])

private def contribution (c : Context) (q x y : ℕ) : Optimum × Optimum :=
  if (lookupD (lookupD c.2.1 y []) x 0)%(c.1+1)=q then
    (lookupD c.2.2.1 x .impossible,lookupD c.2.2.2 y .impossible)
  else (.impossible,.impossible)

private noncomputable def contributionP : Procedure yCode pairCode
    (fun z => contribution z.1.1.1 z.1.1.2 z.1.2 z.2) := by
  let y := Procedure.second xCode Nat.bits
  let prev := Procedure.first xCode Nat.bits
  let x := (Procedure.second qCode Nat.bits).comp prev
  let cq := (Procedure.first qCode Nat.bits).comp prev
  let q := (Procedure.second ctxCode Nat.bits).comp cq
  let c := (Procedure.first ctxCode Nat.bits).comp cq
  let size := (Procedure.first unaryCode branchCode).comp c
  let n := Procedure.successor.comp (Procedure.unaryToBits.comp size)
  let record := (Procedure.second unaryCode branchCode).comp c
  let tab := (Procedure.first matrixCode childCode).comp record
  let children := (Procedure.second matrixCode childCode).comp record
  let left := (Procedure.first tableCode tableCode).comp children
  let right := (Procedure.second tableCode tableCode).comp children
  let row := (BinaryDelimitedList.get rowCode []).comp (y.pair tab)
  let route := (BinaryDelimitedList.get Nat.bits 0).comp (x.pair row)
  let eq := natEq.comp ((Procedure.binaryMod.comp (route.pair n)).pair q)
  let a := (BinaryDelimitedList.get Optimum.binaryCode .impossible).comp (x.pair left)
  let b := (BinaryDelimitedList.get Optimum.binaryCode .impossible).comp (y.pair right)
  let zero := Procedure.constant yCode pairCode (Optimum.impossible,Optimum.impossible)
  exact (Procedure.conditional eq (a.pair b) zero).congrFun (fun z => by
    simp [Function.comp_def,contribution,lookupD]
    rfl)

private def sideSum (c : Context) (q x : ℕ) : Optimum :=
  ((List.range (c.1+1)).map (fun y => let t := contribution c q x y; t.1*t.2)).sum

private def stateSum (c : Context) (q : ℕ) : Optimum :=
  ((List.range (c.1+1)).map (sideSum c q)).sum

def nodeTable (c : Context) : Table := (List.range (c.1+1)).map (stateSum c)

/-- Compute the full parent vector from the routing matrix and both child vectors,
including ragged rows, out-of-range data, and modulus reduction. -/
noncomputable def nodeP : Procedure ctxCode tableCode nodeTable := by
  let n := Procedure.unarySuccessor.comp (Procedure.first unaryCode branchCode)
  let nq := n.comp (Procedure.first ctxCode Nat.bits)
  let nx := nq.comp (Procedure.first qCode Nat.bits)
  let inner := BinaryDelimitedList.rangeIn nx contributionP
  let row : Procedure xCode Optimum.binaryCode (fun x => sideSum x.1.1 x.1.2 x.2) :=
    (Optimum.contractionProcedure.comp inner).congrFun (fun x => by simp [Function.comp_def,sideSum,List.map_map])
  let scalar := row.pair (Procedure.constant xCode Optimum.binaryCode (1 : Optimum))
  let middle := BinaryDelimitedList.rangeIn nq scalar
  let cell : Procedure qCode Optimum.binaryCode (fun x => stateSum x.1 x.2) :=
    (Optimum.contractionProcedure.comp middle).congrFun (fun x => by simp [Function.comp_def,stateSum,List.map_map])
  exact BinaryDelimitedList.rangeIn n cell

theorem indexedMap {B : Type} (s : ℕ) (f : ℕ → B) :
    (List.range s).map f = (List.finRange s).map (fun i => f i.val) := by
  apply List.ext_getElem <;> simp

theorem indexedSum {B : Type} [AddCommMonoid B] (s : ℕ) (f : ℕ → B) :
    ((List.range s).map f).sum = ∑ i ∈ (List.finRange s).toFinset, f i.val := by
  rw [List.sum_toFinset _ (List.nodup_finRange s),indexedMap]

theorem idxOfFin {k : ℕ} [BEq (Fin k)] [LawfulBEq (Fin k)] (q : Fin k) :
    (List.finRange k).idxOf q = q.val := by
  simpa using (List.nodup_finRange k).idxOf_getElem q

theorem idxOfDec {k : ℕ} (d : DecidableEq (Fin k)) (q : Fin k) :
    @List.idxOf (Fin k) (@instBEqOfDecidableEq (Fin k) d) q (List.finRange k) = q.val := by
  letI : DecidableEq (Fin k) := d
  exact @idxOfFin k (@instBEqOfDecidableEq (Fin k) d) (by infer_instance) q

theorem modelIndex (p : Model) (q : Fin (p.maxState+1)) :
    @List.idxOf (Fin (p.maxState+1)) (@instBEqOfDecidableEq (Fin _) p.automaton.decState)
      q (List.finRange _) = q.val := idxOfDec p.automaton.decState q

/-- The concrete vector operation agrees with one recursion of the mathematical
semiring automaton for arbitrary leaf weights and arbitrary subtrees. -/
theorem node_correct (p : Model) (w : Leaf → Bool → Optimum) (tab : Rows) (l r : Term Leaf Rows) :
    nodeTable (p.maxState,tab,p.automaton.weightTable w l,p.automaton.weightTable w r) =
      p.automaton.weightTable w (.node tab l r) := by
  classical
  let left := p.automaton.weightTable w l
  let right := p.automaton.weightTable w r
  rw [Automaton.weightTable]
  change (List.range (p.maxState+1)).map _ = (List.finRange (p.maxState+1)).map _
  rw [indexedMap]
  apply List.map_congr_left
  intro q _
  simp only [stateSum,indexedSum,sideSum,contribution,lookupD,Model.automaton,List.idxOf_finRange,Fin.ext_iff]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  let idx (u : Fin (p.maxState+1)) := @List.idxOf (Fin _) (@instBEqOfDecidableEq (Fin _) p.automaton.decState) u (List.finRange _)
  by_cases h : (tab[y.val]?.getD [])[x.val]?.getD 0 % (p.maxState+1) = q.val
  · simp only [h,if_true]
    change (left[x.val]?).getD 0 * (right[y.val]?).getD 0 = (left[idx x]?).getD 0 * (right[idx y]?).getD 0
    rw [show idx x = x.val from modelIndex p x,show idx y = y.val from modelIndex p y]
  · simp only [h,if_false]; rfl

end MetricMSO.Compiled.Eval

end CourcelleDenseTransition

section WeightedTreeAutomata

-- WeightedTreeAutomata
namespace BinaryTreeAutomata
namespace Automaton

private theorem sum_fibers {X Q R : Type} [Fintype X] [Fintype Q] [DecidableEq Q] [AddCommMonoid R]
    (key : X → Q) (v : Q → X → R) :
    (∑ q, ∑ x, if key x = q then v q x else 0) = ∑ x, v (key x) x := by
  rw [Finset.sum_comm]
  simp

private theorem merge_fibers {X Y Q R : Type} [Fintype X] [Fintype Y] [Fintype Q]
    [DecidableEq Q] [Semiring R] (kx : X → Q) (ky : Y → Q) (v : X → R) (w : Y → R)
    (op : Q → Q → Q) (q : Q) :
    (∑ i, ∑ j, if op i j = q then
        (∑ x, if kx x = i then v x else 0) * (∑ y, if ky y = j then w y else 0) else 0) =
    ∑ x, ∑ y, if op (kx x) (ky y) = q then v x * w y else 0 := by
  classical
  let f := fun i j x y => if op i j = q then v x * w y else 0
  calc
    _ = ∑ i, ∑ j, ∑ x, if kx x = i then (∑ y, if ky y = j then f i j x y else 0) else 0 := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      by_cases h : op i j = q
      · simp only [h,if_true,Fintype.sum_mul_sum,f]
        apply Finset.sum_congr rfl; intro x _
        by_cases hx : kx x = i
        · simp only [hx,if_true]
          apply Finset.sum_congr rfl; intro y _
          by_cases hy : ky y = j <;> simp [hy]
        · simp [hx]
      · simp [f,h]
    _ = ∑ i, ∑ x, if kx x = i then (∑ j, ∑ y, if ky y = j then f i j x y else 0) else 0 := by
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      by_cases h : kx x = i <;> simp [h]
    _ = _ := by
      rw [sum_fibers kx]
      apply Finset.sum_congr rfl; intro x _
      exact sum_fibers ky (fun j y => f (kx x) j x y)

variable {L B R : Type} [Semiring R]

private def fiber (A : Automaton (L × Bool) B) (w : L → Bool → R) (t : Term L B) (q : A.State) : R :=
  ∑ z : t.Marking, if A.eval (t.marked z) = q then t.markingWeight w z else 0

private lemma map_lookup {Q : Type} [DecidableEq Q] (l : List Q) (q : Q) (hq : q ∈ l)
    (f : Q → R) : ((l.map f)[l.idxOf q]?).getD 0 = f q := by
  rw [List.getElem?_map,List.getElem?_idxOf hq]
  rfl

theorem weightTable_state (A : Automaton (L × Bool) B) (w : L → Bool → R)
    (t : Term L B) (q : A.State) :
    ((A.weightTable w t)[A.states.idxOf q]?).getD 0 = fiber A w t q := by
  letI : Fintype A.State := Fintype.ofList A.states A.complete
  have keys : A.states.toFinset = Finset.univ := by ext x; simp [A.complete x]
  induction t generalizing q with
  | leaf a =>
    rw [weightTable,map_lookup _ _ (A.complete q)]
    change _ = ∑ z : Bool, if A.atLeaf (a,z) = q then w a z else 0
    simp [Fintype.sum_bool,add_comm]
  | node b l r il ir =>
    rw [weightTable,map_lookup _ _ (A.complete q)]
    simp_rw [il,ir]
    rw [keys]
    change _ = ∑ p : l.Marking × r.Marking,
      if A.atNode b (A.eval (l.marked p.1)) (A.eval (r.marked p.2)) = q
        then l.markingWeight w p.1 * r.markingWeight w p.2 else 0
    rw [Fintype.sum_prod_type]
    exact merge_fibers (fun x => A.eval (l.marked x)) (fun y => A.eval (r.marked y))
      (l.markingWeight w) (r.markingWeight w) (A.atNode b) q

/-- The materialized state tables give the semiring sum over all accepted leaf assignments.
Taking all leaf weights equal to one in the naturals counts assignments exactly. -/
theorem weightedTotal_eq (A : Automaton (L × Bool) B) (w : L → Bool → R) (t : Term L B) :
    A.weightedTotal w t =
      ∑ z : t.Marking, if A.accept (A.eval (t.marked z)) then t.markingWeight w z else 0 := by
  letI : Fintype A.State := Fintype.ofList A.states A.complete
  have keys : A.states.toFinset = Finset.univ := by ext x; simp [A.complete x]
  unfold weightedTotal
  simp_rw [weightTable_state]
  rw [keys]
  let key := fun z : t.Marking => A.eval (t.marked z)
  calc
    _ = ∑ q, ∑ z : t.Marking, if key z = q then
           (if A.accept q then t.markingWeight w z else 0) else 0 := by
      apply Finset.sum_congr rfl; intro q _
      cases h : A.accept q <;> simp [h,fiber,key]
    _ = _ := sum_fibers key _

end Automaton
end BinaryTreeAutomata

end WeightedTreeAutomata

section WeightedTreeAutomatonOptima

-- WeightedTreeAutomatonOptima
namespace BinaryTreeAutomata
namespace Optimum

private theorem hom_sum {α : Type} (S : Finset α) (v : α → ℕ) (c : ℤ) (hs : S.Nonempty) :
    (∑ z ∈ S, value c 1 (v z)) = value c S.card (S.sup v) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hs
  | @insert x s hx ih =>
    by_cases h : s.Nonempty
    · rw [Finset.sum_insert hx, ih h, Finset.card_insert_of_notMem hx, Finset.sup_insert]
      change choose (.value c 1 (v x)) (.value c s.card (s.sup v)) = _
      simp [choose,Nat.add_comm]
    · have he := Finset.not_nonempty_iff_eq_empty.mp h
      subst s
      simp

private theorem absorb_sum {α : Type} (S : Finset α) (w : α → ℤ) (v : α → ℕ) (c : ℤ) (n k : ℕ)
    (h : ∀ z ∈ S, c < w z) :
    value c n k + (∑ z ∈ S, value (w z) 1 (v z)) = value c n k := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [Finset.sum_insert hx,← add_assoc]
    have hc := h x (by simp)
    have hm : value c n k + value (w x) 1 (v x) = value c n k := by
      change choose _ _ = _
      simp [choose,hc]
    rw [hm]
    exact ih (fun z hz => h z (by simp [hz]))

/-- A finite nonempty family with known minimum cost has exactly its true optimum multiplicity
and the largest secondary key of a minimizing witness. -/
theorem sum_minimizers {α : Type} (S : Finset α) (w : α → ℤ) (v : α → ℕ) (c : ℤ)
    (lower : ∀ z ∈ S, c ≤ w z) (hit : ∃ z ∈ S, w z = c) :
    (∑ z ∈ S, value (w z) 1 (v z)) =
      value c (S.filter (fun z => w z = c)).card ((S.filter (fun z => w z = c)).sup v) := by
  classical
  let W := S.filter (fun z => w z = c)
  have hn : W.Nonempty := by
    obtain ⟨z,hz,he⟩ := hit
    exact ⟨z,Finset.mem_filter.mpr ⟨hz,he⟩⟩
  have he : (∑ z ∈ W, value (w z) 1 (v z)) = value c W.card (W.sup v) := by
    rw [← hom_sum W v c hn]
    apply Finset.sum_congr rfl
    intro z hz
    rw [(Finset.mem_filter.mp hz).2]
  rw [← Finset.sum_filter_add_sum_filter_not S (fun z => w z = c), he]
  apply absorb_sum
  intro z hz
  obtain ⟨hz,hn⟩ := Finset.mem_filter.mp hz
  exact lt_of_le_of_ne (lower z hz) (Ne.symm hn)

end Optimum

namespace Term

variable {L B : Type}

theorem marking_optimum (w : L → Bool → ℤ × ℕ) (t : Term L B) (z : t.Marking) :
    t.markingWeight (fun a b => Optimum.value (w a b).1 1 (w a b).2) z =
      Optimum.value (t.scores w z).1 1 (t.scores w z).2 := by
  induction t with
  | leaf => rfl
  | node b l r il ir =>
    simp only [markingWeight,il,ir,scores]
    change Optimum.value (_+_) (1*1) (_+_) = _
    rfl

end Term

namespace Automaton

/-- The same tables compute the optimum and its exact multiplicity for signed costs.
The last field can select an optimal witness when markings carry distinct secondary keys. -/
theorem weighted_optimum {L B : Type} (A : Automaton (L × Bool) B)
    (w : L → Bool → ℤ × ℕ) (t : Term L B) (c : ℤ)
    (lower : ∀ z : t.Marking, A.accept (A.eval (t.marked z)) = true → c ≤ (t.scores w z).1)
    (hit : ∃ z : t.Marking, A.accept (A.eval (t.marked z)) = true ∧ (t.scores w z).1 = c) :
    let best := Finset.univ.filter (fun z : t.Marking =>
      A.accept (A.eval (t.marked z)) = true ∧ (t.scores w z).1 = c)
    A.weightedTotal (fun a b => Optimum.value (w a b).1 1 (w a b).2) t =
      Optimum.value c best.card (best.sup fun z => (t.scores w z).2) := by
  classical
  dsimp only
  rw [weightedTotal_eq]
  simp_rw [Term.marking_optimum]
  let valid := Finset.univ.filter (fun z : t.Marking => A.accept (A.eval (t.marked z)) = true)
  have h := Optimum.sum_minimizers valid (fun z => (t.scores w z).1) (fun z => (t.scores w z).2) c
    (fun z hz => lower z (Finset.mem_filter.mp hz).2) (by simpa [valid] using hit)
  rw [← Finset.sum_filter]
  simpa [valid,Finset.filter_filter] using h

end Automaton
end BinaryTreeAutomata

end WeightedTreeAutomatonOptima

section CourcelleTableBitLengths

-- CourcelleTableBitLengths
namespace MetricMSO.Compiled
open BinaryTreeAutomata
open ExponomialAssortment.FPTAS (encodeNat encodeInt)

private def budget : Term Leaf Rows → ℕ
  | .leaf l => l.weight.natAbs.size + l.key.size + 1
  | .node _ l r => budget l + budget r + 1

private lemma budget_le_length (t : Term Leaf Rows) : budget t ≤ (encodeTerm t).length := by
  induction t with
  | leaf l =>
    simp only [budget,encodeTerm,encodeNat,encodeInt,List.length_cons,List.length_append,
      List.length_replicate,List.length_singleton,Nat.size_eq_bits_len]
    omega
  | node tab l r ih ij =>
    simp only [encodeTerm,budget,List.length_cons,List.length_append]
    omega

private lemma add_bits {x y a b : ℕ} (hx : x.size ≤ a) (hy : y.size ≤ b) :
    (x+y).size ≤ a+b+1 := by
  apply Nat.size_le.mpr
  have ha : 2^a ≤ 2^(a+b) := Nat.pow_le_pow_right (by decide) (by omega)
  have hb : 2^b ≤ 2^(a+b) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ]
  have := (Nat.size_le.mp hx).trans_le ha
  have := (Nat.size_le.mp hy).trans_le hb
  omega

private lemma scores_bits (m : Bool) (t : Term Leaf Rows) (z : t.Marking) :
    (t.scores (leafScores m) z).1.natAbs.size ≤ budget t ∧
    (t.scores (leafScores m) z).2.size ≤ budget t := by
  induction t with
  | leaf l =>
    change (leafScores m l z).1.natAbs.size ≤ _ ∧ (leafScores m l z).2.size ≤ _
    cases z <;> cases m <;> simp [leafScores,objective,budget] <;> omega
  | node tab l r il ir =>
    rcases z with ⟨x,y⟩
    obtain ⟨hc,hk⟩ := il x
    obtain ⟨hd,hj⟩ := ir y
    constructor
    · apply (Nat.size_le_size (Int.natAbs_add_le _ _)).trans (add_bits hc hd)
    · exact add_bits hk hj

private lemma marking_count (t : Term Leaf Rows) : Fintype.card t.Marking ≤ 2^(budget t) := by
  induction t with
  | leaf l =>
    change Fintype.card Bool ≤ _
    rw [Fintype.card_bool]
    have hh : 2^1 ≤ 2^(budget (.leaf l)) := Nat.pow_le_pow_right (by decide) (by simp [budget])
    simpa using hh
  | node tab l r il ir =>
    change Fintype.card (l.Marking × r.Marking) ≤ _
    rw [Fintype.card_prod]
    exact (Nat.mul_le_mul il ir).trans (by simp [budget,pow_add])

private def Small (b s : ℕ) : Optimum → Prop
  | .impossible => True
  | .value c n k => c.natAbs.size ≤ b ∧ n ≤ s ∧ k.size ≤ b

private lemma small_sum {α : Type} (s : Finset α) (f : α → ℤ × ℕ) (b : ℕ)
    (h : ∀ x ∈ s, (f x).1.natAbs.size ≤ b ∧ (f x).2.size ≤ b) :
    Small b s.card (∑ z ∈ s, Optimum.value (f z).1 1 (f z).2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.card_empty,Finset.sum_empty]; trivial
  | @insert x s hx ih =>
    have hs := ih (fun z hz => h z (Finset.mem_insert_of_mem hz))
    obtain ⟨hc,hk⟩ := h x (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert hx,Finset.card_insert_of_notMem hx]
    generalize he : (∑ z ∈ s, Optimum.value (f z).1 1 (f z).2) = o at hs ⊢
    cases o with
    | impossible => exact ⟨hc,by omega,hk⟩
    | value d n j =>
      obtain ⟨hd,hn,hj⟩ := hs
      change Small b _ (Optimum.choose _ (.value d n j))
      simp only [Optimum.choose]
      split_ifs <;> simp only [Small]
      · exact ⟨hc,by omega,hk⟩
      · exact ⟨hd,by omega,hj⟩
      · refine ⟨hc,by omega,?_⟩
        rcases le_total (f x).2 j with h|h
        · simpa [max_eq_right h] using hj
        · simpa [max_eq_left h] using hk

/-- Every partial aggregate over distinct markings, including every state-table entry,
uses at most the encoded subtree length in cost and witness bits and one more count bit. -/
theorem aggregate_bit_lengths (m : Bool) (t : Term Leaf Rows) (s : Finset t.Marking)
    (c : ℤ) (n k : ℕ)
    (hval : (∑ z ∈ s, Optimum.value (t.scores (leafScores m) z).1 1
      (t.scores (leafScores m) z).2) = .value c n k) :
    c.natAbs.size ≤ (encodeTerm t).length ∧ n.size ≤ (encodeTerm t).length+1 ∧
      k.size ≤ (encodeTerm t).length := by
  have h := small_sum s (t.scores (leafScores m)) (budget t) (fun z _ => scores_bits m t z)
  rw [hval] at h
  obtain ⟨hc,hn,hk⟩ := h
  have hlen := budget_le_length t
  have cnt := hn.trans (s.card_le_univ.trans (marking_count t))
  have bn := Nat.size_le_size cnt
  rw [Nat.size_pow] at bn
  exact ⟨hc.trans hlen,by omega,hk.trans hlen⟩

/-- Apply the bit bound directly to the materialized dynamic program at an arbitrary state. -/
theorem table_bit_lengths (p : Model) (m : Bool) (t : Term Leaf Rows) (q : p.automaton.State)
    (c : ℤ) (n k : ℕ)
    (hv : ((p.automaton.weightTable (fun a b => Optimum.value (leafScores m a b).1 1
      (leafScores m a b).2) t)[p.automaton.states.idxOf q]?).getD 0 = .value c n k) :
    c.natAbs.size ≤ (encodeTerm t).length ∧ n.size ≤ (encodeTerm t).length+1 ∧
      k.size ≤ (encodeTerm t).length := by
  classical
  rw [Automaton.weightTable_state] at hv
  change (∑ z : t.Marking, if p.automaton.eval (t.marked z) = q then
    t.markingWeight _ z else 0) = _ at hv
  simp_rw [Term.marking_optimum] at hv
  rw [← Finset.sum_filter] at hv
  exact aggregate_bit_lengths m t _ c n k hv

end MetricMSO.Compiled

end CourcelleTableBitLengths

section CourcelleTransitionMachine

-- CourcelleTransitionMachine
namespace MetricMSO.Compiled
open BinaryTreeAutomata ExponomialAssortment.FPTAS
open HMBinPacking (OutputsWithin)
open scoped Classical
noncomputable section

private abbrev scores (m : Bool) := fun a b =>
  Optimum.value (leafScores m a b).1 1 (leafScores m a b).2

private abbrev cell (p : Model) (m : Bool) (t : Term Leaf Rows) (q : p.automaton.State) :=
  ((p.automaton.weightTable (scores m) t)[p.automaton.states.idxOf q]?).getD 0

private def pairs (p : Model) (b : Rows) (q : p.automaton.State) :=
  let P := p.automaton.states.toFinset
  (P ×ˢ P).filter fun x => p.automaton.atNode b x.1 x.2 = q

/-- Child-state pairs contributing to one parent state, each present once. -/
def transitionData (p : Model) (m : Bool) (b : Rows) (l r : Term Leaf Rows) (q : p.automaton.State) :=
  (pairs p b q).toList.map fun x => (cell p m l x.1,cell p m r x.2)

private theorem map_lookup {Q R : Type} [DecidableEq Q] [Zero R] (xs : List Q) (q : Q)
    (hq : q∈xs) (v : Q → R) : ((xs.map v)[xs.idxOf q]?).getD 0 = v q := by
  rw [List.getElem?_map,List.getElem?_idxOf hq]; rfl

private theorem row_sum (p : Model) (m : Bool) (b : Rows) (l r : Term Leaf Rows) (q : p.automaton.State) :
    ((transitionData p m b l r q).map (fun x => x.1*x.2)).sum = cell p m (.node b l r) q := by
  let P := p.automaton.states.toFinset
  rw [show cell p m (.node b l r) q =
    ∑ x ∈ P, ∑ y ∈ P, if p.automaton.atNode b x y = q then cell p m l x * cell p m r y else 0 by
      unfold cell
      rw [Automaton.weightTable,map_lookup _ _ (p.automaton.complete q)]]
  simp only [transitionData,List.map_map,Function.comp_def]
  rw [Finset.sum_map_toList]
  simp only [pairs,P,Finset.sum_filter,Finset.sum_product]

theorem cell_length (p : Model) (m : Bool) (t : Term Leaf Rows) (q : p.automaton.State) :
    (Optimum.binaryCode (cell p m t q)).length ≤ 5*(encodeTerm t).length+13 := by
  cases h : cell p m t q with
  | impossible => change 11 ≤ _; omega
  | value c n k =>
    obtain ⟨hc,hn,hk⟩ := table_bit_lengths p m t q c n k h
    rw [Optimum.binaryCode_value_length]; omega

private theorem list_length (xs : List (Optimum × Optimum)) (a b : ℕ)
    (h : ∀ x ∈ xs, (Optimum.binaryCode x.1).length ≤ a ∧ (Optimum.binaryCode x.2).length ≤ b) :
    (Optimum.rowInput xs).length ≤ 1+xs.length*(4*a+2*b+4) := by
  induction xs with
  | nil => simp [Optimum.rowInput,BinaryDelimitedList.encode]
  | cons x xs ih =>
    obtain ⟨hl,hr⟩ := h x (by simp)
    have hh := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [Optimum.rowInput,BinaryDelimitedList.encode,List.length_cons,OAI.ExactQuantumFactoring.BitStackProgram.prodCode,
      OAI.ExactQuantumFactoring.BitStackProgram.pairBits_length,Nat.add_mul,one_mul]
    simp only [Optimum.rowInput] at hh
    omega

private theorem row_length (p : Model) (m : Bool) (b : Rows) (l r : Term Leaf Rows) (q : p.automaton.State) :
    (Optimum.rowInput (transitionData p m b l r q)).length ≤
      1+(p.maxState+1)^2*(20*(encodeTerm l).length+10*(encodeTerm r).length+82) := by
  let X := transitionData p m b l r q
  let a := 5*(encodeTerm l).length+13
  let d := 5*(encodeTerm r).length+13
  have bound (x) (hx : x∈X) : (Optimum.binaryCode x.1).length ≤ a ∧ (Optimum.binaryCode x.2).length ≤ d := by
    obtain ⟨pair,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨cell_length _ _ _ _,cell_length _ _ _ _⟩
  have count : X.length ≤ (p.maxState+1)^2 := by
    simp only [X,transitionData,List.length_map,Finset.length_toList,pairs]
    apply (Finset.card_filter_le _ _).trans
    rw [Finset.card_product,pow_two]
    exact Nat.mul_le_mul ((List.toFinset_card_le _).trans_eq List.length_finRange)
      ((List.toFinset_card_le _).trans_eq List.length_finRange)
  apply (list_length X a d bound).trans
  have coeff : 4*a+2*d+4 = 20*(encodeTerm l).length+10*(encodeTerm r).length+82 := by dsimp [a,d]; ring
  rw [coeff]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ count) 1

/-- Given the contributing child records for a transition, one binary machine computes
the entire parent cell, with a polynomial bound in the state count and subtree bit lengths. -/
theorem transition_cell_machine :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (time : Polynomial ℕ), ∀ (p : Model) (m : Bool)
      (b : Rows) (l r : Term Leaf Rows) (q : p.automaton.State),
      OutputsWithin M (Optimum.rowInput (transitionData p m b l r q))
        (Optimum.binaryCode (cell p m (.node b l r) q))
        (time.eval (1+(p.maxState+1)^2*(20*(encodeTerm l).length+10*(encodeTerm r).length+82))+1) := by
  obtain ⟨M,time,run⟩ := Optimum.contraction_machine
  refine ⟨M,time,?_⟩
  intro p m b l r q
  obtain ⟨h⟩ := run (transitionData p m b l r q)
  rw [row_sum] at h
  exact ⟨⟨⟨h.steps,h.evals_in_steps⟩,h.steps_le_m.trans (Nat.add_le_add_right
    (OAI.ExactQuantumFactoring.BitStackProgram.Procedure.eval_nat_mono time (row_length p m b l r q)) 1)⟩⟩

/-- Compute all parent states, in the model's state order. The delimited input
contains the contributing pair records for each state; the output is the complete
weighted dynamic-programming table at that node. -/
theorem transition_table_machine :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (time : Polynomial ℕ), ∀ (p : Model) (m : Bool)
      (b : Rows) (l r : Term Leaf Rows),
      let rows := p.automaton.states.map (transitionData p m b l r)
      let bound := 1+(p.maxState+1)*(2*(1+(p.maxState+1)^2*
        (20*(encodeTerm l).length+10*(encodeTerm r).length+82))+2)
      OutputsWithin M (BinaryDelimitedList.encode Optimum.rowInput rows)
        (BinaryDelimitedList.encode Optimum.binaryCode (p.automaton.weightTable (scores m) (.node b l r)))
        (time.eval bound+1) := by
  let program := BinaryDelimitedList.mapP Optimum.rowInput Optimum.binaryCode [] .impossible
    Optimum.contractionProcedure 11 Optimum.contraction_length
  obtain ⟨M,hm⟩ := BinaryTM2.run_bitstack_procedure program
  refine ⟨M,program.bound,?_⟩
  intro p m b l r
  let g := transitionData p m b l r
  let rows := p.automaton.states.map g
  obtain ⟨h⟩ := hm rows
  have value : rows.map (fun xs => (xs.map (fun x => x.1*x.2)).sum) =
      p.automaton.weightTable (scores m) (.node b l r) := by
    rw [show p.automaton.weightTable (scores m) (.node b l r) =
      p.automaton.states.map (cell p m (.node b l r)) by
        unfold cell; rw [Automaton.weightTable]; apply List.map_congr_left
        intro q mem; symm; apply map_lookup (R:=Optimum) _ _ mem]
    simp only [rows,List.map_map,Function.comp_def,g,row_sum]
  let maxrow := 1+(p.maxState+1)^2*(20*(encodeTerm l).length+10*(encodeTerm r).length+82)
  have lim (x) (hx : x∈rows) : (Optimum.rowInput x).length ≤ maxrow := by
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx; exact row_length p m b l r q
  have len := BinaryDelimitedList.encode_length_le Optimum.rowInput rows maxrow lim
  have count : rows.length = p.maxState+1 := calc
    (p.automaton.states.map g).length = p.automaton.states.length := List.length_map g
    _ = _ := List.length_finRange
  rw [count] at len
  rw [← value]
  exact ⟨⟨⟨h.steps,h.evals_in_steps⟩,h.steps_le_m.trans (Nat.add_le_add_right
    (OAI.ExactQuantumFactoring.BitStackProgram.Procedure.eval_nat_mono program.bound len) 1)⟩⟩

/-- Follow child indices in a serialized weighted model, with false selecting the left child. -/
def subtreeAt : List Bool → Term Leaf Rows → Option (Term Leaf Rows)
  | [], t => some t
  | _::_, .leaf _ => none
  | false::path, .node _ l _ => subtreeAt path l
  | true::path, .node _ _ r => subtreeAt path r

private theorem subtree_length (path : List Bool) (root found : Term Leaf Rows)
    (ok : subtreeAt path root = some found) : (encodeTerm found).length ≤ (encodeTerm root).length := by
  induction path generalizing root with
  | nil => change some root = some found at ok; cases ok; rfl
  | cons b path ih =>
    cases root with
    | leaf u => cases b <;> contradiction
    | node op l r =>
      cases b
      · exact (ih l ok).trans (by simp [encodeTerm] <;> omega)
      · exact (ih r ok).trans (by simp [encodeTerm] <;> omega)

private theorem model_geometry (p : Model) (task : Task) :
    p.maxState ≤ (p.encode task).length ∧ (encodeTerm p.tree).length ≤ (p.encode task).length := by
  change _ ≤ (ExponomialAssortment.FPTAS.encodeNat task.index ++
    (List.replicate p.maxState true ++ [false]) ++ (List.replicate p.witnessLength true ++ [false]) ++
    ExponomialAssortment.FPTAS.encodeNat p.final.length ++ p.final ++ encodeTerm p.tree).length ∧ _ ≤ _
  simp only [Model.encode,List.length_append,List.length_replicate,List.length_singleton]; omega

private noncomputable def nodeBudget : Polynomial ℕ :=
  let X := Polynomial.X
  1+(X+1)*(2*(1+(X+1)^2*(30*X+82))+2)

/-- A single polynomial in the original model's bit length bounds the actual table machine
at every node. Its input for that node consists of the contributing child records. -/
theorem transition_subtree_machine :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (t : Polynomial ℕ), ∀ (task : Task) (p : Model)
      (m : Bool) (path : List Bool) (b : Rows) (l r : Term Leaf Rows), subtreeAt path p.tree = some (.node b l r) →
      OutputsWithin M (BinaryDelimitedList.encode Optimum.rowInput (p.automaton.states.map (transitionData p m b l r)))
        (BinaryDelimitedList.encode Optimum.binaryCode (p.automaton.weightTable (scores m) (.node b l r)))
        (t.eval (p.encode task).length+1) := by
  obtain ⟨M,time,run⟩ := transition_table_machine
  refine ⟨M,time.comp nodeBudget,?_⟩
  intro task p m path b l r found
  let N := (p.encode task).length
  obtain ⟨hs,ht⟩ := model_geometry p task
  change p.maxState≤N at hs
  have len := (subtree_length path p.tree _ found).trans ht
  have hl : (encodeTerm l).length ≤ N := by
    apply le_trans _ len; simp [encodeTerm] <;> omega
  have hr : (encodeTerm r).length ≤ N := by
    apply le_trans _ len; simp [encodeTerm] <;> omega
  obtain ⟨h⟩ := run p m b l r
  refine ⟨⟨⟨h.steps,h.evals_in_steps⟩,h.steps_le_m.trans ?_⟩⟩
  rw [Polynomial.eval_comp]
  apply Nat.add_le_add_right
  apply OAI.ExactQuantumFactoring.BitStackProgram.Procedure.eval_nat_mono
  simp only [nodeBudget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_one,Polynomial.eval_pow,Polynomial.eval_ofNat]
  change 1+_ ≤ 1+(N+1)*(2*(1+(N+1)^2*(30*N+82))+2)
  have sizes : 20*(encodeTerm l).length+10*(encodeTerm r).length+82 ≤ 30*N+82 := by omega
  gcongr

end
end MetricMSO.Compiled

end CourcelleTransitionMachine

section CourcelleTreeTables

-- CourcelleTreeTables
namespace MetricMSO.Compiled.Eval
open BinaryTreeAutomata OAI.ExactQuantumFactoring.BitStackProgram
open ExponomialAssortment.FPTAS (encodeNat encodeInt)

def leafTable (weighted maximize : Bool) (s : ℕ) (l : Leaf) : Table :=
  (List.range (s+1)).map fun q => scoreAt weighted maximize s q l

noncomputable def leafP (weighted maximize : Bool) :
    Procedure (prodCode unaryCode leafWire) tableCode (fun x => leafTable weighted maximize x.1 x.2) := by
  let e := prodCode unaryCode leafWire
  let n := Procedure.first unaryCode leafWire
  let ctx := Procedure.first e Nat.bits
  let idx := Procedure.second e Nat.bits
  let l := (Procedure.second unaryCode leafWire).comp ctx
  let item := (scoreP weighted maximize).comp ((n.comp ctx).pair (idx.pair l))
  exact BinaryDelimitedList.rangeIn (Procedure.unarySuccessor.comp n) item

def evalTable (v m : Bool) (s : ℕ) : Term Leaf Rows → Table
  | .leaf l => leafTable v m s l
  | .node b l r => nodeTable (s,b,evalTable v m s l,evalTable v m s r)

def weights (v m : Bool) (l : Leaf) (b : Bool) : Optimum :=
  if v then .value (leafScores m l b).1 1 (leafScores m l b).2 else 1

theorem calc_correct (p : Model) (v m : Bool) (t : Term Leaf Rows) :
    evalTable v m p.maxState t = p.automaton.weightTable (weights v m) t := by
  induction t with
  | leaf l =>
    rw [evalTable,leafTable,indexedMap,Automaton.weightTable]
    apply List.map_congr_left; intro q _
    cases v <;> simp [Model.automaton,scoreAt,weights,leafScores,Fin.ext_iff] <;> rfl
  | node b l r il ir => rw [evalTable,il,ir,node_correct]

private def clearTree : Term Leaf Rows → Term Leaf Rows
  | .leaf l => .leaf {l with weight := 0, key := 0}
  | .node b l r => .node b (clearTree l) (clearTree r)

private theorem clear_calc (s : ℕ) (m : Bool) (t : Term Leaf Rows) :
    evalTable false m s t = evalTable true m s (clearTree t) := by
  induction t with
  | leaf l =>
    unfold clearTree evalTable leafTable
    apply List.map_congr_left; intro q _
    cases m <;> simp [scoreAt,objective]
  | node b l r ih ij => simp only [clearTree,evalTable,ih,ij]

private theorem clear_size (t : Term Leaf Rows) : (encodeTerm (clearTree t)).length ≤ (encodeTerm t).length := by
  induction t with
  | leaf l => simp [clearTree,encodeTerm,encodeNat,encodeInt] <;> omega
  | node tab l r ih ij => simp only [clearTree,encodeTerm,List.length_cons,List.length_append]; omega

private theorem calc_cell (p : Model) (m : Bool) (t : Term Leaf Rows) (x : Optimum)
    (hx : x ∈ evalTable true m p.maxState t) :
    (Optimum.binaryCode x).length ≤ 5*(encodeTerm t).length+13 := by
  rw [calc_correct] at hx
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hx
  have len : (p.automaton.weightTable (weights true m) t).length = p.maxState+1 := by
    cases t <;> simp [Automaton.weightTable,Model.automaton]
  let q : Fin (p.maxState+1) := ⟨i,len ▸ hi⟩
  let idx := @List.idxOf (Fin (p.maxState+1)) (@instBEqOfDecidableEq (Fin _) p.automaton.decState) q (List.finRange _)
  have h : (Optimum.binaryCode (((p.automaton.weightTable (weights true m) t)[idx]?).getD 0)).length ≤
      5*(encodeTerm t).length+13 := cell_length p m t q
  rw [show idx = i from modelIndex p q,List.getElem?_eq_getElem hi] at h
  simpa [he] using h

theorem table_bound (s : ℕ) (v m : Bool) (t : Term Leaf Rows) :
    (tableCode (evalTable v m s t)).length ≤ 1+(s+1)*(2*(5*(encodeTerm t).length+13)+2) := by
  let p : Model := ⟨s,t,[],0⟩
  have len : (evalTable v m s t).length = s+1 := by
    cases t <;> simp [evalTable,leafTable,nodeTable]
  have h := BinaryDelimitedList.encode_length_le Optimum.binaryCode (evalTable v m s t)
    (5*(encodeTerm t).length+13) (by
      intro x hx
      cases v with
      | true => exact calc_cell p m t x hx
      | false =>
        rw [clear_calc] at hx
        have h := calc_cell p m (clearTree t) x hx
        have hs := clear_size t
        omega)
  simpa [len,Nat.add_comm,Nat.mul_comm,Nat.add_left_comm] using h

end MetricMSO.Compiled.Eval

end CourcelleTreeTables

section BinaryTapeFold

-- BinaryTapeFold
namespace BinaryDelimitedList
open OAI.ExactQuantumFactoring.BitStackProgram
variable {A C D X : Type}

private abbrev foldCode (ec : C → Word) (ea : A → Word) (ed : D → Word) :=
  prodCode ec (prodCode (encode ea) ed)

private def advanceFold (f : C × A × D → D) : C × List A × D → C × List A × D
  | (c,[],a) => (c,[],a)
  | (c,x::xs,a) => (c,xs,f (c,x,a))

private noncomputable def advanceFoldP (ec : C → Word) (ea : A → Word) (ed : D → Word) (a : A)
    {f : C × A × D → D} (p : Procedure (prodCode ec (prodCode ea ed)) ed f) :
    Procedure (foldCode ec ea ed) (foldCode ec ea ed) (advanceFold f) := by
  let record := prodCode (encode ea) ed
  let ctx := Procedure.first ec record
  let pair := Procedure.second ec record
  let xs := (Procedure.first (encode ea) ed).comp pair
  let acc := (Procedure.second (encode ea) ed).comp pair
  let raw := ((Procedure.identity (id : Word → Word)).precompose (encode ea)).comp xs
  let test := Procedure.head.comp raw
  let cut := (uncons ea a).comp xs
  let item := (Procedure.first ea (encode ea)).comp cut
  let tail := (Procedure.second ea (encode ea)).comp cut
  let next := ctx.pair (tail.pair (p.comp (ctx.pair (item.pair acc))))
  exact (Procedure.conditional test next (Procedure.identity (foldCode ec ea ed))).congrFun
    (by rintro ⟨c,(_|⟨x,xs⟩),d⟩ <;> rfl)

private theorem fold_iter (f : C × A × D → D) (i : ℕ) (c : C) (xs : List A) (a : D) :
    (advanceFold f)^[i] (c,xs,a) =
    (c,xs.drop i,(xs.take i).foldl (fun r x => f (c,x,r)) a) := by
  induction i generalizing xs a with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil => simpa [advanceFold] using ih [] a
    | cons x xs => simpa [advanceFold] using ih xs (f (c,x,a))

theorem encode_drop_length (e : A → Word) (xs : List A) (i : ℕ) :
    (encode e (xs.drop i)).length ≤ (encode e xs).length := by
  induction i generalizing xs with
  | zero => simp
  | succ i ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      exact (ih xs).trans (by simp [encode,pairBits_length]; omega)

/-- Fold a parsed list on an actual binary tape. A polynomial bound on the encoded
accumulator is required only for prefixes of the supplied, valid input. -/
noncomputable def foldInput {ex : X → Word} (ec : C → Word) (ea : A → Word) (ed : D → Word)
    (a : A) {f : C × A × D → D} (p : Procedure (prodCode ec (prodCode ea ed)) ed f)
    {c : X → C} {items : X → List A} {start : X → D} {fuel : X → ℕ}
    (ctx : Procedure ex ec c) (tokens : Procedure ex (encode ea) items)
    (initial : Procedure ex ed start) (driver : Procedure ex unaryCode fuel)
    (enough : ∀ x, (items x).length ≤ fuel x)
    (R : Polynomial ℕ) (size : ∀ x i, i≤fuel x →
      (ed (((items x).take i).foldl (fun r t => f (c x,t,r)) (start x))).length ≤
      R.eval (fuel x+(foldCode ec ea ed (c x,items x,start x)).length)) :
    Procedure ex ed (fun x => (items x).foldl (fun r t => f (c x,t,r)) (start x)) := by
  let setup := ctx.pair (tokens.pair initial)
  let Q := Polynomial.X+R
  have growth (x : X) (i : ℕ) (hi : i≤fuel x) :
      (foldCode ec ea ed ((advanceFold f)^[i] (c x,items x,start x))).length ≤
      Q.eval (fuel x+(foldCode ec ea ed (c x,items x,start x)).length) := by
    rw [fold_iter]
    have hd := encode_drop_length ea (items x) i
    have ha := size x i hi
    simp only [foldCode,prodCode,pairBits_length,Q,Polynomial.eval_add,Polynomial.eval_X] at *
    omega
  let loop := Procedure.runLoop driver setup (advanceFoldP ec ea ed a p) Q growth
  let acc := (Procedure.second (encode ea) ed).comp (Procedure.second ec (prodCode (encode ea) ed))
  exact (acc.comp loop).congrFun (fun x => by simp [Function.comp_def,fold_iter,List.take_of_length_le (enough x)])

end BinaryDelimitedList

end BinaryTapeFold

section CourcelleTreeStack

-- CourcelleTreeStack
namespace MetricMSO.Compiled.Eval
open BinaryTreeAutomata OAI.ExactQuantumFactoring.BitStackProgram
open MetricMSO.Archive

abbrev Stack := List Table
abbrev stackCode := BinaryDelimitedList.encode tableCode

def pushToken (v m : Bool) (s : ℕ) (u : Token) (st : Stack) : Stack :=
  match u with
  | .inl l => leafTable v m s l :: st
  | .inr b => nodeTable (s,b,st.headD [],st.tail.headD []) :: st.tail.tail

private abbrev leafBranch := prodCode unaryCode (prodCode leafWire stackCode)
private abbrev nodeBranch := prodCode unaryCode (prodCode matrixCode stackCode)
private abbrev tokenBranch := prodCode unaryCode (prodCode tokenCode stackCode)

noncomputable def pushP (v m : Bool) : Procedure tokenBranch stackCode
    (fun z => pushToken v m z.1 z.2.1 z.2.2) := by
  let nL := Procedure.first unaryCode (prodCode leafWire stackCode)
  let rL := Procedure.second unaryCode (prodCode leafWire stackCode)
  let l := (Procedure.first leafWire stackCode).comp rL
  let pile := (Procedure.second leafWire stackCode).comp rL
  let insert := BinaryDelimitedList.cons tableCode
  let left := insert.comp (((leafP v m).comp (nL.pair l)).pair pile)
  let nN := Procedure.first unaryCode (prodCode matrixCode stackCode)
  let rN := Procedure.second unaryCode (prodCode matrixCode stackCode)
  let b := (Procedure.first matrixCode stackCode).comp rN
  let st := (Procedure.second matrixCode stackCode).comp rN
  let pop := BinaryDelimitedList.uncons tableCode []
  let top := (Procedure.first tableCode stackCode).comp pop
  let tail := (Procedure.second tableCode stackCode).comp pop
  let next := tail.comp st
  let node := nodeP.comp (nN.pair (b.pair ((top.comp st).pair (top.comp next))))
  let right := insert.comp (node.pair (tail.comp next))
  let n := Procedure.first unaryCode (prodCode tokenCode stackCode)
  let rest := Procedure.second unaryCode (prodCode tokenCode stackCode)
  let tok := (Procedure.first tokenCode stackCode).comp rest
  let stk := (Procedure.second tokenCode stackCode).comp rest
  let raw := ((Procedure.identity (id : Word → Word)).precompose tokenCode).comp tok
  let label := Procedure.head.comp raw
  let body := Procedure.tail.comp raw
  let payload := n.pair (body.pair stk)
  let data := (Procedure.cons.comp (label.pair ((Procedure.identity (id : Word → Word)).precompose
    (prodCode unaryCode (prodCode (id : Word → Word) stackCode)) |>.comp payload)))
  let view : ℕ × Token × Stack → (ℕ × Leaf × Stack) ⊕ (ℕ × Rows × Stack) :=
    fun z => match z.2.1 with | .inl a => .inl (z.1,a,z.2.2) | .inr b => .inr (z.1,b,z.2.2)
  let send : Procedure tokenBranch (caseCode leafBranch nodeBranch) view :=
    data.result (by rintro ⟨s,(a|b),st⟩ <;> rfl)
  exact ((caseProcedure left right).comp send).congrFun (by rintro ⟨s,(a|b),st⟩ <;> rfl)

theorem post_leaf (a : Leaf) : post (.leaf a) = [.inl a] := rfl
theorem post_node (b : Rows) (l r : Term Leaf Rows) :
    post (.node b l r) = post r ++ post l ++ [.inr b] := by simp [post,preorder,List.append_assoc]

private abbrev applyToken (v m : Bool) (s : ℕ) := fun (st : Stack) (x : Token) => pushToken v m s x st

theorem fold_post (v m : Bool) (s : ℕ) (t : Term Leaf Rows) (st : Stack) :
    (post t).foldl (applyToken v m s) st = evalTable v m s t :: st := by
  induction t generalizing st with
  | leaf a => rfl
  | node b l r il ir =>
    rw [post_node,List.foldl_append,List.foldl_append,ir,il]
    rfl

private def Safe {A S : Type} (step : S → A → S) (ok : S → Prop) (xs : List A) (a : S) :=
  ∀ i, ok ((xs.take i).foldl step a)

private theorem safe_append {A S : Type} {step : S → A → S} {ok : S → Prop}
    {xs ys : List A} {a : S} (h : Safe step ok xs a) (j : Safe step ok ys (xs.foldl step a)) :
    Safe step ok (xs++ys) a := by
  intro i
  by_cases hi : i ≤ xs.length
  · simpa [List.take_append_of_le_length hi] using h i
  · rw [List.take_append,List.take_of_length_le (by omega : xs.length ≤ i),List.foldl_append]
    exact j _

private theorem safe_one {A S : Type} {step : S → A → S} {ok : S → Prop}
    {u : A} {st : S} (h : ok st) (j : ok (step st u)) :
    Safe step ok [u] st := by
  intro i; cases i with
  | zero => exact h
  | succ i => simpa using j

private abbrev Good (B : ℕ) (st : Stack) := ∀ x∈st, (tableCode x).length ≤ B

private theorem good_push {B : ℕ} {t : Table} {st : Stack} (h : (tableCode t).length ≤ B)
    (j : Good B st) : Good B (t::st) := by
  intro x hx; rcases List.mem_cons.mp hx with rfl|hx; exact h; exact j x hx

private theorem safe_post (v m : Bool) (s N : ℕ) (t : Term Leaf Rows) (st : Stack)
    (ht : (encodeTerm t).length ≤ N) (hs : Good (1+(s+1)*(2*(5*N+13)+2)) st) :
    Safe (applyToken v m s) (Good (1+(s+1)*(2*(5*N+13)+2))) (post t) st := by
  have top {u : Term Leaf Rows} (hu : (encodeTerm u).length ≤ N) :
      (tableCode (evalTable v m s u)).length ≤ 1+(s+1)*(2*(5*N+13)+2) :=
    (table_bound s v m u).trans (by gcongr)
  induction t generalizing st with
  | leaf a => rw [post_leaf]; exact safe_one hs (good_push (top ht) hs)
  | node b l r il ir =>
    have hl : (encodeTerm l).length ≤ N := by simp only [encodeTerm,List.length_cons,List.length_append] at ht; omega
    have hr : (encodeTerm r).length ≤ N := by simp only [encodeTerm,List.length_cons,List.length_append] at ht; omega
    rw [post_node]
    apply safe_append (safe_append (ir st hr hs) (by rw [fold_post]; exact il _ hl (good_push (top hr) hs)))
    rw [List.foldl_append,fold_post,fold_post]
    exact safe_one (good_push (top hl) (good_push (top hr) hs)) (good_push (top ht) hs)

private theorem stack_length (v m : Bool) (s : ℕ) (xs : List Token) (st : Stack) :
    (xs.foldl (applyToken v m s) st).length ≤ st.length+xs.length := by
  induction xs generalizing st with
  | nil => simp
  | cons x xs ih =>
    have one : (pushToken v m s x st).length ≤ st.length+1 := by
      cases x <;> simp [pushToken,List.length_tail] <;> omega
    exact (ih (pushToken v m s x st)).trans (by simp only [List.length_cons]; omega)

theorem post_length (t : Term Leaf Rows) : (post t).length ≤ (encodeTerm t).length := by
  induction t with
  | leaf a => simp [post_leaf,encodeTerm]
  | node b l r il ir => simp only [post_node,encodeTerm,List.length_append,List.length_cons,List.length_nil]; omega

/-- Interpret the full unframed tree in polynomial time on a binary stack machine.
The cost bound uses the actual bit sizes of all intermediate states on each subtree. -/
noncomputable def treeP (v m : Bool) : Procedure (prodCode unaryCode encodeTerm) tableCode
    (fun x => evalTable v m x.1 x.2) := by
  let e := prodCode unaryCode encodeTerm
  let s := Procedure.first unaryCode encodeTerm
  let t := Procedure.second unaryCode encodeTerm
  let seq := tokenize.comp t
  let raw := ((Procedure.identity (id : Word → Word)).precompose encodeTerm).comp t
  let fuel := Procedure.length.comp raw
  let R : Polynomial ℕ := 1+Polynomial.X*(2*(1+(Polynomial.X+1)*(2*(5*Polynomial.X+13)+2))+2)
  let empty := Procedure.constant e stackCode []
  let P := BinaryDelimitedList.foldInput unaryCode tokenCode stackCode (.inr []) (pushP v m)
    s seq empty fuel (fun x => post_length x.2) R (by
      rintro ⟨s,t⟩ i hi
      let st := ((post t).take i).foldl (applyToken v m s) []
      let n := (encodeTerm t).length
      let N := n+(prodCode unaryCode (prodCode (BinaryDelimitedList.encode tokenCode) stackCode)
        (s,post t,[])).length
      have hn : n ≤ N := Nat.le_add_right _ _
      have hs : s ≤ N := by simp [N,unaryCode,prodCode,pairBits_length]; omega
      have safe := safe_post v m s n t [] (le_refl _) (by simp [Good])
      have hlen : st.length ≤ n := (stack_length _ _ _ _ []).trans (by
        simp only [List.length_nil,Nat.zero_add,List.length_take]
        exact (min_le_right i _).trans (post_length t))
      have h := BinaryDelimitedList.encode_length_le tableCode st _ (safe i)
      change (stackCode st).length ≤ R.eval N
      simp only [R,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat]
      exact h.trans (by gcongr <;> omega))
  let top := (Procedure.first tableCode stackCode).comp (BinaryDelimitedList.uncons tableCode [])
  exact (top.comp P).congrFun (fun x => by
    change (((post x.2).foldl (applyToken v m x.1) []).headD []) = _
    rw [fold_post]; rfl)

end MetricMSO.Compiled.Eval

end CourcelleTreeStack

section CourcelleAcceptTable

-- CourcelleAcceptTable
namespace MetricMSO.Compiled.Eval
open BinaryTreeAutomata OAI.ExactQuantumFactoring.BitStackProgram

abbrev finalData := prodCode unaryCode (prodCode (id : Word → Word) tableCode)

private def selected (x : ℕ × Word × Table) (q : ℕ) : Optimum :=
  if (x.2.1[q]?).getD false then (x.2.2[q]?).getD .impossible else .impossible

def total (x : ℕ × Word × Table) : Optimum :=
  ((List.range (x.1+1)).map (selected x)).sum

noncomputable def totalP : Procedure finalData Optimum.binaryCode total := by
  let flagsAndTable := prodCode (id : Word → Word) tableCode
  let n := Procedure.unarySuccessor.comp (Procedure.first unaryCode flagsAndTable)
  let ctx := Procedure.first finalData Nat.bits
  let q := Procedure.second finalData Nat.bits
  let dataP := (Procedure.second unaryCode flagsAndTable).comp ctx
  let flags := (Procedure.first (id : Word → Word) tableCode).comp dataP
  let tab := (Procedure.second (id : Word → Word) tableCode).comp dataP
  let drop := (Procedure.second (id : Word → Word) (id : Word → Word)).comp
    (Header.takeDrop.comp (q.pair flags))
  let yes := Procedure.head.comp drop
  let e := prodCode finalData Nat.bits
  let val := (BinaryDelimitedList.get Optimum.binaryCode .impossible).comp (q.pair tab)
  let a := Procedure.conditional yes val (Procedure.constant e Optimum.binaryCode .impossible)
  let pair := a.pair (Procedure.constant e Optimum.binaryCode (1:Optimum))
  let P := Optimum.contractionProcedure.comp (BinaryDelimitedList.rangeIn n pair)
  exact P.congrFun (by
    rintro ⟨s,flags,t⟩
    change ((List.map _ (List.range (s+1))).map _).sum = _
    simp [Function.comp_def,total,selected,List.map_map,List.headD_eq_head?_getD,List.head?_drop]
    rfl)

theorem total_correct (p : Model) (w : Leaf → Bool → Optimum) :
    total (p.maxState,p.final,p.automaton.weightTable w p.tree) = p.automaton.weightedTotal w p.tree := by
  classical
  unfold total Automaton.weightedTotal
  rw [indexedSum]
  apply Finset.sum_congr rfl; intro q _
  let idx := @List.idxOf (Fin (p.maxState+1)) (@instBEqOfDecidableEq (Fin _) p.automaton.decState) q (List.finRange _)
  let tab := p.automaton.weightTable w p.tree
  change (if (p.final[q.val]?).getD false then (tab[q.val]?).getD 0 else 0) =
    (if (p.final[q.val]?).getD false then (tab[idx]?).getD 0 else 0)
  rw [show idx = q.val from modelIndex p q]

end MetricMSO.Compiled.Eval

end CourcelleAcceptTable

section CourcelleCompiledCorrectness

-- CourcelleCompiledCorrectness
namespace MetricMSO.Compiled

open BinaryTreeAutomata
open ExponomialAssortment.FPTAS (encodeNat encodeInt)

private theorem oneWeight {L B : Type} (t : Term L B) (z : t.Marking) :
    t.markingWeight (fun _ _ => (1:ℕ)) z = 1 := by
  induction t with
  | leaf => rfl
  | node b l r il ir => simp [Term.markingWeight,il,ir]

theorem count_eq (p : Model) : p.count = p.accepted.card := by
  unfold Model.count
  rw [Automaton.weightedTotal_eq]
  simp_rw [oneWeight]
  rw [← Finset.sum_filter]
  change (∑ _z ∈ p.accepted, (1:ℕ)) = p.accepted.card
  simp

private theorem mem_accept (p : Model) (z : p.tree.Marking) :
    z ∈ p.accepted ↔ p.automaton.accept (p.automaton.eval (p.tree.marked z)) = true := by
  simp [Model.accepted]

private theorem sign_scores {B : Type} (t : Term Leaf B) (z : t.Marking) (m : Bool) :
    t.scores (leafScores m) z =
      (objective m (t.scores (leafScores false) z).1, (t.scores (leafScores false) z).2) := by
  induction t with
  | leaf l => cases z <;> cases m <;> simp [Term.scores,leafScores,objective]
  | node b l r il ir =>
    simp only [Term.scores,il z.1,ir z.2,Prod.fst_add,Prod.snd_add]
    cases m <;> simp [objective,neg_add,add_comm] <;> rfl

private def better (m : Bool) {I : Instance} {φ : Formula} {rV rE : ℕ}
    (w : Weights I rV rE) : Set (Assignment I rV rE) :=
  {A | A ∈ Sol I φ rV rE ∧ ∀ B ∈ Sol I φ rV rE, objective m (weight w A) ≤ objective m (weight w B)}

private theorem better_false {I : Instance} {φ : Formula} {rV rE : ℕ} (w : Weights I rV rE) :
    better false (φ:=φ) w = MinSol I φ rV rE w := rfl

private theorem better_true {I : Instance} {φ : Formula} {rV rE : ℕ} (w : Weights I rV rE) :
    better true (φ:=φ) w = MaxSol I φ rV rE w := by
  ext A
  simp [better,MaxSol,objective]

private theorem empty_stats (p : Model) (m : Bool) (h : p.accepted = ∅) : p.stats m = .impossible := by
  unfold Model.stats
  rw [Automaton.weightedTotal_eq,← Finset.sum_filter]
  change (∑ z ∈ p.accepted, _) = _
  rw [h,Finset.sum_empty]
  rfl

private theorem best_data {p : Model} {I : Instance} {φ : Formula} {rV rE : ℕ} {w : Weights I rV rE}
    (e : ↥p.accepted ≃ ↥(Sol I φ rV rE))
    (keys : ∀ z, keyWord p.witnessLength (p.tree.scores (leafScores false) z.val).2 = encodeAssignment (e z).val)
    (weights : ∀ z, (p.tree.scores (leafScores false) z.val).1 = weight w (e z).val)
    (m : Bool) (hn : p.accepted.Nonempty) :
    ∃ c n k A, p.stats m = .value c n k ∧ n = (better m (φ:=φ) w).ncard ∧
      A ∈ better m (φ:=φ) w ∧ objective m c = weight w A ∧ keyWord p.witnessLength k = encodeAssignment A := by
  classical
  let sc := fun z : p.tree.Marking => (p.tree.scores (leafScores m) z).1
  let key := fun z : p.tree.Marking => (p.tree.scores (leafScores m) z).2
  obtain ⟨u,hu,low⟩ := p.accepted.exists_min_image sc hn
  let c := sc u
  let K := p.accepted.filter (fun z => sc z = c)
  have uK : u ∈ K := Finset.mem_filter.mpr ⟨hu,rfl⟩
  have eh (z : ↥p.accepted) : sc z.val = objective m (weight w (e z).val) := by
    dsimp only [sc]
    rw [sign_scores,weights z]
  have ek (z : ↥p.accepted) : keyWord p.witnessLength (key z.val) = encodeAssignment (e z).val := by
    dsimp only [key]
    rw [sign_scores]
    exact keys z
  have opt (z : ↥p.accepted) : z.val ∈ K ↔ (e z).val ∈ better m (φ:=φ) w := by
    constructor
    · intro h
      have eqc := (Finset.mem_filter.mp h).2
      refine ⟨(e z).property,?_⟩
      intro B hB
      let y := e.symm ⟨B,hB⟩
      have hy : (e y).val = B := by simp [y]
      rw [← hy,← eh z,← eh y,eqc]
      exact low _ y.property
    · intro h
      apply Finset.mem_filter.mpr
      refine ⟨z.property,le_antisymm ?_ (low _ z.property)⟩
      have hh := h.2 (e ⟨u,hu⟩).val (e ⟨u,hu⟩).property
      change sc z.val ≤ sc u
      rwa [eh z,eh ⟨u,hu⟩]
  let eqv : ↥K ≃ ↥(better m (φ:=φ) w) :=
    { toFun := fun z =>
        let y : ↥p.accepted := ⟨z.val,(Finset.mem_filter.mp z.property).1⟩
        ⟨(e y).val,(opt y).mp z.property⟩
      invFun := fun A =>
        let y := e.symm ⟨A.val,A.property.1⟩
        ⟨y.val,(opt y).mpr (by simpa [y] using A.property)⟩
      left_inv := by intro z; apply Subtype.ext; simp
      right_inv := by intro A; apply Subtype.ext; simp }
  obtain ⟨z,hz,hkey⟩ := Finset.exists_mem_eq_sup K ⟨u,uK⟩ key
  let v : ↥p.accepted := ⟨z,(Finset.mem_filter.mp hz).1⟩
  have hval : p.stats m = .value c K.card (K.sup key) := by
    have h := Automaton.weighted_optimum p.automaton (leafScores m) p.tree c
      (fun x hx => low x ((mem_accept p x).mpr hx)) ⟨u,(mem_accept p u).mp hu,rfl⟩
    simpa only [Model.stats,K,Model.accepted,Finset.filter_filter,sc,key] using h
  refine ⟨c,K.card,K.sup key,(e v).val,hval,?_,(opt v).mp hz,?_,?_⟩
  · change K.card = Nat.card ↥(better m (φ:=φ) w)
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_congr eqv
  · have hh := (Finset.mem_filter.mp hz).2
    have eqc : c = objective m (weight w (e v).val) := hh.symm.trans (eh v)
    rw [eqc]; cases m <;> simp [objective]
  · rw [hkey]; exact ek v

/-- The DP answer, including the public optimum witness and the counts of all ties,
is a correct answer on every instance represented by the compiled model. -/
theorem model_answer_correct (p : Model) (task : Task) (I : Instance) (φ : Formula)
    (rV rE : ℕ) (w : Weights I rV rE) (h : Presents p task I φ rV rE w) :
    CorrectAnswer task I φ rV rE w (p.answer task) := by
  classical
  obtain ⟨e,keys,weights⟩ := h
  have card : p.count = (Sol I φ rV rE).ncard := by
    rw [count_eq]
    change p.accepted.card = Nat.card ↥(Sol I φ rV rE)
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_congr e
  have pos : 0 < p.count ↔ (Sol I φ rV rE).Nonempty := card ▸ Set.ncard_pos (Set.toFinite _)
  by_cases hn : p.accepted.Nonempty
  · have get (m : Bool) (h : task.weighted = true) := best_data e keys (weights h) m hn
    cases task with
    | decide => simp only [CorrectAnswer,Model.answer,pos]
    | count => simp only [CorrectAnswer,Model.answer,card]
    | minimize =>
      obtain ⟨c,n,k,A,hs,_,ha,hc,hk⟩ := get false rfl
      exact Or.inr ⟨A,ha,by simp [Model.answer,optimumWord,hs,hc,hk]⟩
    | maximize =>
      obtain ⟨c,n,k,A,hs,_,ha,hc,hk⟩ := get true rfl
      exact Or.inr ⟨A,better_true (φ:=φ) w ▸ ha,by simp [Model.answer,optimumWord,hs,hc,hk]⟩
    | countMin =>
      obtain ⟨c,n,k,A,hs,hc,_,_,_⟩ := get false rfl
      simp [CorrectAnswer,Model.answer,optimumWord,hs,hc,better_false]
    | countMax =>
      obtain ⟨c,n,k,A,hs,hc,_,_,_⟩ := get true rfl
      simp [CorrectAnswer,Model.answer,optimumWord,hs,hc,better_true]
  · have he := Finset.not_nonempty_iff_eq_empty.mp hn
    have hc : p.count = 0 := by rw [count_eq,he,Finset.card_empty]
    have no : Sol I φ rV rE = ∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      intro hh
      have := pos.mpr hh
      omega
    have lo : MinSol I φ rV rE w = ∅ := by ext A; simp [MinSol,no]
    have hi : MaxSol I φ rV rE w = ∅ := by ext A; simp [MaxSol,no]
    cases task <;> simp [CorrectAnswer,Model.answer,optimumWord,empty_stats p _ he,no,hc,lo,hi]

end MetricMSO.Compiled

end CourcelleCompiledCorrectness

section CourcelleResultMachine

-- CourcelleResultMachine
namespace MetricMSO.Compiled
open BinaryTreeAutomata ExponomialAssortment.FPTAS
open OAI.ExactQuantumFactoring.BitStackProgram
open HMBinPacking (OutputsWithin)

private abbrev ResultWord := List Bool
private abbrev words := prodCode (id : ResultWord → ResultWord) id
private def advance (s : ResultWord × ResultWord) : ResultWord × ResultWord :=
  (s.1.tail,s.1.headD false::s.2)
private def takeBits : ℕ → ResultWord → ResultWord
  | 0, _ => []
  | n+1, xs => xs.headD false::takeBits n xs.tail

private theorem scan_value (n : ℕ) (xs acc : ResultWord) :
    (advance^[n] (xs,acc)).2 = (takeBits n xs).reverse ++ acc := by
  induction n generalizing xs acc with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change (advance^[n] (xs.tail,xs.headD false::acc)).2 = _
    rw [ih]; simp [takeBits,List.append_assoc]

private theorem padded (n : ℕ) (xs : ResultWord) :
    takeBits n xs = List.ofFn (fun i : Fin n => xs.getI i.val) := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ]
    cases xs with
    | nil => simp [takeBits,ih,List.getI]
    | cons b bs => simp [takeBits,ih,List.getI_cons_succ]

private noncomputable def advanceP : Procedure words words advance := by
  let a := Procedure.first (id : ResultWord → ResultWord) (id : ResultWord → ResultWord)
  let b := Procedure.second (id : ResultWord → ResultWord) (id : ResultWord → ResultWord)
  exact ((Procedure.tail.comp a).pair (Procedure.cons.comp ((Procedure.head.comp a).pair b))).congrFun
    (fun _ => rfl)

private noncomputable def keyP :
    Procedure (prodCode unaryCode Nat.bits) (id : ResultWord → ResultWord) (fun x => keyWord x.1 x.2) := by
  let enc := prodCode unaryCode Nat.bits
  let width := Procedure.first unaryCode Nat.bits
  let k := Procedure.second unaryCode Nat.bits
  let asBits := ((Procedure.identity (id : ResultWord → ResultWord)).precompose Nat.bits).comp k
  let s := asBits.pair (Procedure.constant enc (id : ResultWord → ResultWord) ([] : ResultWord))
  have growth (x : ResultWord × ResultWord) : (words (advance x)).length ≤ (words x).length+1 := by
    rcases x with ⟨xs,acc⟩
    cases xs <;> simp [advance,prodCode,pairBits_length] <;> omega
  let rep := (advanceP.iterateLinear 1 growth).comp (width.pair s)
  let out := Procedure.reverse.comp ((Procedure.second (id : ResultWord → ResultWord) (id : ResultWord → ResultWord)).comp rep)
  exact out.congrFun (fun x => by
    change (advance^[x.1] (x.2.bits,[])).2.reverse = _
    rw [scan_value,List.append_nil,List.reverse_reverse,padded]
    simp only [keyWord,Nat.testBit_eq_inth])

private abbrev resultCode := prodCode unaryCode Optimum.binaryCode
private abbrev natPair := prodCode Nat.bits Nat.bits
private abbrev payload := prodCode intCode natPair
private abbrev fieldsCode := prodCode Procedure.boolCode payload

private def render (maximize countOnly : Bool) (width : ℕ) : Optimum → ResultWord
  | .impossible => if countOnly then encodeNat 0 else [false]
  | .value c n k => if countOnly then encodeNat n else
      true::(encodeInt (objective maximize c) ++ keyWord width k)

private noncomputable def renderP (maximize countOnly : Bool) :
    Procedure resultCode (id : ResultWord → ResultWord) (fun x => render maximize countOnly x.1 x.2) := by
  let w := Procedure.first unaryCode Optimum.binaryCode
  let opt := Procedure.second unaryCode Optimum.binaryCode
  let entry := ((Procedure.identity fieldsCode).precompose Optimum.fields).comp opt
  let feasible := (Procedure.first Procedure.boolCode payload).comp entry
  let dataP := (Procedure.second Procedure.boolCode payload).comp entry
  let cost := (Procedure.first intCode natPair).comp dataP
  let nums := (Procedure.second intCode natPair).comp dataP
  let ways := (Procedure.first Nat.bits Nat.bits).comp nums
  let key := (Procedure.second Nat.bits Nat.bits).comp nums
  let tail := keyP.comp (w.pair key)
  let count := BinaryTM2.self_delimiting_arithmetic_codecs.1.2.some
  let signed := BinaryTM2.self_delimiting_arithmetic_codecs.2.1.2.some
  let nilP := Procedure.constant resultCode (id : ResultWord → ResultWord) ([] : ResultWord)
  let countP := (count.comp (ways.pair nilP)).result
    (ec:=id) (h:=fun x => encodeNat (Optimum.fields x.2).2.2.1) (fun _ => by simp [Function.comp_def])
  let signedCost := Procedure.conditional (Procedure.constant resultCode Procedure.boolCode maximize) (Procedure.intNeg.comp cost) cost
  let valueP := (signed.comp (signedCost.pair tail)).result (ec:=id)
    (h:=fun x => encodeInt (objective maximize (Optimum.fields x.2).2.1) ++ keyWord x.1 (Optimum.fields x.2).2.2.2)
    (fun x => by cases maximize <;> rfl)
  let yes := (Procedure.cons.comp ((Procedure.constant resultCode Procedure.boolCode true).pair valueP))
  let out := Procedure.conditional (Procedure.constant resultCode Procedure.boolCode countOnly) countP yes
  let no := Procedure.constant resultCode (id : ResultWord → ResultWord) (if countOnly then encodeNat 0 else [false])
  apply (Procedure.conditional feasible out no).result
  rintro ⟨width,o⟩
  cases o <;> cases countOnly <;> rfl

/-- Four fixed finalizers turn a root optimum into the public count or signed
optimum with a full witness. Reading the requested width and emitting every padded
coordinate are charged to the time of a binary stack Turing machine. -/
theorem optimum_output_machine (maximize countOnly : Bool) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (t : Polynomial ℕ), ∀ p : Model,
      let input := prodCode unaryCode Optimum.binaryCode (p.witnessLength,p.stats maximize)
      OutputsWithin M input (optimumWord p maximize countOnly) (t.eval input.length+1) := by
  let R := renderP maximize countOnly
  obtain ⟨M,hM⟩ := BinaryTM2.run_bitstack_procedure R
  refine ⟨M,R.bound,?_⟩
  intro p
  change OutputsWithin M _ (optimumWord p maximize countOnly) _
  have same : optimumWord p maximize countOnly = render maximize countOnly p.witnessLength (p.stats maximize) := by
    unfold optimumWord; cases p.stats maximize <;> rfl
  rw [same]; exact hM (p.witnessLength,p.stats maximize)

private def countEntry (p : Model) : Optimum := p.automaton.weightedTotal (fun _ _ => 1) p.tree

private lemma oneScore (t : Term Leaf Rows) (z : t.Marking) :
    t.markingWeight (fun _ _ => (1:Optimum)) z = 1 := by
  induction t with
  | leaf => rfl
  | node b l r il ir => simp [Term.markingWeight,il,ir]

private theorem countEntry_value (p : Model) : countEntry p = (p.count : Optimum) := by
  rw [count_eq,countEntry,Automaton.weightedTotal_eq]
  simp_rw [oneScore]
  rw [← Finset.sum_filter]
  change (∑ _z ∈ p.accepted, (1:Optimum)) = (p.accepted.card : Optimum)
  simp

private lemma cast_succ (n : ℕ) : ((n+1 : ℕ) : Optimum) = .value 0 (n+1) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.cast_succ,ih]
    change Optimum.choose (.value 0 (n+1) 0) (.value 0 1 0) = _
    simp [Optimum.choose]

/-- All six tasks use the same optimum-semiring evaluator. Assigning weight one
in that semiring to both decisions counts every accepted marking. -/
def rootEntry (task : Task) (p : Model) : Optimum := match task with
  | .decide | .count => countEntry p
  | .minimize | .countMin => p.stats false
  | .maximize | .countMax => p.stats true

def renderFor : Task → ℕ × Optimum → ResultWord
  | .decide, x => [(Optimum.fields x.2).1]
  | .count, x => render false true x.1 x.2
  | .minimize, x => render false false x.1 x.2
  | .maximize, x => render true false x.1 x.2
  | .countMin, x => render false true x.1 x.2
  | .countMax, x => render true true x.1 x.2

noncomputable def renderForP (task : Task) : Procedure resultCode (id : ResultWord → ResultWord) (renderFor task) := by
  cases task with
  | decide =>
    let opt := Procedure.second unaryCode Optimum.binaryCode
    let entry := ((Procedure.identity fieldsCode).precompose Optimum.fields).comp opt
    exact ((Procedure.first Procedure.boolCode payload).comp entry).result (fun _ => rfl)
  | count | countMin => exact renderP false true
  | minimize => exact renderP false false
  | maximize => exact renderP true false
  | countMax => exact renderP true true

theorem render_correct (task : Task) (p : Model) :
    renderFor task (p.witnessLength,rootEntry task p) = p.answer task := by
  cases task with
  | decide =>
    change [(Optimum.fields (countEntry p)).1] = [decide (0<p.count)]
    rw [countEntry_value]
    cases p.count with
    | zero => rfl
    | succ n => rw [cast_succ]; simp [Optimum.fields]
  | count =>
    change render false true _ (countEntry p) = encodeNat p.count
    rw [countEntry_value]
    cases p.count with
    | zero => rfl
    | succ n => rw [cast_succ]; rfl
  | minimize | countMin => unfold renderFor rootEntry Model.answer optimumWord; cases p.stats false <;> rfl
  | maximize | countMax => unfold renderFor rootEntry Model.answer optimumWord; cases p.stats true <;> rfl

/-- Each of the six root finalizers runs in polynomial bit time. -/
theorem six_task_output_machines (task : Task) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (t : Polynomial ℕ), ∀ p : Model,
      let input := prodCode unaryCode Optimum.binaryCode (p.witnessLength,rootEntry task p)
      OutputsWithin M input (p.answer task) (t.eval input.length+1) := by
  let P := renderForP task
  obtain ⟨M,hm⟩ := BinaryTM2.run_bitstack_procedure P
  exact ⟨M,P.bound,fun p => render_correct task p ▸ hm (p.witnessLength,rootEntry task p)⟩

end MetricMSO.Compiled

end CourcelleResultMachine

section CourcelleFPTBounds

-- CourcelleFPTBounds
namespace MetricMSO.Archive

/-- A bivariate time bound with a computable parameter factor and a uniform input exponent. -/
def FPTBound (cost : ℕ → ℕ → ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Computable f ∧ ∃ d : ℕ, ∀ k n, cost k n ≤ f k*(n+1)^d

namespace FPTBound

theorem parameter {f : ℕ → ℕ} (hf : Computable f) : FPTBound (fun k _ => f k) :=
  ⟨f,hf,0,fun _ _ => by simp⟩

theorem constant (a : ℕ) : FPTBound (fun _ _ => a) := parameter (Computable.const a)

theorem input : FPTBound (fun _ n => n) :=
  ⟨fun _ => 1,Computable.const 1,1,fun _ _ => by simp⟩

theorem add {u v : ℕ → ℕ → ℕ} (hu : FPTBound u) (hv : FPTBound v) :
    FPTBound (fun k n => u k n + v k n) := by
  obtain ⟨f,hf,d,h₁⟩ := hu
  obtain ⟨g,hg,e,h₂⟩ := hv
  refine ⟨_,Primrec.nat_add.to_comp.comp hf hg,max d e,?_⟩
  intro k n
  change _ ≤ (f k + g k)*_
  rw [Nat.add_mul]
  exact Nat.add_le_add ((h₁ k n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (Nat.succ_pos _) (le_max_left _ _)))) ((h₂ k n).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))))

theorem mul {u v : ℕ → ℕ → ℕ} (hu : FPTBound u) (hv : FPTBound v) :
    FPTBound (fun k n => u k n * v k n) := by
  obtain ⟨f,hf,d,h₁⟩ := hu
  obtain ⟨g,hg,e,h₂⟩ := hv
  refine ⟨_,Primrec.nat_mul.to_comp.comp hf hg,d+e,?_⟩
  intro k n
  change _ ≤ (f k * g k)*_
  rw [pow_add]
  nlinarith only [Nat.mul_le_mul (h₁ k n) (h₂ k n)]

theorem pow {u : ℕ → ℕ → ℕ} (hu : FPTBound u) (e : ℕ) :
    FPTBound (fun k n => (u k n)^e) := by
  induction e with
  | zero => simpa using constant 1
  | succ e ih => simpa only [pow_succ] using ih.mul hu

theorem poly {u : ℕ → ℕ → ℕ} (hu : FPTBound u) (p : Polynomial ℕ) :
    FPTBound (fun k n => p.eval (u k n)) := by
  induction p using Polynomial.recOnHorner with
  | M0 => simpa using constant 0
  | MC p a _ _ ih => simpa only [Polynomial.eval_add,Polynomial.eval_C] using ih.add (constant a)
  | MX p _ ih => simpa only [Polynomial.eval_mul,Polynomial.eval_X] using ih.mul hu

theorem bodlaender_factor (c : ℕ) : FPTBound (fun k _ => 2^(c*k^3)) := by
  apply parameter
  have hp : Primrec₂ (fun a b : ℕ => a^b) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact hp.to_comp.comp (Computable.const 2) (Primrec.nat_mul.to_comp.comp (Computable.const c)
    (hp.to_comp.comp Computable.id (Computable.const 3)))

end FPTBound
end MetricMSO.Archive

end CourcelleFPTBounds

section CourcelleModelEvaluator

-- CourcelleModelEvaluator
namespace MetricMSO.Compiled.Eval
open BinaryTreeAutomata OAI.ExactQuantumFactoring.BitStackProgram
open MetricMSO.Archive HMBinPacking

private def maximizes : Task → Bool
  | .maximize | .countMax => true
  | _ => false

private abbrev bits := (id : List Bool → List Bool)
private abbrev pairE := prodCode bits bits
private abbrev outputE := prodCode unaryCode pairE
private abbrev metaE := prodCode unaryCode outputE

private noncomputable def perTask (k : Task) : Procedure Header.input bits (fun x => x.2.answer k) := by
  let payload := (Procedure.second Nat.bits metaE).comp Header.parse
  let states := (Procedure.first unaryCode outputE).comp payload
  let rest := (Procedure.second unaryCode outputE).comp payload
  let width := (Procedure.first unaryCode pairE).comp rest
  let parts := (Procedure.second unaryCode pairE).comp rest
  let flags := (Procedure.first bits bits).comp parts
  let raw := (Procedure.second bits bits).comp parts
  let tree : Procedure Header.input encodeTerm (fun x => x.2.tree) := raw.result (fun _ => rfl)
  let tab := (treeP k.weighted (maximizes k)).comp (states.pair tree)
  let root := totalP.comp (states.pair (flags.pair tab))
  have value : Procedure Header.input Optimum.binaryCode (fun x => rootEntry k x.2) := root.congrFun (fun x => by
    change total (x.2.maxState,x.2.final,evalTable k.weighted (maximizes k) x.2.maxState x.2.tree) = _
    rw [calc_correct,total_correct]; cases k <;> rfl)
  exact ((renderForP k).comp (width.pair value)).congrFun (fun x => render_correct k x.2)

/-- A single interpreter reads the public task tag and runs the corresponding
signed optimum, exact counting or decision computation. -/
noncomputable def interpreter : Procedure Header.input bits (fun x => x.2.answer x.1) := by
  let tag := (Procedure.first Nat.bits metaE).comp Header.parse
  let check (k : Task) := natEq.comp (tag.pair (Procedure.constant Header.input Nat.bits k.index))
  let branch (k : Task) {f : Task × Model → List Bool} (rest : Procedure Header.input bits f) :=
    Procedure.conditional (check k) (perTask k) rest
  let P := branch .decide (branch .count (branch .minimize (branch .maximize (branch .countMin (perTask .countMax)))))
  exact P.congrFun (by rintro ⟨k,p⟩; cases k <;> rfl)

theorem hasModelEvaluator : HasModelEvaluator := by
  let P := interpreter
  obtain ⟨M,hm⟩ := BinaryTM2.run_bitstack_procedure P
  obtain ⟨f,_,d,hd⟩ := (FPTBound.input.poly P.bound).add (FPTBound.constant 1)
  refine ⟨M,f 0,d,?_⟩
  intro k p
  obtain ⟨run⟩ := hm (k,p)
  exact ⟨⟨⟨run.steps,run.evals_in_steps⟩,run.steps_le_m.trans (hd 0 _)⟩⟩

end MetricMSO.Compiled.Eval

end CourcelleModelEvaluator

theorem solution : MetricMSO.Compiled.HasModelEvaluator :=
  MetricMSO.Compiled.Eval.hasModelEvaluator
