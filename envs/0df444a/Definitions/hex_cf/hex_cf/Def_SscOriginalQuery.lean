-- Prove2me | Definitions.hex_cf.hex_cf.Def_SscOriginalQuery
-- name    : SscOriginalQuery
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:18.733127+00:00
-- url     : https://prove2.me/theorems/cfcf6d1e-56cd-5397-96db-376cfdc090f7
-- title:
--   Constructing the supplied evaluator's input
-- statement:
--   From an original vertex's tag and incident bits, the program builds the exact network query and preserves the following serialized record.

import Definitions.hex_92.hex_ff.Def_SscExpandBits
import Definitions.hex_60.hex_fc.Def_SscPackedNat
import Definitions.hex_d8.hex_67.Def_SscWordAllocation
import Definitions.hex_59.hex_06.Def_SscNativeControl
import Definitions.hex_cb.hex_4c.Def_SscPacketCodec

namespace Ssc.D1.OriginalQuery

open WordCode WordCode.Block WordCode.Resources

def scratch : Fin 4 ↪ Fin 16 := ⟨![6,7,8,9],by decide⟩
def address : Fin 3 ↪ Fin 16 := ⟨![0,4,5],by decide⟩
def nativePorts : NativeStack.Ports 16 := ⟨10,3,by decide⟩

def setWord (bits : List Bool) : Block 16 := seq (clear 6) (ExpandBits.emit 6 bits.reverse)
def literal (bits : List Bool) : Block 16 := seq (setWord bits) (append 3 6)

private theorem setResult (bits : List Bool) (s : Store 16) :
    (setWord bits).proc.result s=Function.update s 6 bits := by
  funext j
  by_cases eq : j=6
  · subst j; simp [setWord,seq,ExpandBits.emitted,clear]
  · change (ExpandBits.emit 6 bits.reverse).proc.result ((clear 6).proc.result s) j=_
    have h := (ExpandBits.emit 6 bits.reverse).frame j (ExpandBits.protect _ _ (Ne.symm eq) bits.reverse) ((clear 6).proc.result s)
    simpa [clear,Function.update_of_ne eq] using h

theorem literalResult (bits : List Bool) (s : Store 16) :
    (literal bits).proc.result s=Function.update (Function.update s 6 bits) 3 (s 3++bits) := by
  simp (disch := decide) [literal,seq,setResult,append,Function.update_of_ne]

def expand (src : Fin 16) (f : Bool→List Bool) : Block 16 :=
  series [assign 6 src,Allocation.place scratch (ExpandBits.program f),append 3 8]

theorem expanded (src : Fin 16) (f : Bool→List Bool) (s : Store 16) :
    let t := (expand src f).proc.result s
    t 3=s 3++(s src).flatMap f ∧ t 0=s 0 ∧ t 1=s 1 ∧ t 2=s 2 := by
  let a := (assign (6:Fin 16) src).proc.result s
  let b := (Allocation.place scratch (ExpandBits.program f)).proc.result a
  have read : a (scratch 0)=s src := by change a 6=_; simp [a,assign]
  have out : b 8=(s src).flatMap f := by
    have h := Allocation.atPort scratch a ((ExpandBits.program f).proc.result (a ∘ scratch)) 2
    change b 8=_ at h
    rw [h,ExpandBits.run]; exact congrArg (List.flatMap f) read
  have away (j : Fin 16) (h : ¬∃i,scratch i=j) (h6 : j≠6) : b j=s j :=
    (Allocation.away scratch a _ j h).trans (by simp [a,assign,Function.update_of_ne h6])
  change (append 3 8).proc.result b 3=_ ∧ (append 3 8).proc.result b 0=_ ∧
      (append 3 8).proc.result b 1=_ ∧ (append 3 8).proc.result b 2=_
  simp (disch := decide) [append,out,away,Function.update_of_ne]

def readSide : Block 16 := series [assign 3 1,Block.tail 0,
  WordArithmetic.select 0 (fun b=>literal (symbolBits (bit b))),Block.tail 0]

theorem began (s : Store 16) (b : Bool) (rest : List Bool) (src : s 0=false::b::rest) :
    let t := readSide.proc.result s
    t 0=rest ∧ t 3=s 1++symbolBits (bit b) ∧ t 1=s 1 ∧ t 2=s 2 := by
  let a := (Block.tail (0:Fin 16)).proc.result ((assign 3 1).proc.result s)
  have raw : a 0=b::rest := by simp (disch := decide) [a,Block.tail,assign,src,Function.update_of_ne]
  have save := WordArithmetic.selectRun (0:Fin 16) (fun b=>literal (symbolBits (bit b))) a b rest raw
  let t := (WordArithmetic.select (0:Fin 16) (fun b=>literal (symbolBits (bit b)))).proc.result a
  change t=_ at save
  change (Block.tail 0).proc.result t 0=_ ∧ (Block.tail 0).proc.result t 3=_ ∧ (Block.tail 0).proc.result t 1=_ ∧
    (Block.tail 0).proc.result t 2=_
  simp (disch := decide) [Block.tail,save,literalResult,a,assign,src,Function.update_of_ne]

def field := Allocation.place address PackedNat.program

theorem addressRun (s : Store 16) (n : ℕ) (tail : List Bool) (raw : s 0=TapeCodec.natural.write n++tail) :
    let t := field.proc.result s
    t 0=tail ∧ t 4=List.replicate n true ∧ t 3=s 3 ∧ t 2=s 2 := by
  have split : PackedNat.split (s 0)=(n,tail) := by simpa [raw,TapeCodec.natural,List.append_assoc] using PackedNat.splitCode n tail
  have out := PackedNat.run (s ∘ address)
  have a (i : Fin 3) : field.proc.result s (address i)=PackedNat.program.proc.result (s ∘ address) i :=
    Allocation.atPort _ _ _ i
  have first := (a 0).trans out.1
  have second := (a 1).trans out.2.1
  change field.proc.result s 0=(PackedNat.split (s 0)).2 at first
  change field.proc.result s 4=List.replicate (PackedNat.split (s 0)).1 true at second
  rw [split] at first second
  exact ⟨first,second,field.frame 3 (by decide) s,field.frame 2 (by decide) s⟩

def putIndex : Block 16 := expand 4 (fun _=>symbolBits .one)
def putArgs : Block 16 := expand 2 (fun b=>symbolBits (bit b))
def program : Block 16 := series [readSide,field,putIndex,literal (symbolBits .sep),putArgs,clear 10]

theorem polynomial : Poly program := by
  have lit (bs : List Bool) : Poly (literal bs) := poly_seq (poly_seq (clear_poly _) (ExpandBits.emitPoly _ _)) (append_poly _ _)
  have exp (i) (f) : Poly (expand i f) := poly_seq (assign_poly _ _) (poly_seq (Allocation.polynomial scratch
    (ExpandBits.polynomial f)) (poly_seq (append_poly _ _) poly_skip))
  have first : Poly readSide := poly_seq (assign_poly _ _) (poly_seq (tail_poly _) (poly_seq
    (WordArithmetic.selectPoly _ _ (fun _=>lit _)) (poly_seq (tail_poly _) poly_skip)))
  exact poly_seq first (poly_seq (Allocation.polynomial address PackedNat.polynomial) (poly_seq (exp _ _)
    (poly_seq (lit _) (poly_seq (exp _ _) (poly_seq (clear_poly _) poly_skip)))))

/-- Read the side and unary vertex index of an original entry tag. The remaining graph
record is preserved while the query register receives the encoded network, index, and arguments. -/
theorem run (s : Store 16) (network : List Symbol) (b : Bool) (n : ℕ) (args tail : List Bool)
    (src : s 0=false::b::(TapeCodec.natural.write n++tail)) (networkWord : s 1=NativeStack.bodyBits network) (arg : s 2=args) :
    let t := program.proc.result s
    t 0=tail ∧ t 10=[] ∧ t 3=NativeStack.bodyBits (network++bit b::(unary n++args.map bit)) := by
  let a := readSide.proc.result s
  let c := field.proc.result a
  let d := putIndex.proc.result c
  let e := (literal (symbolBits .sep)).proc.result d
  let y := putArgs.proc.result e
  obtain ⟨raw,acc,_,same⟩ := began s b _ src
  obtain ⟨cr,idx,cacc,ca⟩ := addressRun a n tail raw
  obtain ⟨dacc,dr,_,da⟩ := expanded 4 (fun _=>symbolBits .one) c
  change d 3=c 3++(c 4).flatMap _ at dacc
  change d 0=c 0 at dr
  change d 2=c 2 at da
  have er : e 0=d 0 := by simp (disch := decide) [e,literalResult,Function.update_of_ne]
  have ea : e 2=d 2 := by simp (disch := decide) [e,literalResult,Function.update_of_ne]
  have ev : e 3=d 3++symbolBits .sep := by simp [e,literalResult]
  obtain ⟨ans,rest,_,_⟩ := expanded 2 (fun b=>symbolBits (bit b)) e
  change y 3=e 3++(e 2).flatMap _ at ans
  change y 0=e 0 at rest
  have input : e 2=args := ea.trans (da.trans (ca.trans (same.trans arg)))
  have network' : c 3=NativeStack.bodyBits network++symbolBits (bit b) := cacc.trans (acc.trans (by rw [networkWord]))
  change c 4=List.replicate n true at idx
  have addr (m : ℕ) : (List.replicate m true).flatMap (fun _=>symbolBits .one)=(List.replicate m Symbol.one).flatMap symbolBits := by
    induction m with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,ih]
  change (clear 10).proc.result y 0=tail ∧ (clear 10).proc.result y 10=[] ∧ (clear 10).proc.result y 3=_
  refine ⟨((clear 10).frame 0 (by decide) y).trans (rest.trans (er.trans (dr.trans cr))),by simp [clear],?_⟩
  rw [(clear 10).frame 3 (by decide) y,ans,ev,dacc,network',idx,addr n,input]
  simp [NativeStack.bodyBits,unary,List.flatMap_append,List.flatMap_map,List.append_assoc,Function.comp_def]

end Ssc.D1.OriginalQuery


