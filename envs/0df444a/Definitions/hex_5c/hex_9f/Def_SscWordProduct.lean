-- Prove2me | Definitions.hex_5c.hex_9f.Def_SscWordProduct
-- name    : SscWordProduct
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:50.795056+00:00
-- url     : https://prove2.me/theorems/5c9f8985-6906-5d52-aeae-b5dd9b01cc1b
-- title:
--   A binary multiplier with reusable word registers
-- statement:
--   A fixed Horner loop scans the multiplier from the most significant bit and computes its product modulo the multiplicand width.

import Definitions.hex_8b.hex_e6.Def_SscModularWords
import Definitions.hex_81.hex_2f.Def_SscWordArithmeticBounds

namespace Ssc.WordProduct

open WordCode WordCode.Block WordCode.Resources

abbrev Layout (v : ℕ) := Fin 11 ↪ Fin v

def addPorts {v} (r : Layout v) : WordArithmetic.Layout v := (Fin.castLEEmb (by decide : 6≤11)).trans r

abbrev multiplicand {v} (r : Layout v) := r 6
abbrev multiplier {v} (r : Layout v) := r 7
abbrev acc {v} (r : Layout v) := r 8
abbrev msb {v} (r : Layout v) := r 9
abbrev counter {v} (r : Layout v) := r 10

private theorem outsideAdder {v} (r : WordArithmetic.Layout v) (sub : Bool) (j : Fin v)
    (notIn : ∀ i, j≠r i) : j∉(WordArithmetic.program r sub).writes := by
  simp [WordArithmetic.program,WordArithmetic.setup,WordArithmetic.columns,WordArithmetic.finish,WordArithmetic.column,
    WordArithmetic.select,WordArithmetic.sx,WordArithmetic.sy,WordArithmetic.carry,WordArithmetic.rev,
    WordArithmetic.dst,WordArithmetic.count,Block.series,Block.seq,Block.clear,Block.storeBit,Block.assign,
    Block.push,Block.skip,Block.times,Block.tail,Block.branch,Block.moveRev,notIn]

theorem highSafe {v} (r : Layout v) (j : Fin 11) (hi : 6≤j.val) :
    r j∉(WordArithmetic.program (addPorts r) false).writes := by
  apply outsideAdder
  intro i eq
  have native : r j=r (i.castLE (by decide : 6≤11)) := eq
  have h := congrArg Fin.val (r.injective native)
  change j.val=i.val at h
  omega

/-- Add a selected word to the accumulator. The six adder registers are private scratch. -/
def addTo {v} (r : Layout v) (b : Fin v) : Block v := series [
  assign (r 0) (acc r),assign (r 1) b,WordArithmetic.program (addPorts r) false,assign (acc r) (r 4)]

theorem addAway {v} (r : Layout v) (b : Fin v) (j : Fin 11) (hi : 6≤j.val) (outside : j≠8) :
    r j∉(addTo r b).writes := by
  have p := highSafe r j hi
  have nz : j≠0 := by intro e; subst j; norm_num at hi
  have no : j≠1 := by intro e; subst j; norm_num at hi
  simp [addTo,series,seq,skip,assign,acc,p,nz,no,outside]

theorem addPolynomial {v} (r : Layout v) (b : Fin v) : Poly (addTo r b) := poly_seq (assign_poly _ _)
  (poly_seq (assign_poly _ _) (poly_seq (WordArithmetic.polynomial _ _) (poly_seq (assign_poly _ _) poly_skip)))
theorem addStable {v} (r : Layout v) (b : Fin v) : Stable (addTo r b) := growth_seq (assign_stable _ _)
  (growth_seq (assign_stable _ _) (growth_seq (WordArithmetic.stable _ _) (growth_seq (assign_stable _ _) stable_skip)))

theorem addResult {v} (r : Layout v) (b : Fin v) (s : Store v) (ne_ : b≠r 0)
    (len : (s (acc r)).length=(s b).length) :
    (addTo r b).proc.result s (acc r)=WordArithmetic.addWord false (s (acc r)) (s b) := by
  let a := (assign (r 1) b).proc.result ((assign (r 0) (acc r)).proc.result s)
  have ax : a (WordArithmetic.sx (addPorts r))=s (acc r) := by
    change a (r 0)=_; simp (disch := decide) [a,assign,Function.update_of_ne (r.injective.ne (by decide : (0:Fin 11)≠1))]
  have ay : a (WordArithmetic.sy (addPorts r))=s b := by
    change a (r 1)=_; simp [a,assign,Function.update_of_ne ne_]
  have h := WordArithmetic.addRun (addPorts r) false a (by rw [ax,ay]; exact len)
  rw [ax,ay] at h
  let z := (WordArithmetic.program (addPorts r) false).proc.result a
  change z (r 4)=_ at h
  change (assign (acc r) (r 4)).proc.result z (acc r)=_
  simpa only [assign,Proc.assign_result,Function.update_self] using h

def conditional {v} (r : Layout v) : Block v := WordArithmetic.select (msb r) (fun b =>
  if b then addTo r (multiplicand r) else skip)

def step {v} (r : Layout v) : Block v := seq (addTo r (acc r)) (seq (conditional r) (Block.tail (msb r)))

theorem stepAway {v} (r : Layout v) (j : Fin 11) (hi : 6≤j.val) (a : j≠8) (m : j≠9) :
    r j∉(step r).writes := by
  simp [step,conditional,WordArithmetic.select,branch,seq,Block.tail,skip,msb,m,addAway r _ j hi a]

def zeros {v} (r : Layout v) : Block v := times (counter r) (push (acc r) false)
  (by simp [counter,acc,push])

def init {v} (r : Layout v) : Block v := series [clear (acc r),assign (counter r) (multiplicand r),zeros r,
  clear (msb r),moveRev (multiplier r) (msb r) (r.injective.ne (by decide)),assign (counter r) (msb r)]

def rounds {v} (r : Layout v) : Block v := times (counter r) (step r) (stepAway r 10 (by decide) (by decide) (by decide))

def program {v} (r : Layout v) : Block v := seq (init r) (rounds r)

theorem stepPoly {v} (r : Layout v) : Poly (step r) :=
  poly_seq (addPolynomial _ _) (poly_seq (branch_poly _ poly_skip poly_skip (addPolynomial _ _)) (tail_poly _))
theorem stepStable {v} (r : Layout v) : Stable (step r) :=
  growth_seq (addStable _ _) (growth_seq (branch_growth _ stable_skip stable_skip (addStable _ _)) (tail_stable _))

theorem polynomial {v} (r : Layout v) : Poly (program r) :=
  poly_seq (poly_seq (clear_poly _) (poly_seq (assign_poly _ _) (poly_seq (times_poly _ _ _ (push_poly _ _) (push_growth _ _))
    (poly_seq (clear_poly _) (poly_seq (move_poly _ _ _) (poly_seq (assign_poly _ _) poly_skip))))))
    (times_poly _ _ _ (stepPoly r) (stepStable r))

def nextWord (x z : List Bool) (b : Bool) : List Bool :=
  let doubled := WordArithmetic.addWord false z z
  if b then WordArithmetic.addWord false doubled x else doubled

theorem nextLength (x z : List Bool) (b : Bool) (len : z.length=x.length) : (nextWord x z b).length=x.length := by
  have double := WordArithmetic.addLength false z z rfl
  cases b <;> simp [nextWord,WordArithmetic.addLength _ _ _ (double.trans len),double,len]

theorem stepResult {v} (r : Layout v) (s : Store v) (b : Bool) (rest : List Bool) (head : s (msb r)=b::rest)
    (len : (s (acc r)).length=(s (multiplicand r)).length) :
    let z := (step r).proc.result s
    z (acc r)=nextWord (s (multiplicand r)) (s (acc r)) b ∧ z (msb r)=rest := by
  let t := (addTo r (acc r)).proc.result s
  let twice := WordArithmetic.addWord false (s (acc r)) (s (acc r))
  have at_ : t (acc r)=twice := addResult r _ s (r.injective.ne (by decide)) rfl
  have keep : t (multiplicand r)=s (multiplicand r) := (addTo r (acc r)).frame _ (addAway r _ 6 (by decide) (by decide)) s
  have tail_ : t (msb r)=b::rest := ((addTo r (acc r)).frame _ (addAway r _ 9 (by decide) (by decide)) s).trans head
  let u := (conditional r).proc.result t
  have combined : u (acc r)=nextWord (s (multiplicand r)) (s (acc r)) b := by
    have which := WordArithmetic.selectRun (msb r) (fun b => if b then addTo r (multiplicand r) else skip) t b rest tail_
    change u=_ at which
    rw [which]
    cases b with
    | false => exact at_
    | true =>
      have ok : (t (acc r)).length=(t (multiplicand r)).length := by
        rw [at_,keep]; exact (WordArithmetic.addLength false _ _ rfl).trans len
      exact (addResult r _ t (r.injective.ne (by decide)) ok).trans (by rw [at_,keep]; rfl)
  have more : u (msb r)=b::rest := by
    have safe : msb r∉(conditional r).writes := by
      simp [conditional,WordArithmetic.select,branch,skip,addAway r _ 9 (by decide) (by decide),msb]
    exact ((conditional r).frame _ safe t).trans tail_
  refine ⟨((Block.tail (msb r)).frame (acc r) (by simp [Block.tail,acc,msb]) u).trans combined,?_⟩
  change (Block.tail (msb r)).proc.result u (msb r)=_
  simp [Block.tail,more]

end Ssc.WordProduct


