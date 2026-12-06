-- Prove2me | Definitions.hex_ac.hex_18.Def_SscPolynomialProgram
-- name    : SscPolynomialProgram
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:04:07.128141+00:00
-- url     : https://prove2.me/theorems/ac18a144-be65-5bcb-a27c-6506bf45a939
-- title:
--   Evaluation of a packed polynomial
-- statement:
--   Horner evaluation reads the serialized coefficients from the most significant end and uses only the supplied ring arithmetic and its scratch space.

import Definitions.hex_f0.hex_5b.Def_SscKernelIterations
import Definitions.hex_35.hex_b4.Def_SscArrayInterpolation

namespace Ssc.D1.PolynomialProgram

open WordCode WordCode.Block WordCode.Resources WordRing WordPlan CoefficientProgram

def operations : List Cmd := [.bits BinaryWord.take 6 3 4,.bits BinaryWord.rev 6 6 6,
  .ring .mul 7 1 2,.ring .add 2 6 7,.bits BinaryWord.drop 3 3 4]

def body {v} (K : Kernel v) := program K operations

theorem safe {v} (K : Kernel v) : publicPort v 5∉(body K).writes := by rw [body,modified]; decide

def rounds {v} (K : Kernel v) := times (publicPort v 5) (body K) (safe K)

def init : List Cmd := [.bits BinaryWord.copy 2 0 0,.bits BinaryWord.rev 3 3 3]

def evaluate {v} (K : Kernel v) := seq (program K init) (rounds K)

theorem reverseStable : Stable BinaryWord.rev.code := by
  intro n s _ hs
  change Fits (Function.update (Function.update (Function.update s 2 []) 0 []) 2
    (((Function.update s 2 []) 0).reverse++(Function.update s 2 []) 2)) _
  apply fits_update (fits_update (fits_update hs _ _ (by simp)) _ _ (by simp))
  simpa (disch := decide) [Function.update_of_ne] using hs 0

theorem stable {v} (K : Kernel v) : Stable (body K) :=
  growth_seq (HornerProgram.bitStable K BinaryWord.take 6 3 4 WordChunk.stable)
    (growth_seq (HornerProgram.bitStable K BinaryWord.rev 6 6 6 reverseStable)
      (growth_seq (KernelIterations.ringStable _ _ _ _ _) (growth_seq (KernelIterations.ringStable _ _ _ _ _)
        (growth_seq (HornerProgram.bitStable K BinaryWord.drop 3 3 4 (growth_seq WordChunk.stable (assign_stable _ _))) stable_skip))))

theorem polynomial {v} (K : Kernel v) : Poly (evaluate K) :=
  poly_seq (WordPlan.polynomial _ _) (times_poly _ _ (safe K) (WordPlan.polynomial _ _) (stable K))

def read {A} (ops : RingCode A) (point : A) (xs : List A) := xs.foldr (fun a z=>ops.add a (ops.mul point z)) ops.zero

structure Has {v A} (K : Kernel v) (params : Store v) (enc : A→List Bool) (w : ℕ) (point : A)
    (s : Store (v+32)) (state : List A × A) : Prop where
  parameters : Agrees K.settings (s ∘ internal v) params
  atPoint : s (publicPort v 1)=enc point
  value : s (publicPort v 2)=enc state.2
  remaining : s (publicPort v 3)=state.1.flatMap (fun a=>(enc a).reverse)
  width : (s (publicPort v 4)).length=w
  count : (s (publicPort v 5)).length=state.1.length

theorem one {v A w} (K : Kernel v) (params : Store v) (ops : RingCode A) (enc : A→List Bool)
    (fixed : ∀ a,(enc a).length=w) (valid : Implements K params ops enc) (point a z : A) (as : List A)
    (s : Store (v+32)) (arg : s (publicPort v 1)=enc point) (acc : s (publicPort v 2)=enc z)
    (source : s (publicPort v 3)=(a::as).flatMap (fun q=>(enc q).reverse))
    (width : (s (publicPort v 4)).length=w) (parms : Agrees K.settings (s ∘ internal v) params) :
    let t := (body K).proc.result s
    t (publicPort v 2)=enc (ops.add a (ops.mul point z)) ∧ t (publicPort v 3)=as.flatMap (fun q=>(enc q).reverse) := by
  let view := s ∘ publicPort v
  have input : view 3=(enc a).reverse++as.flatMap (fun q=>(enc q).reverse) := source
  have w' : (enc a).reverse.length=w := by simp [fixed]
  have tr : HornerTrace.Reaches ops enc view operations (fun v=>v 2=enc (ops.add a (ops.mul point z)) ∧
      v 3=as.flatMap (fun q=>(enc q).reverse)) := by
    refine HornerTrace.bits (enc a).reverse ?_ ?_
    · change WordChunk.padded (view 4).length (view 3)=_
      rw [show (view 4).length=w from width,input,←w',WordChunk.readPrefix]
    refine HornerTrace.bits (enc a) ?_ ?_
    · simp [BinaryWord.rev]
    refine HornerTrace.ringOp point z ?_ ?_ ?_
    · simpa (disch := decide) [Function.update_of_ne,view,Function.comp_def] using arg
    · simpa (disch := decide) [Function.update_of_ne,view,Function.comp_def] using acc
    refine HornerTrace.ringOp a (ops.mul point z) ?_ ?_ ?_
    · simp (disch := decide) [Function.update_of_ne]
    · simp [act]
    refine HornerTrace.bits (as.flatMap (fun q=>(enc q).reverse)) ?_ ?_
    · simp (disch := decide) only [BinaryWord.drop,Function.update_of_ne,show (view 4).length=w from width,input,←w']
      simp
    apply HornerTrace.stop
    simp (disch := decide) [Function.update_of_ne,act]
  obtain ⟨last,tr,h⟩ := tr
  have rep : Represents K params s view := ⟨fun _=>rfl,parms⟩
  have actual := WordPlan.sound K params _ _ valid rep tr
  exact ⟨(actual.visible _).trans h.1,(actual.visible _).trans h.2⟩

def advance {A} (ops : RingCode A) (point : A) : List A×A→Bool→List A×A
  | ([],z),_ => ([],z)
  | (a::as,z),_ => (as,ops.add a (ops.mul point z))

theorem all {v A w} (K : Kernel v) (params : Store v) (ops : RingCode A) (enc : A→List Bool)
    (fixed : ∀ a,(enc a).length=w) (valid : Implements K params ops enc) (point : A)
    (as : List A) (z : A) (s : Store (v+32)) (h : Has K params enc w point s (as,z)) :
    (rounds K).proc.result s (publicPort v 2)=enc (as.foldl (fun r a=>ops.add a (ops.mul point r)) z) := by
  have each (s : Store (v+32)) (q : List A×A) (b : Bool) (tail : List Bool) (cnt : s (publicPort v 5)=b::tail)
      (ih : Has K params enc w point s q) : Has K params enc w point
        ((body K).proc.result (Function.update s (publicPort v 5) tail)) (advance ops point q b) := by
    obtain ⟨qs,acc⟩ := q
    have len := ih.count
    rw [cnt,List.length_cons] at len
    cases qs with
    | nil => simp at len
    | cons a qs =>
      let t := Function.update s (publicPort v 5) tail
      have stays (i : Reg) (h : i≠5) : t (publicPort v i)=s (publicPort v i) := Function.update_of_ne ((publicPort v).injective.ne h) _ _
      have parm : Agrees K.settings (t ∘ internal v) params := by
        intro j hj
        change Function.update s (publicPort v 5) tail (internal v j)=_
        rw [Function.update_of_ne (ip j 5)]
        exact ih.parameters j hj
      obtain ⟨value,remaining⟩ := one K params ops enc fixed valid point a acc qs t
        ((stays 1 (by decide)).trans ih.atPoint) ((stays 2 (by decide)).trans ih.value)
        ((stays 3 (by decide)).trans ih.remaining) ((congrArg List.length (stays 4 (by decide))).trans ih.width) parm
      have keep (i : Reg) (h : i=1 ∨ i=4 ∨ i=5) : (body K).proc.result t (publicPort v i)=t (publicPort v i) :=
        (body K).frame _ (by rw [body,modified]; rcases h with rfl|rfl|rfl <;> decide) t
      exact ⟨fun j hj=>((body K).frame _ (WordPlan.settingsSafe K operations j hj) t).trans (parm j hj),
        (keep 1 (by decide)).trans ((stays 1 (by decide)).trans ih.atPoint),value,remaining,
        (congrArg List.length ((keep 4 (by decide)).trans (stays 4 (by decide)))).trans ih.width,
        by rw [keep 5 (by decide),show t (publicPort v 5)=tail from Function.update_self ..]; simpa [advance] using len⟩
  have result := countedInvariant (publicPort v 5) (body K) (safe K) (Has K params enc w point) (advance ops point) each s (as,z) h
  have accum (cs : List A) (word : List Bool) (a : A) (length : word.length=cs.length) :
      (word.foldl (advance ops point) (cs,a)).2=cs.foldl (fun r a=>ops.add a (ops.mul point r)) a := by
    induction cs generalizing word a with
    | nil => have eq : word=[] := List.length_eq_zero_iff.mp (by simpa using length); subst word; rfl
    | cons b cs ih =>
      cases word with
      | nil => simp at length
      | cons val word => exact ih word _ (by simpa using length)
  exact result.value.trans (congrArg enc (accum as _ z h.count))

theorem correct {v A w} (K : Kernel v) (params : Store v) (ops : RingCode A) (enc : A→List Bool)
    (fixed : ∀ a,(enc a).length=w) (valid : Implements K params ops enc) (point : A) (cs : List A)
    (s : Store (v+32)) (paramsOK : Agrees K.settings (s ∘ internal v) params)
    (zero : s (publicPort v 0)=enc ops.zero) (arg : s (publicPort v 1)=enc point)
    (source : s (publicPort v 3)=cs.flatMap enc) (width : (s (publicPort v 4)).length=w)
    (count : (s (publicPort v 5)).length=cs.length) :
    (evaluate K).proc.result s (publicPort v 2)=enc (read ops point cs) := by
  let u := s ∘ publicPort v
  let rep : Represents K params s u := ⟨fun _=>rfl,paramsOK⟩
  let after0 := Function.update u 2 (enc ops.zero)
  have f : One ops enc u (.bits BinaryWord.copy 2 0 0) after0 := by
    have eq : BinaryWord.copy.eval (u 0) (u 0)=enc ops.zero := zero
    simpa only [after0,←eq] using One.bits (ops:=ops) (enc:=enc) (s:=u) BinaryWord.copy 2 0 0
  let r := (cs.flatMap enc).reverse
  have re : BinaryWord.rev.eval (after0 3) (after0 3)=r := by
    change (after0 3).reverse=_; rw [show after0 3=s (publicPort v 3) from Function.update_of_ne (by decide : (3:Reg)≠2) _ _,source]
  have g := One.bits (ops:=ops) (enc:=enc) (s:=after0) BinaryWord.rev 3 3 3
  rw [re] at g
  have trace : Trace ops enc u init (Function.update after0 3 r) := .cons f (.cons g (.nil _))
  have actual := WordPlan.sound K params ops enc valid rep trace
  let t := (program K init).proc.result s
  have kept (j : Reg) (ne₂ : j≠2) (ne₃ : j≠3) : t (publicPort v j)=s (publicPort v j) :=
    (program K init).frame _ (by simp [modified,init,dest,ne₂,ne₃]) s
  have input : Has K params enc w point t (cs.reverse,ops.zero) :=
    ⟨actual.settings,(kept 1 (by decide) (by decide)).trans arg,(actual.visible 2).trans (by simp (disch := decide) [after0,Function.update_of_ne]),
      (actual.visible 3).trans ((Function.update_self ..).trans (HornerWords.reverseFields enc cs)),
      (congrArg List.length (kept 4 (by decide) (by decide))).trans width,by rw [kept 5 (by decide) (by decide),count]; simp⟩
  change (rounds K).proc.result t (publicPort v 2)=_
  simpa [read,List.foldl_reverse,Function.flip_def] using all K params ops enc fixed valid point cs.reverse ops.zero t input

end Ssc.D1.PolynomialProgram


