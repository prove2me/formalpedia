-- Prove2me | Definitions.hex_3e.hex_95.Def_SscWordProcedure
-- name    : SscWordProcedure
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:55.337496+00:00
-- url     : https://prove2.me/theorems/3e953c25-8239-5ab6-8496-4add891edb61
-- title:
--   Composition of polynomial-time procedures
-- statement:
--   Copy arguments into a disjoint register bank, run the called finite program and release its scratch space.

import Definitions.hex_66.hex_29.Def_SscWiring
import Definitions.hex_e3.hex_72.Def_SscWipe
import Definitions.hex_b3.hex_fc.Def_SscBinaryWord
import Definitions.hex_d8.hex_67.Def_SscWordAllocation

namespace Ssc.WordCode.WordProcedure

open Block Resources

/-- The body may use its input ports as scratch. The caller receives one word. -/
structure Operation (work arity : ℕ) where
  input : Fin arity ↪ Fin work
  output : Fin work
  body : Block work
  eval : Store arity→List Bool
  polynomial : Poly body
  correct (s : Store work) : body.proc.result s output=eval (s ∘ input)

def Operation.place {w v n} (e : Fin w ↪ Fin v) (p : Operation w n) : Operation v n where
  input := p.input.trans e
  output := e p.output
  body := Allocation.place e p.body
  eval := p.eval
  polynomial := Allocation.polynomial e p.polynomial
  correct s := (Allocation.atPort e s (p.body.proc.result (s ∘ e)) p.output).trans (p.correct _)

def binary (p : BinaryWord.Primitive) : Operation 5 2 where
  input := Fin.castAddEmb 3
  output := 2
  body := p.code
  eval s := p.eval (s 0) (s 1)
  polynomial := p.polynomial
  correct := p.correct

abbrev visible (v w : ℕ) : Fin v ↪ Fin (v+w) := Fin.castAddEmb w
abbrev scratch (v w : ℕ) : Fin w ↪ Fin (v+w) := Fin.natAddEmb v

theorem separate {v w} (i : Fin v) (j : Fin w) : visible v w i≠scratch v w j := by
  intro h
  have e := congrArg Fin.val h
  change i.val=v+j.val at e
  have := i.isLt; omega

/-- A command exposes only its effect on the visible registers. Private temporary
words have been cleared or shortened when control returns to a surrounding loop. -/
structure Command (v w : ℕ) where
  code : Block (v+w)
  eval : Store v→Store v
  polynomial : Poly code
  result (s : Store (v+w)) : code.proc.result s ∘ visible v w=eval (s ∘ visible v w)
  released (s : Store (v+w)) (j : Fin w) : (code.proc.result s (scratch v w j)).length≤(s (scratch v w j)).length

def Command.thenDo {v w} (a b : Command v w) : Command v w where
  code := seq a.code b.code
  eval s := b.eval (a.eval s)
  polynomial := poly_seq a.polynomial b.polynomial
  result s := (b.result (a.code.proc.result s)).trans (congrArg b.eval (a.result s))
  released s j := (b.released (a.code.proc.result s) j).trans (a.released s j)

def Command.onVisible {v w} (a : Block v) (p : Poly a) : Command v w where
  code := Allocation.place (visible v w) a
  eval := a.proc.result
  polynomial := Allocation.polynomial _ p
  result s := funext (fun i=>Allocation.atPort (visible v w) s (a.proc.result (s ∘ visible v w)) i)
  released s j := (congrArg List.length (Allocation.away (visible v w) s _ (scratch v w j)
    (fun ⟨i,h⟩=>separate i j h))).le

theorem Command.growth {v w g} (a : Command v w) (bound : ∀ n s,2≤n → Fits s n → Fits (a.eval s) (n+g)) :
    Growth a.code g := by
  intro n s big fits i
  refine Fin.addCases (m:=v) (n:=w) (fun j=>?_) (fun j=>?_) i
  · have h := congrFun (a.result s) j
    change a.code.proc.result s (visible v w j)=_ at h
    change (a.code.proc.result s (visible v w j)).length≤_
    rw [h]
    exact bound n _ big (fun j=>fits (visible v w j)) j
  · exact (a.released s j).trans ((fits _).trans (Nat.le_add_right ..))

private theorem diagonal {n} (xs : List (Fin n)) (i : Fin n) (h : i∈xs) :
    Wiring.lookup i (xs.map (fun j=>(j,j)))=some i := by
  induction xs with
  | nil => simp at h
  | cons j xs ih =>
    by_cases eq : i=j
    · simp [Wiring.lookup,eq]
    · simp only [List.map_cons,Wiring.lookup,if_neg eq]
      exact ih (List.mem_cons.mp h |>.resolve_left eq)

def loadArgs {v w n} (p : Operation w n) (args : Fin n→Fin v) :=
  Wiring.program (p.input.trans (scratch v w)) (fun j=>visible v w (args j)) ((List.finRange n).map (fun j=>(j,j)))

def eraseWork (v w : ℕ) := Wipe.erase ((List.finRange w).map (scratch v w))

theorem inputReady {v w n} (p : Operation w n) (args : Fin n→Fin v) (s : Store (v+w)) :
    (loadArgs p args).proc.result s ∘ scratch v w ∘ p.input=(s ∘ visible v w) ∘ args := by
  funext i
  exact Wiring.routed (p.input.trans (scratch v w)) (fun j=>visible v w (args j))
    (fun j k=>(separate (args k) (p.input j)).symm) _ s (diagonal _ i (List.mem_finRange i))

theorem eraseVisible {v w} (s : Store (v+w)) (j : Fin v) :
    (eraseWork v w).proc.result s (visible v w j)=s (visible v w j) := by
  rw [eraseWork,Wipe.atRegister,if_neg]
  rintro h
  obtain ⟨i,_,eq⟩ := List.mem_map.mp h
  exact separate j i eq.symm

theorem eraseScratch {v w} (s : Store (v+w)) (j : Fin w) :
    (eraseWork v w).proc.result s (scratch v w j)=[] := by
  rw [eraseWork,Wipe.atRegister,if_pos (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩)]

def call {v w n} (p : Operation w n) (dest : Fin v) (args : Fin n→Fin v) : Command v w where
  code := series [loadArgs p args,Allocation.place (scratch v w) p.body,assign (visible v w dest) (scratch v w p.output),eraseWork v w]
  eval s := Function.update s dest (p.eval (s ∘ args))
  polynomial := poly_seq (Wiring.poly ..) (poly_seq (Allocation.polynomial _ p.polynomial)
    (poly_seq (assign_poly _ _) (poly_seq (Wipe.polynomial _) poly_skip)))
  released s j := by
    change ((eraseWork v w).proc.result _ (scratch v w j)).length≤_
    rw [eraseScratch]; exact Nat.zero_le _
  result s := by
    let a := (loadArgs p args).proc.result s
    let b := (Allocation.place (scratch v w) p.body).proc.result a
    let c := (assign (visible v w dest) (scratch v w p.output)).proc.result b
    have load (j : Fin v) : a (visible v w j)=s (visible v w j) :=
      Wiring.away _ _ _ _ (fun i=>(separate j (p.input i)).symm) s
    have old (j : Fin v) : b (visible v w j)=s (visible v w j) :=
      (Allocation.away (scratch v w) a _ _ (fun ⟨i,h⟩=>separate j i h.symm)).trans (load j)
    have output : b (scratch v w p.output)=p.eval ((s ∘ visible v w) ∘ args) :=
      (Allocation.atPort (scratch v w) a (p.body.proc.result (a ∘ scratch v w)) p.output).trans
        ((p.correct _).trans (congrArg p.eval (inputReady p args s)))
    funext j
    change (eraseWork v w).proc.result c (visible v w j)=_
    rw [eraseVisible]
    by_cases eq : j=dest
    · subst j; simpa only [c,assign,Proc.assign_result,Function.update_self] using output
    · simp only [c,assign,Proc.assign_result,Function.update_of_ne ((visible v w).injective.ne eq),Function.update_of_ne eq]
      exact old j

end Ssc.WordCode.WordProcedure


