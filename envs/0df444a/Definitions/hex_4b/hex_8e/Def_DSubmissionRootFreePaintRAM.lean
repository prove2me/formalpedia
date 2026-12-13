-- Prove2me | Definitions.hex_4b.hex_8e.Def_DSubmissionRootFreePaintRAM
-- name    : DSubmissionRootFreePaintRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T16:53:44.588193+00:00
-- url     : https://prove2.me/theorems/4b8e417e-6b1a-5fa4-a5d3-2d54ca1f8f73
-- title:
--   D module Submission.RootFreePaintRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Mathlib.Tactic.CongrExclamation

/-! # Repainting a product-free scalar/index program

Relabel the left input lane in the typed syntax, preserving prepared
scalars. A source program in mode `false` has no bilinear product
instruction, so its translation typechecks in either target mode. -/

namespace AdaptiveDFT.RootFreePaintRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
noncomputable section

def paint (cl : Paint) : Paint → Paint
  | .left => cl
  | .scalar => .scalar
  | .right => .right
  | .both => .both

def ty (cl : Paint) : Ty → Ty
  | .w => .w
  | .c t => .c (paint cl t)
  | .a t => .a (ty cl t)
  | .p s t => .p (ty cl s) (ty cl t)

def port (cl : Paint) : Port → Port
  | none => none
  | some (s,t) => some (ty cl s,ty cl t)

def atom (cl : Paint) (m : Bool) : {s t : Ty} → Atom false s t → Atom m (ty cl s) (ty cl t)
  | _,_,.lit n => .lit n
  | _,_,.int op => .int op
  | _,_,.cz t => .cz (paint cl t)
  | _,_,.cone => .cone
  | _,_,.add t => .add (paint cl t)
  | _,_,.sub t => .sub (paint cl t)
  | _,_,.scale t => .scale (paint cl t)
  | _,_,.inv => .inv
  | _,_,.cross h => nomatch h
  | _,_,.id => .id
  | _,_,.fst => .fst
  | _,_,.snd => .snd
  | _,_,.len => .len
  | _,_,.look => .look

/-- Retag each instruction of the original tree, including the recursive
port of bounded descent. No new runtime instruction is inserted. -/
def code (cl : Paint) (m : Bool) : {r : Port} → {s t : Ty} → Code false r s t →
    Code m (port cl r) (ty cl s) (ty cl t)
  | _, _, _, .atom op => .atom (atom cl m op)
  | _, _, _, .comp f g => .comp (code cl m f) (code cl m g)
  | _, _, _, .fork f g => .fork (code cl m f) (code cl m g)
  | _, _, _, .ifz q f g => .ifz (code cl m q) (code cl m f) (code cl m g)
  | _, _, _, .loop n z f => .loop (code cl m n) (code cl m z) (code cl m f)
  | _, _, _, .tab n f => .tab (code cl m n) (code cl m f)
  | _, _, _, .sow n q f => .sow (code cl m n) (code cl m q) (code cl m f)
  | _, _, _, .importClosed f => .importClosed (code cl m f)
  | _, _, _, .call => .call
  | _, _, _, .descend f g => .descend (code cl m f) (code cl m g)

theorem value_type (cl : Paint) (t : Ty) : (ty cl t).T = t.T := by
  induction t with
  | w | c => rfl
  | a t ht => exact congrArg Tape ht
  | p s t hs ht => exact congrArg₂ Prod hs ht

theorem handler_type (cl : Paint) (r : Port) : Handler (port cl r) = Handler r := by
  cases r with
  | none => rfl
  | some q => obtain ⟨s,t⟩ := q; exact congrArg₂ (fun A B : Type => A → Bill B) (value_type cl s) (value_type cl t)

theorem blank_heq (cl : Paint) (s : Ty) : HEq (ty cl s).blank s.blank := by
  induction s with
  | w | c => rfl
  | a s ih => change HEq (Tape.empty _) (Tape.empty _); congr! 1; exact value_type cl s
  | p s t ihs iht => change HEq (_,_) (_,_); congr! 1 <;> first | assumption | apply value_type

def kfun {S T : Type} (z : Bill T) (_ : S) := z
def first {A B : Type} (z : A × B) := Bill.one z.1
def second {A B : Type} (z : A × B) := Bill.one z.2
def length {A : Type} (z : Tape A) := Bill.word z.len
def look {A : Type} (d : A) (z : Tape A × ℕ) := Bill.one (z.1.look z.2 d)

theorem atom_run (cl : Paint) (m : Bool) {s t : Ty} (a : Atom false s t) :
    HEq (atom cl m a).run a.run := by
  cases a with
  | lit n => change HEq (@kfun _ _ (Bill.word n)) (@kfun _ _ (Bill.word n)); congr! 1; apply value_type
  | int | add | sub | scale | inv => rfl
  | cross h => cases h
  | cz => change HEq (@kfun _ ℂ (Bill.one 0)) (@kfun _ ℂ (Bill.one 0)); congr! 1; apply value_type
  | cone => change HEq (@kfun _ ℂ (Bill.one 1)) (@kfun _ ℂ (Bill.one 1)); congr! 1; apply value_type
  | id => change HEq (@Bill.one _) (@Bill.one _); congr! 1; apply value_type
  | fst => change HEq (@first _ _) (@first _ _); congr! 1 <;> apply value_type
  | snd => change HEq (@second _ _) (@second _ _); congr! 1 <;> apply value_type
  | len => change HEq (@length _) (@length _); congr! 1; apply value_type
  | look => change HEq (look _) (look _); congr! 1 <;> first | apply value_type | apply blank_heq

/-- Factor the RAM interpretation by constructor, keeping its semantic
types explicit so changing a paint can be transported through a handler. -/
abbrev Eval (H S T : Type) := H → S → Bill T

def pureOp {H S T : Type} (f : S → Bill T) (_ : H) := f
def compose {H S T U : Type} (f : Eval H S T) (g : Eval H T U) (h : H) (x : S) :=
  ((f h x).pass (g h)).pay 1 0
def pairOp {H S T U : Type} (f : Eval H S T) (g : Eval H S U) (h : H) (x : S) :=
  (f h x).pass fun y => (g h x).pass fun z => Bill.one (y,z)
def branch {H S T : Type} (q : Eval H S ℕ) (f g : Eval H S T) (h : H) (x : S) :=
  ((q h x).pass fun y => if y = 0 then f h x else g h x).pay 1 0
def iterate {H S T : Type} (n : Eval H S ℕ) (z : Eval H S T) (f : Eval H (S × ℕ × T) T)
    (h : H) (x : S) :=
  ((n h x).pass fun l => (z h x).pass fun y => Bill.steps y (fun i z => f h (x,i,z)) l).pay 1 0
def array {H S T : Type} (z : T) (n : Eval H S ℕ) (f : Eval H (S × ℕ) T) (h : H) (x : S) :=
  ((n h x).pass fun l => Bill.tab l z fun i => f h (x,i)).pay 1 0
def scatter {H S T : Type} (z : T) (n q : Eval H S ℕ) (f : Eval H (S × ℕ) (ℕ × T))
    (h : H) (x : S) :=
  ((n h x).pass fun l => (q h x).pass fun k => Bill.sow l k z fun i => f h (x,i)).pay 1 0
def closed {H S T : Type} (f : Eval Unit S T) (_ : H) (x : S) := (f () x).pay 1 0
def invoke {S T : Type} (h : S → Bill T) (x : S) := (h x).pay 1 0
def recurse {H S T : Type} (base : Eval Unit S T) (body : Eval (S → Bill T) S T)
    (_ : H) (p : ℕ × S) := (depthRun (base ()) body p.1 p.2).pay 1 p.1


/-- All values, work, peak word charges, and validity conditions coincide,
including at calls and at every recursive descent. The statement compares
the whole interpreter functions, so a caller can supply an arbitrary handler. -/
theorem run_heq (cl : Paint) (m : Bool) {r : Port} {s t : Ty} (f : Code false r s t) :
    HEq (code cl m f).run f.run := by
  induction f with
  | atom op => change HEq (pureOp (atom cl m op).run) (pureOp op.run); congr! (config := {typeEqs := true, transparency := .default}) 1 <;> first | assumption | apply value_type | apply handler_type | apply blank_heq | apply atom_run
  | comp f g ihf ihg =>
    change HEq (compose (code cl m f).run (code cl m g).run) (compose f.run g.run)
    congr! (config := {typeEqs := true, transparency := .default}) 1 <;> first | assumption | apply value_type | apply handler_type | apply blank_heq | apply atom_run
  | fork f g ihf ihg =>
    change HEq (pairOp (code cl m f).run (code cl m g).run) (pairOp f.run g.run)
    congr! (config := {typeEqs := true, transparency := .default}) 1 <;> first | assumption | apply value_type | apply handler_type | apply blank_heq | apply atom_run
  | ifz q f g ihq ihf ihg =>
    change HEq (branch (code cl m q).run (code cl m f).run (code cl m g).run) (branch q.run f.run g.run)
    congr! (config := {typeEqs := true, transparency := .default}) 1 <;> first | assumption | apply value_type | apply handler_type | apply blank_heq | apply atom_run
  | loop n z f ihn ihz ihf =>
    change HEq (iterate (code cl m n).run (code cl m z).run (code cl m f).run)
      (iterate n.run z.run f.run)
    congr! (config := {typeEqs := true, transparency := .default}) 1 <;> first | assumption | apply value_type | apply handler_type | apply blank_heq | apply atom_run
  | tab n f ihn ihf =>
    change HEq (array _ (code cl m n).run (code cl m f).run) (array _ n.run f.run)
    congr! (config := {typeEqs := true, transparency := .default}) 1 <;> first | assumption | apply value_type | apply handler_type | apply blank_heq | apply atom_run
  | sow n q f ihn ihq ihf =>
    change HEq (scatter _ (code cl m n).run (code cl m q).run (code cl m f).run) (scatter _ n.run q.run f.run)
    congr! (config := {typeEqs := true, transparency := .default}) 1 <;> first | assumption | apply value_type | apply handler_type | apply blank_heq | apply atom_run
  | importClosed f ih =>
    change HEq (closed (code cl m f).run) (closed f.run)
    congr! (config := {typeEqs := true, transparency := .default}) 1 <;> first | assumption | apply value_type | apply handler_type | apply blank_heq | apply atom_run
  | call =>
    change HEq (@invoke _ _) (@invoke _ _)
    congr! (config := {typeEqs := true, transparency := .default}) 1 <;> first | assumption | apply value_type | apply handler_type | apply blank_heq | apply atom_run
  | descend f g ihf ihg =>
    change HEq (recurse (code cl m f).run (code cl m g).run) (recurse f.run g.run)
    congr! (config := {typeEqs := true, transparency := .default}) 1 <;> first | assumption | apply value_type | apply handler_type | apply blank_heq | apply atom_run

/-- Exact equality of the run on the fixed Walsh driver's scalar/index input. -/
theorem signal_run (cl : Paint) (m : Bool) (f : Prog false (p w (a (c .left))) (a (c .left)))
    (k : ℕ) (x : Tape ℂ) : run (code cl m f) (k,x) = run f (k,x) := by
  have h : (code cl m f).run = f.run := eq_of_heq (run_heq cl m f)
  exact congrFun (congrFun h ()) (k,x)

/-- A uniform left-data program in the product-free mode supplies the
same `Can` budget, word degree, and validity in every color and mode. -/
theorem signal_can {ι : Type*} (cl : Paint) (m : Bool) {B W k : ι → ℕ} {x y : ι → Tape ℂ}
    (h : Can false B (p w (a (c .left))) (a (c .left)) (fun i => (k i,x i)) y W) :
    Can m B (p w (a (c cl))) (a (c cl)) (fun i => (k i,x i)) y W := by
  obtain ⟨f,C,d,hf⟩ := h
  refine ⟨code cl m f,C,d,fun i => ?_⟩
  change (run (code cl m f) (k i,x i)).OK _ _ _
  rw [signal_run]
  exact hf i

end
end AdaptiveDFT.RootFreePaintRAM


