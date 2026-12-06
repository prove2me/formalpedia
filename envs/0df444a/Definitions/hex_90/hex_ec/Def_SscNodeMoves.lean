-- Prove2me | Definitions.hex_90.hex_ec.Def_SscNodeMoves
-- name    : SscNodeMoves
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:23:43.870624+00:00
-- url     : https://prove2.me/theorems/90ec1b4f-0ad3-569c-a78b-bf4fb6f30bf7
-- title:
--   Bounded segments of recursive execution
-- statement:
--   Compose ordinary steps and native leaf calls on the actual encoded stack, counting the transitions between nodes.

import Definitions.hex_fe.hex_08.Def_SscContractTrace
import Definitions.hex_f9.hex_11.Def_SscReturnTransitions
import Definitions.hex_81.hex_3c.Def_SscNodeStore

namespace Ssc.D1.NodeMoves

open WordCode WordFunction WordRecords NodeStore StackCode.Workflow

variable (alu : BinaryMagnitude.Sound) (x : Parameters) (B : ℕ) (native : Word → Word → Prop)

abbrev relation := ContractTrace.Step alu (packed x.fields) B native
def state (f : Frame) (trail : Word) := ReturnStack.state 0 (packed f) trail
def pending (d : Word) (p : ℕ) (trail : Word) := ReturnStack.state 1 (framed d (natWord p)) trail
noncomputable def returned (x : Parameters) (value trail : Word) := ReturnStack.deliver NodeLoop.resume.value (packed x.fields) value trail
def path (source target : Word) (budget : ℕ) := ∃n≤budget,DriverTrace.Trace (relation alu x B native) source target n

variable {alu x B native}

theorem stay (w : Word) : path alu x B native w w 0 := ⟨0,le_rfl,.nil w⟩

theorem next {s t n} (h : (relation alu x B native) s t) (room : 1≤n) :
    path alu x B native s t n := ⟨1,room,DriverTrace.single h⟩

theorem weaken {s t b c} (h : path alu x B native s t b) (small : b≤c) : path alu x B native s t c := by
  obtain ⟨n,hn,tr⟩ := h
  exact ⟨n,hn.trans small,tr⟩

theorem chain {s t u b c} (h : path alu x B native s t b) (k : path alu x B native t u c) :
    path alu x B native s u (b+c) := by
  obtain ⟨n,hn,a⟩ := h; obtain ⟨m,hm,b⟩ := k
  exact ⟨n+m,Nat.add_le_add hn hm,DriverTrace.append a b⟩

theorem iterate (stateAt : ℕ→Word) (n P : ℕ)
    (one : ∀i<n,path alu x B native (stateAt i) (stateAt (i+1)) P) :
    path alu x B native (stateAt 0) (stateAt n) (n*P) := by
  induction n with
  | zero => simpa using (stay (alu:=alu) (x:=x) (B:=B) (native:=native) (stateAt 0))
  | succ n ih =>
    rw [Nat.succ_mul]
    exact chain (ih (fun i hi=>one i (by omega))) (one n (by omega))

set_option maxRecDepth 7000
attribute [local irreducible] packed

private theorem ordinary {s t} (small : s.length≤B) (tag : ReturnStack.flag s=[false])
    (step : RecursiveDriver.control alu ![packed x.fields,s]=t) : path alu x B native s t 1 := by
  rw [←step]; exact next (.ordinary small tag) le_rfl

theorem again {f out : Frame} {trail : Word} (small : (state f trail).length≤B)
    (command : (NodeLoop.instruction alu).value (input x f)=ReturnStack.state 0 (packed out) []) :
    path alu x B native (state f trail) (state out trail) 1 :=
  ordinary small (by simp [state]) (ReturnStack.again _ _ _ _ _ command)

theorem descend {f child parent : Frame} {trail : Word} (small : (state f trail).length≤B)
    (command : (NodeLoop.instruction alu).value (input x f)=ReturnStack.state 1 (packed child) (packed parent)) :
    path alu x B native (state f trail) (state child (framed (packed parent) trail)) 1 :=
  ordinary small (by simp [state]) (ReturnStack.push _ _ _ _ _ command)

theorem finish {f : Frame} {trail ans : Word} (small : (state f trail).length≤B)
    (command : (NodeLoop.instruction alu).value (input x f)=ReturnStack.state 2 ans []) :
    path alu x B native (state f trail) (returned x ans trail) 1 :=
  ordinary small (by simp [state]) (ReturnStack.answer _ _ _ _ _ command)

theorem leaf {f : Frame} {dir value trail : Word} {p : ℕ}
    (s1 : (state f trail).length≤B) (s2 : (pending dir p trail).length≤B)
    (s3 : (ReturnStack.state 2 value trail).length≤B) (ok : native (pending dir p trail) value)
    (call : (NodeLoop.instruction alu).value (input x f)=ReturnStack.state 3 (framed dir (natWord p)) []) :
    path alu x B native (state f trail) (returned x value trail) 3 := by
  have h1 : path alu x B native (state f trail) (pending dir p trail) 1 :=
    ordinary s1 (by simp [state]) (ReturnStack.requestLeaf _ _ _ _ _ call)
  have h2 : path alu x B native (pending dir p trail) (ReturnStack.state 2 value trail) 1 := by
    have h := @ContractTrace.Step.external alu (packed x.fields) B native (pending dir p trail) value s2 (by simp [pending]) ok
    simpa only [pending,ReturnStack.completeLeaf,ReturnStack.tailState] using next h le_rfl
  have h3 : path alu x B native (ReturnStack.state 2 value trail) (returned x value trail) 1 :=
    ordinary s3 (by simp) (ReturnStack.leafReturned _ _ _ _ _)
  exact chain (chain h1 h2) h3

theorem back {f : Frame} {trail ans : Word} :
    returned x ans (framed (packed f) trail)=ReturnStack.state 0 (NodeLoop.resume.value ![packed x.fields,packed f,ans]) trail :=
  ReturnStack.atParent _ _ _ _ _

end Ssc.D1.NodeMoves


