-- Prove2me | Definitions.hex_cd.hex_88.Def_SscVertexCall
-- name    : SscVertexCall
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:11:57.686508+00:00
-- url     : https://prove2.me/theorems/cd88e81f-cb60-54d4-91a7-2e1cb19d0dd8
-- title:
--   Full vertex-dispatch program
-- statement:
--   A single finite control table selects the corresponding evaluation branch from the serialized vertex tag.

import Definitions.hex_c1.hex_bd.Def_SscPacketVertex
import Definitions.hex_14.hex_87.Def_SscOriginalBudget
import Definitions.hex_3b.hex_4e.Def_SscWordCall
import Definitions.hex_eb.hex_52.Def_SscModulusSearch

namespace Ssc.D1.VertexCall

open WordCode WordCode.Block WordCode.Resources StackCode StackCode.Workflow
open OAI.Algorithms.SubexponentialSAT

abbrev Size := PacketInstall.Size+9
def work : Fin PacketInstall.Size ↪ Fin Size := Fin.castAddEmb 9
def arg : Fin 9 ↪ Fin Size := Fin.natAddEmb PacketInstall.Size
def workPrefix (n : ℕ) (h : n≤PacketInstall.Size) : Fin n ↪ Fin Size := (Fin.castLEEmb h).trans work

theorem separate (i : Fin PacketInstall.Size) (j : Fin 9) : work i≠arg j := by
  intro e; have h := congrArg Fin.val e; change i.val=PacketInstall.Size+j.val at h; have := i.isLt; omega

def original : WordCall.Layout 32 9 Size where
  inner := workPrefix 32 (by decide)
  outer := arg
  disjoint i j := separate _ j
  inputs := [(0,0),(1,2),(11,1),(16,6),(17,5),(18,8),(19,4)]
  outputs := [(0,0),(7,20)]

def packet : WordCall.Layout PacketInstall.Size 9 Size where
  inner := work
  outer := arg
  disjoint := separate
  inputs := [(PacketInstall.caller 0,0),(PacketInstall.caller 1,1),(PacketInstall.caller 8,3),
    (PacketInstall.caller 9,4),(PacketInstall.caller 10,5)]
  outputs := [(0,PacketInstall.caller 0),(7,PacketInstall.caller 11)]

def probeSlots := workPrefix 8 (by decide)
def prepareProbe := Wiring.program probeSlots arg [(0,0),(1,1)]
def probe := seq prepareProbe (Allocation.place probeSlots PortGather.program)

theorem probePoly : Poly probe := poly_seq (Wiring.poly _ _ _) (Allocation.polynomial _ PortGather.polynomial)

inductive State | inspect | old | stored deriving DecidableEq

instance : Fintype State := ⟨{.inspect,.old,.stored},by intro s; cases s <;> decide⟩

def parts {q} (M : Machine q) : State→Routine (Size+3)
  | .inspect => StackCode.Workflow.word probe.proc
  | .old => WordCall.routine original (OriginalValue.routine M)
  | .stored => WordCall.routine packet PacketVertex.routine

def route : State→Route (Size+3) State
  | .inspect => .test (ListRegisterProgram.port (probeSlots 0)) none (some .old) (some .stored)
  | .old | .stored => .go none

def routine {q} (M : Machine q) := linked (parts M) route .inspect

structure InputWords {n d} (I : D1.Input) (word : Fin (d+1)→Bool) (x : Fin n→Bool)
    (k q : ℕ) (s : Store Size) : Prop where
  assignment : s (arg 1)=List.ofFn x
  network : s (arg 2)=NativeStack.bodyBits (encode I)
  modulus : s (arg 3)=List.ofFn word
  truncation : (s (arg 4)).length=k+1
  current : (s (arg 5)).length=q
  source : (s (arg 6)).length=I.prec
  row : (s (arg 8)).length=(d+1)*q

structure Output (s t : Store Size) (tail value : List Bool) : Prop where
  cursor : t (arg 0)=tail
  coefficient : t (arg 7)=value
  frame : ∀i,i≠0 → i≠7 → t (arg i)=s (arg i)
  cleared : ∀j,(¬∃i,arg i=j) → t j=[]

def WellFormed {d k} (I : D1.Input) (arity : ℕ) : VertexRecord I.left I.right d k → Prop
  | .left i => arity=(I.leftPort i).length
  | .right i => arity=(I.rightPort i).length
  | .packet p _ _ => 0<p

def kind {l r d k} : VertexRecord l r d k→State
  | .left _ | .right _ => .old
  | .packet _ _ _ => .stored

def exponent {l r d k} (originalW : ℕ) : VertexRecord l r d k→ℕ
  | .left _ | .right _ => originalW
  | .packet _ m T => choiceBits T.rows.length m

/-- Use the original inputs at the root precision and each packet at its recorded precision. -/
noncomputable def value {d k} (I : D1.Input) (entry : Entry I) (word : Fin (d+1)→Bool)
    (mon : (wordPolynomial (R:=ℤ) word).Monic) : VertexRecord I.left I.right d k→List Bool→integralTower (wordPolynomial word) (k+1)
  | .left i,bits => freezeEntry mon (k+1) I.prec (intoTower (integralModulus (wordPolynomial word) (ZMod (2^I.prec))) (k+1) (entry (.inl i) bits))
  | .right i,bits => freezeEntry mon (k+1) I.prec (intoTower (integralModulus (wordPolynomial word) (ZMod (2^I.prec))) (k+1) (entry (.inr i) bits))
  | .packet p m T,bits =>
    let low := RingCode.bitVector (p:=p) word
    let scalar := RingCode.towerScalar (t:=k) low
    freezeEntry mon (k+1) p (RingCode.decodeTower (wordPolynomial word) p ((RingCode.tower (t:=k) p low).packetAt (scalar 1) T bits))

theorem bounded {B} {s t : Store Size} {tail value : List Bool} (h : Output s t tail value)
    (env : Fits s B) (small : tail.length≤B) (bits : value.length≤B) : Fits t B := by
  intro j; by_cases e : ∃i,arg i=j
  · obtain ⟨i,rfl⟩ := e
    by_cases a : i=0
    · subst i; rwa [h.cursor]
    by_cases b : i=7
    · subst i; rwa [h.coefficient]
    rw [h.frame i a b]; exact env _
  · rw [h.cleared j e]; simp

theorem probeFrame (s : Store Size) (j : Fin 9) : probe.proc.result s (arg j)=s (arg j) := by
  let t := prepareProbe.proc.result s
  have inc (i : Fin 8) : probeSlots i≠arg j := separate _ j
  exact (Allocation.away probeSlots t (PortGather.program.proc.result (t ∘ probeSlots)) _ (by rintro ⟨i,e⟩; exact inc i e)).trans
    (Wiring.away probeSlots arg _ _ inc s)

end Ssc.D1.VertexCall


