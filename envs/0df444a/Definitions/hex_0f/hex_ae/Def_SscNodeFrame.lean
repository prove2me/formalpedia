-- Prove2me | Definitions.hex_0f.hex_ae.Def_SscNodeFrame
-- name    : SscNodeFrame
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:23:47.134782+00:00
-- url     : https://prove2.me/theorems/0faede12-0876-5fb0-b34c-d185be4a74f0
-- title:
--   Live data in a recursive frame
-- statement:
--   Specify each traversal phase and its graph, sample, mode and group fields on the tape.

import Definitions.hex_37.hex_ba.Def_SscNodeRules

namespace Ssc.D1.NodeFrame

open WordCode WordFunction WordRecords NodeStore

structure Node where
  directory : Word
  depth : ℕ
  precision : ℕ

def fields (N : Node) (phase t j : ℕ) (rows pairs total queue digits : Word) (g : ℕ) (prod : Word) : Frame :=
  ![natWord phase,N.directory,natWord N.depth,natWord N.precision,natWord t,natWord j,rows,pairs,total,queue,digits,natWord g,prod]

def initial (N : Node) := fields N 0 0 0 [] [] [] [] [] 0 []
def row (N : Node) (t : ℕ) (rows : Word) := fields N 1 t 0 rows [] [] [] [] 0 []
def sample (N : Node) (t j : ℕ) (rows pairs : Word) := fields N 2 t j rows pairs [] [] [] 0 []
def modes (N : Node) (t j : ℕ) (rows pairs total queue : Word) := fields N 3 t j rows pairs total queue [] 0 []
def groups (N : Node) (t j : ℕ) (rows pairs total queue digits : Word) (g : ℕ) (prod : Word) :=
  fields N 4 t j rows pairs total queue digits g prod

def M (N : Node) := EndpointMachine.edges N.directory
def a (x : Parameters) (N : Node) := packetLogSize (NodeDimensions.logScale x.scale) N.depth
def u (x : Parameters) (N : Node) := phaseWidth (NodeDimensions.logScale x.scale) N.depth
def half (x : Parameters) (N : Node) := NodeDimensions.half (M N) (a x N)
def v (x : Parameters) (N : Node) (t : ℕ) := NodeDimensions.precision (M N) (a x N) (u x N) N.precision t
def count (x : Parameters) (N : Node) (t : ℕ) := NodeDimensions.count (M N) (a x N) (padicValNat 2 t) (v x N t)
def point (x : Parameters) (N : Node) (t j : ℕ) := SamplePointTape.indexed x.modulus.length j (v x N t) x.levels
def zero (x : Parameters) (N : Node) (t : ℕ) := SampleStream.zero x.modulus (v x N t) x.levels
def queue (x : Parameters) (N : Node) (t : ℕ) := GlobalModeTape.startQueue (count x N t) (v x N t)
def seed (x : Parameters) (N : Node) (t : ℕ) (xs : Word) := SampleStream.seed x.modulus (v x N t) x.levels xs (count x N t)
def accumulate (x : Parameters) (N : Node) (t : ℕ) := SampleStream.add x.modulus (v x N t) x.levels
def multiply (x : Parameters) (N : Node) (t : ℕ) := SampleStream.multiply x.modulus (v x N t) x.levels

def child (x : Parameters) (N : Node) (t j g : ℕ) (xs : Word) : Node :=
  ⟨NumberedChild.build N.directory x.modulus (DirectoryPlan.layout N.directory (a x N)) xs
    (M N) (a x N) t g (v x N t) x.levels j,N.depth+1,v x N t⟩

def recovery (x : Parameters) (N : Node) (rows : Word) := SampleCache.recover (2*half x N) (half x N) (u x N)
  (NodeDimensions.multiplicity (u x N) (M N)) N.precision x.levels x.modulus (framed (natWord (2*half x N)) rows)

variable (x : Parameters) (N : Node) (ph t j : ℕ) (rows pairs total q xs : Word) (g : ℕ) (prod : Word)

abbrev frame := fields N ph t j rows pairs total q xs g prod
@[simp] theorem slot0 : (frame N ph t j rows pairs total q xs g prod) 0=natWord ph := rfl
@[simp] theorem slot1 : (frame N ph t j rows pairs total q xs g prod) 1=N.directory := rfl
@[simp] theorem slot2 : (frame N ph t j rows pairs total q xs g prod) 2=natWord N.depth := rfl
@[simp] theorem slot3 : (frame N ph t j rows pairs total q xs g prod) 3=natWord N.precision := rfl
@[simp] theorem slot4 : (frame N ph t j rows pairs total q xs g prod) 4=natWord t := rfl
@[simp] theorem slot5 : (frame N ph t j rows pairs total q xs g prod) 5=natWord j := rfl
@[simp] theorem slot6 : (frame N ph t j rows pairs total q xs g prod) 6=rows := rfl
@[simp] theorem slot7 : (frame N ph t j rows pairs total q xs g prod) 7=pairs := rfl
@[simp] theorem slot8 : (frame N ph t j rows pairs total q xs g prod) 8=total := rfl
@[simp] theorem slot9 : (frame N ph t j rows pairs total q xs g prod) 9=q := rfl
@[simp] theorem slot10 : (frame N ph t j rows pairs total q xs g prod) 10=xs := rfl
@[simp] theorem slot11 : (frame N ph t j rows pairs total q xs g prod) 11=natWord g := rfl
@[simp] theorem slot12 : (frame N ph t j rows pairs total q xs g prod) 12=prod := rfl

private abbrev F := frame N ph t j rows pairs total q xs g prod

@[simp] theorem edges : NodeRules.M (F N ph t j rows pairs total q xs g prod)=M N := rfl
@[simp] theorem dim : NodeRules.a x (F N ph t j rows pairs total q xs g prod)=a x N := by simp only [NodeRules.a,slot2,lengthNat,a,F]
@[simp] theorem width : NodeRules.u x (F N ph t j rows pairs total q xs g prod)=u x N := by simp only [NodeRules.u,slot2,lengthNat,u,F]
@[simp] theorem grid : NodeRules.half x (F N ph t j rows pairs total q xs g prod)=half x N := by simp only [NodeRules.half,edges,dim,half]
@[simp] theorem prec : NodeRules.v x (F N ph t j rows pairs total q xs g prod)=v x N t := by
  simp only [NodeRules.v,edges,dim,width,F,slot3,slot4,lengthNat,v]
@[simp] theorem size : NodeRules.count x (F N ph t j rows pairs total q xs g prod)=count x N t := by
  simp only [NodeRules.count,edges,dim,F,slot4,lengthNat,prec,count]
@[simp] theorem pt : NodeRules.point x (F N ph t j rows pairs total q xs g prod)=point x N t j := by
  simp only [NodeRules.point,F,slot5,lengthNat,prec,point]

end Ssc.D1.NodeFrame


