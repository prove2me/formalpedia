-- Prove2me | Definitions.hex_cb.hex_4c.Def_SscPacketCodec
-- name    : SscPacketCodec
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:01.393694+00:00
-- url     : https://prove2.me/theorems/cb4ca4f2-9932-573e-879b-9542a6cb2b71
-- title:
--   Binary tape layout of a packet descriptor
-- statement:
--   Self-delimiting lengths and row addresses combine with fixed-width little-endian residues. The parser returns both the decoded descriptor and the remainder of the tape.

import Definitions.hex_f9.hex_a1.Def_SscPacketTable
import Definitions.hex_15.hex_fe.Def_SscArrayTree
import Definitions.hex_69.hex_63.Def_SscTensor

namespace Ssc.D1

structure TapeCodec (A : Type) where
  write : A→List Bool
  parse : List Bool→Option (A × List Bool)

namespace TapeCodec

def Exact {A : Type} (c : TapeCodec A) : Prop := ∀ a rest, c.parse (c.write a++rest)=some (a,rest)

def unaryRead : List Bool→Option (ℕ × List Bool)
  | [] => none
  | false::xs => some (0,xs)
  | true::xs => (unaryRead xs).map (fun t => (t.1+1,t.2))

def natural : TapeCodec ℕ := ⟨fun n=>List.replicate n true++[false],unaryRead⟩

def contramap {A B : Type} (c : TapeCodec A) (toData : B→A) (fromData : A→B) : TapeCodec B :=
  ⟨fun b=>c.write (toData b),fun xs=>(c.parse xs).map (fun p=>(fromData p.1,p.2))⟩

def pair {A B : Type} (c : TapeCodec A) (d : TapeCodec B) : TapeCodec (A×B) :=
  ⟨fun x=>c.write x.1++d.write x.2,fun xs=>do
    let (a,ys) ← c.parse xs
    let (b,zs) ← d.parse ys
    return ((a,b),zs)⟩

def items {A : Type} (c : TapeCodec A) : ℕ→List Bool→Option (List A × List Bool)
  | 0, raw => some ([],raw)
  | n+1, raw => do
    let (a,rest) ← c.parse raw
    let (as,tail) ← items c n rest
    return (a::as,tail)

def list {A : Type} (c : TapeCodec A) : TapeCodec (List A) :=
  ⟨fun xs=>natural.write xs.length++xs.flatMap c.write,fun raw=>do
    let (n,rest) ← natural.parse raw
    items c n rest⟩

def vector {A : Type} (c : TapeCodec A) (n : ℕ) : TapeCodec (Vector A n) :=
  ⟨fun v=>v.toList.flatMap c.write,fun raw=>do
    let (xs,rest) ← items c n raw
    if h : xs.length=n then return (⟨xs.toArray,by simpa using h⟩,rest) else none⟩

/-- A scalar is stored in exactly p little-endian bits. -/
def residue (p : ℕ) : TapeCodec (ZMod (2^p)) :=
  ⟨fun x=>(List.finRange p).map (fun i=>x.val.testBit i.val),fun raw =>
    if p≤raw.length then some ((Ssc.bitsValue (raw.take p):ZMod (2^p)),raw.drop p) else none⟩

def block (d k p : ℕ) : TapeCodec (SampleBlock d k p) := ((residue p).vector (d+1)).vector (k+1)

def form {A : Type} (c : TapeCodec A) : TapeCodec (PortForm A) := (natural.pair c).list

def row {A : Type} (c : TapeCodec A) (m : ℕ) : TapeCodec (PacketRow A m) :=
  (natural.pair ((form c).pair (c.vector m))).contramap
    (fun r=>(r.selectorPort,r.columns,r.modes)) (fun t=>⟨t.1,t.2.1,t.2.2⟩)

/-- The surrounding frame supplies the mode count and scalar dimensions. The lengths of
variable arrays are delimited on the tape; a following record can begin immediately. -/
def packet {A : Type} (c : TapeCodec A) (m : ℕ) : TapeCodec (PacketTable A m) :=
  ((natural.vector m).pair ((row c m).list.pair ((natural.pair (form c)).list))).contramap
    (fun t=>(t.target,t.rows,t.sources)) (fun t=>⟨t.1,t.2.1,t.2.2⟩)

end TapeCodec
end Ssc.D1


