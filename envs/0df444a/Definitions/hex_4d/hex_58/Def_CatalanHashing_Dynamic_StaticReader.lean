-- Prove2me | Definitions.hex_4d.hex_58.Def_CatalanHashing_Dynamic_StaticReader
-- name    : CatalanHashing_Dynamic_StaticReader
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T14:52:33.687792+00:00
-- url     : https://prove2.me/theorems/4d58bc62-c7cf-5ec0-8b5f-512850a0ec91
-- title:
--   Packed six-bit ARCH image and a resident lookup on actual scanned words
-- statement:
--   Each cell stores one payload word, a delimiter, a home bit, a stop bit and a key/value bit. These metadata fit in six bits. On a prefix starting at the query home, the Catalan parser reconstructs complete items. The reader recognizes an exact key, an empty cell, a missing home bit or the final item from the queried home. It consults the finite hash oracle for the reconstructed keys with a stop bit. The result records whether the observed prefix determines the lookup.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing: Efficient Linear Probing for Variable-Length Items, §§3, 7.2, 8.2 and Appendix A, https://arxiv.org/html/2611.05235v1 .

import Definitions.hex_91.hex_8d.Def_CatalanHashing_Dynamic_WindowCharges
namespace CatalanHashing.Dynamic.StaticReader
open WindowRouting WindowKernels WindowCharges

/-- Six metadata bits suffice for the delimiter, two ARCH flags and a key/value bit. -/
structure Flags where
  tag : Tag
  home : Bool
  stop : Bool
  keyPart : Bool

def packFlags (f : Flags) : BitVec 6 :=
  let tag := match f.tag with
    | .empty => 0 | .open_ => 1 | .middle => 2 | .close => 3 | .openClose => 4
  BitVec.ofNat 6 (tag + (if f.home then 8 else 0) + (if f.stop then 16 else 0) +
    (if f.keyPart then 32 else 0))

def unpackFlags (b : BitVec 6) : Flags :=
  ⟨match b.toNat % 8 with
    | 1 => .open_ | 2 => .middle | 3 => .close | 4 => .openClose | _ => .empty,
    b.getLsbD 3,b.getLsbD 4,b.getLsbD 5⟩

theorem flags_inverse (f : Flags) : unpackFlags (packFlags f) = f := by
  obtain ⟨t,h,s,k⟩ := f
  cases t <;> cases h <;> cases s <;> cases k <;> rfl

abbrev Symbol (w : ℕ) := Word w × Bool

def payload {w : ℕ} (k : Key w) (v : Value w) : List (Symbol w) :=
  (k.val.map fun a => (a,true)) ++ (v.map fun a => (a,false))

def unpack {w : ℕ} (xs : List (Symbol w)) : Option (Key w × Value w) :=
  let k := (xs.filter Prod.snd).map Prod.fst
  if h : k ≠ [] then some (⟨k,h⟩,(xs.filter (fun p => !p.2)).map Prod.fst) else none

structure Entry (w : ℕ) where
  key : Key w
  value : Value w
  stop : Bool

/-- Reconstruct a static item's key and value when its closing delimiter is
read. Offsets following the first empty cell are outside the search. -/
noncomputable def entryAt {m w : ℕ} (cell : Fin m → Cell w 6) (t : Fin m) (d : ℕ) :
    Option (Entry w) := by
  classical
  let flag := fun z => unpackFlags (cell z).2
  let tag := fun z => (flag z).tag
  let symbol := fun z => ((cell z).1,(flag z).keyPart)
  let idx := shift t d
  let state := (parseRun tag symbol t d).1
  let out := (parserStep state (tag idx) (symbol idx)).2
  exact if ∀ e < d, tag (shift t e) ≠ .empty then
    (out.bind unpack).map fun p => ⟨p.1,p.2,(flag idx).stop⟩
  else none

noncomputable def stopHome {w : ℕ} (m t : ℕ) : List (Entry w) → Draw w Bool
  | [] => .pure false
  | p::ps =>
    if p.stop then .sample (homeObservation m p.key) fun z =>
      if z = t then .pure true else stopHome m t ps
    else stopHome m t ps

/-- Positions in the virtual image beyond the observed prefix are filled with
zero. Every test and parser call stays within the observed prefix. -/
def observed {m w : ℕ} (t : Fin m) (xs : List (Cell w 6)) (d : Fin m) : Cell w 6 :=
  xs[cdist t d]?.getD (0,0)

/-- Search a prefix of static words from the query home. The outer option
records whether this prefix determines the answer. -/
noncomputable def inspect {m w : ℕ} (t : Fin m) (k : Key w) (xs : List (Cell w 6)) :
    Draw w (Option (Answer w)) := by
  classical
  let n := min m xs.length
  let cell := observed t xs
  let flags := fun d => unpackFlags (cell (shift t d)).2
  let es := (List.range n).filterMap (entryAt cell t)
  exact if n = 0 then .pure none else
    match es.find? (fun p => decide (p.key = k)) with
    | some p => .pure (some (some p.value))
    | none =>
      if !(unpackFlags (cell t).2).home || decide (∃ d < n, (flags d).tag = .empty) || decide (m ≤ n)
      then .pure (some none)
      else (stopHome m t.val es).bind fun stopped => .pure (if stopped then some none else none)


def itemSymbol {w : ℕ} (s : LiveSet w) (x : keys s) (j : ℕ) : Symbol w :=
  ((payload x.val ((s.lookup x.val).getD []))[j]?).getD (0,false)

/-- The packed immutable image of a Catalan placement of a snapshot. The key
boundary costs one metadata bit and the payload occupies exactly the item length. -/
noncomputable def render {m w : ℕ} (s : LiveSet w) (c : keys s → Fin m)
    (occ : Occupancy m (keys s)) (d : Fin m) : Cell w 6 := by
  classical
  let sym := ((occ d).map fun p => itemSymbol s p.1 p.2).getD (0,false)
  exact (sym.1,packFlags ⟨tagOf (residentLength s) occ d,decide (homeBit c d),
    decide (stopBit c occ d),sym.2⟩)

end CatalanHashing.Dynamic.StaticReader


