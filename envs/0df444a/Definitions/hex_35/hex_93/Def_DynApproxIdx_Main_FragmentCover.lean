-- Prove2me | Definitions.hex_35.hex_93.Def_DynApproxIdx_Main_FragmentCover
-- name    : DynApproxIdx_Main_FragmentCover
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:15:25.371778+00:00
-- url     : https://prove2.me/theorems/35930e8a-521b-5b6d-b39c-d073c0755439
-- title:
--   Context-independent fragment pieces and their exact positions in a shared parse
-- statement:
--   An individual run or half-compression pass and its deterministic boundary clipping operation. The ordered fragment cover records clipped positive runs on the left and right at their original levels. A piece is located at an exact original letter offset of an actual layer in an enclosing parse.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 5, Lemma 5.1, original lines 794–806, pp. 19–20. An explicit context-independent run cover with exact original positions at the actual shared compression layers.

import Definitions.hex_94.hex_46.Def_DynApproxIdx_Main_SharedRecompression

namespace DynApproxIdx.Main

inductive FragmentPass
  | runs
  | half (left : Finset ParseSymbol)

def FragmentPass.apply : FragmentPass → List ParseSymbol → List ParseSymbol
  | .runs => runLevel
  | .half L => halfLevel L

abbrev FragmentRow := ParseSymbol × ℕ
abbrev fragmentSpelling (s : List ParseSymbol) := s.flatMap ParseSymbol.spell

def rowTokens : Option FragmentRow → List ParseSymbol
  | none => []
  | some (x,n) => List.replicate n x

/-- Count a leading run of the given symbol. -/
def takeInitial (x : ParseSymbol) : List ParseSymbol → ℕ × List ParseSymbol
  | [] => (0,[])
  | y::ys => if x=y then
      let z := takeInitial x ys
      (z.1+1,z.2)
    else (0,y::ys)

/-- Withhold a run at either end of a fragment, or the one half-compression
token that could pair with the unknown exterior. For the right end, reverse
the token list and set the reverse-orientation flag. -/
def clipFragmentEnd (op : FragmentPass) (rev : Bool) :
    List ParseSymbol → Option FragmentRow × List ParseSymbol
  | [] => (none,[])
  | x::xs =>
    match op with
    | .runs =>
      let z := takeInitial x xs
      (some (x,z.1+1),z.2)
    | .half L =>
      if (if rev then decide (x∈L) else decide (x∉L)) then (some (x,1),xs)
      else (none,x::xs)

structure FragmentCut where
  left : Option FragmentRow
  middle : List ParseSymbol
  right : Option FragmentRow

def fragmentCut (op : FragmentPass) (s : List ParseSymbol) : FragmentCut :=
  let (l,t) := clipFragmentEnd op false s
  let (r,m) := clipFragmentEnd op true t.reverse
  ⟨l,m.reverse,r⟩

structure FragmentPiece where
  level : ℕ
  symbol : ParseSymbol
  arity : ℕ

def FragmentPiece.tokens (p : FragmentPiece) := List.replicate p.arity p.symbol

def edgePiece (level : ℕ) (r : Option FragmentRow) : List FragmentPiece :=
  r.toList.map (fun x => ⟨level,x.1,x.2⟩)

/-- The cover is chosen solely from the fragment and the partitions. The two
boundaries contribute at most one run at each individual compression pass. -/
def fragmentCover (level : ℕ) (s : List ParseSymbol) : List FragmentPass → List FragmentPiece
  | [] => s.map (fun x => ⟨level,x,1⟩)
  | op::ops =>
    let z := fragmentCut op s
    edgePiece level z.left ++
      fragmentCover (level+1) (op.apply z.middle) ops ++ edgePiece level z.right

def coverSpelling (pieces : List FragmentPiece) : List ℕ :=
  pieces.flatMap (fun x => fragmentSpelling x.tokens)

def CompressionPath (layer : ℕ → List ParseSymbol) (level : ℕ) : List FragmentPass → Prop
  | [] => True
  | op::ops => layer (level+1)=op.apply (layer level) ∧ CompressionPath layer (level+1) ops

/-- A piece occurs at its claimed original letter offset in its claimed parse
layer. Offsets refer to spelled lengths, hence also work at non-leaf levels. -/
def PieceLocated (layer : ℕ → List ParseSymbol) (offset : ℕ) (p : FragmentPiece) : Prop :=
  0 < p.arity ∧ ∃ a b, layer p.level = a++p.tokens++b ∧ (fragmentSpelling a).length=offset

def CoverLocated (layer : ℕ → List ParseSymbol) (offset : ℕ) : List FragmentPiece → Prop
  | [] => True
  | p::ps => PieceLocated layer offset p ∧
      CoverLocated layer (offset+(fragmentSpelling p.tokens).length) ps

end DynApproxIdx.Main


