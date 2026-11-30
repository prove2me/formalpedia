-- Prove2me | Definitions.hex_af.hex_a1.Def_B66P0302Normalization
-- name    : B66P0302Normalization
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T07:24:00.987531+00:00
-- url     : https://prove2.me/theorems/afa19262-a191-5aa0-b790-805f7a9f07e2
-- title:
--   Normal forms of cross-layer offset lists
-- statement:
--   Normalizes exterior layer labels and computes the canonical arrangement of at most five points.
-- source:
--   Formalized research result, inventory entry P03-02.

import Definitions.hex_48.hex_dc.Def_B66P0302Geometry
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Range
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Dedup
import Mathlib.Data.Fintype.Powerset

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace P0302

def normSlots (d e w : Fin 16) : Array ℕ :=
  #[0,1,2,4,8,15,16,16+d.val,32,32+e.val,48+w.val]

def layerSlots : Array ℕ := #[0,0,0,0,0,0,1,1,2,2,3]

def fourMasks : List Quad :=
  let I := List.range 11
  (I.flatMap fun a=> ((I.filter (a<·)).flatMap fun b=>
    ((I.filter (b<·)).flatMap fun c=> (I.filter (c<·)).map fun d=>(a,b,c,d)))).filter
      fun (a,b,c,d)=>(layerSlots[a]?.getD 0 ^^^ layerSlots[b]?.getD 0 ^^^
        layerSlots[c]?.getD 0 ^^^ layerSlots[d]?.getD 0) == 0

def fourRow (p : Array ℕ) (q : Quad) : Option ℕ :=
  let (a,b,c,d) := q
  if (p[a]?.getD 0 ^^^ p[b]?.getD 0 ^^^ p[c]?.getD 0 ^^^ p[d]?.getD 0)=0 then
    some (2^a+2^b+2^c+2^d) else none

/-- The bits are point incidences, not point coordinates. The target mask
`63` selects all six base slots and none of the five exterior slots. -/
def enumeratedRepairs (d e w : Fin 16) : Bool :=
  (subsetParities (fourMasks.filterMap (fourRow (normSlots d e w)))).contains 63

def edgeBits : Array ℕ := #[0,3,5,6,9,10,12,48,17,18,20,40,24,36,34,33]
def pointBits : Array ℕ := #[1,2,4,0,8,0,0,0,16,0,0,0,0,0,0,32]

def ifRow (mask exterior : ℕ) : List ℕ :=
  if mask=0 then [] else [mask+exterior]

/-- Normal-form row classes: one local edge from each double layer, their
purely exterior row if the differences agree, and one three-layer row for
each present base corner. -/
def classifiedRows (d e w : Fin 16) : List ℕ :=
  ifRow (edgeBits[d.val]?.getD 0) 192 ++
  ifRow (edgeBits[e.val]?.getD 0) 768 ++
  (if d=e then [960] else []) ++
  ifRow (pointBits[w.val]?.getD 0) 1344 ++
  ifRow (pointBits[w.val^^^d.val]?.getD 0) 1408 ++
  ifRow (pointBits[w.val^^^e.val]?.getD 0) 1600 ++
  ifRow (pointBits[w.val^^^d.val^^^e.val]?.getD 0) 1664

def classifiedRepair (d e w : Fin 16) : Bool :=
  (subsetParities (classifiedRows d e w)).contains 63

def fastMatch (d e : Fin 16) : Bool :=
  let x := edgeBits[d.val]?.getD 0
  let y := edgeBits[e.val]?.getD 0
  let z := edgeBits[d.val^^^e.val]?.getD 0
  (x != 0) && (y != 0) && (z != 0) && (x &&& y == 0) && (x &&& z == 0) && (y &&& z == 0)

def fastPoint (x : Fin 16) : Bool := (pointBits[x.val]?.getD 0 != 0)

def fastCorner (d e w : Fin 16) : Bool :=
  (fastPoint w && fastPoint (xor16 (xor16 w d) e)) ||
  (fastPoint (xor16 w d) && fastPoint (xor16 w e))

theorem same_matching (d e : Fin 16) : fastMatch d e=matchingDifferences d e := by
  revert e
  fin_cases d <;> decide +kernel

theorem same_corner (d e w : Fin 16) : fastCorner d e w=decide (w∈admissibleCorners d e) := by
  have C (x : Fin 16) : fastPoint x=baseMember x := by fin_cases x <;> decide
  simp [fastCorner,C,admissibleCorners]

end P0302

namespace P0302

/-- A zero-XOR four-point set gives one incidence row, whose bits identify
its four positions. A repair is exactly a row selection with XOR mask 63
(the six base points, and no exterior incidence). For a layer restriction,
all four positions must belong to the base or that layer. -/

theorem shows_all_sums (rows : List ℕ) (target : ℕ) :
    target∈subsetParities rows ↔ ∃ taken : List ℕ, taken.Sublist rows ∧ taken.foldr (·^^^·) 0=target := by
  induction rows generalizing target with
  | nil => simp [subsetParities,List.sublist_nil,eq_comm]
  | cons a rs ih =>
    simp only [subsetParities,List.mem_append,List.mem_map]
    constructor
    · rintro (m|⟨u,mu,e⟩)
      · obtain ⟨s,P,Q⟩ := (ih _).1 m
        exact ⟨s,P.cons a,Q⟩
      · obtain ⟨s,P,Q⟩ := (ih _).1 mu
        exact ⟨a::s,P.cons_cons a,by rw [List.foldr_cons,Q,Nat.xor_comm,e]⟩
    · rintro ⟨s,P,rfl⟩
      cases P with
      | cons _ below => exact Or.inl ((ih _).2 ⟨_,below,rfl⟩)
      | cons_cons _ below =>
        exact Or.inr ⟨_,(ih _).2 ⟨_,below,rfl⟩,Nat.xor_comm _ _⟩

theorem repairs_iff_row_span (xs : List RawPoint) (layer : Option ℕ) :
    repairs xs layer=true ↔
      ∃ taken : List ℕ, taken.Sublist (rawRows xs layer) ∧ taken.foldr (·^^^·) 0=63 := by
  rw [repairs,List.contains_iff_mem,shows_all_sums]

theorem rawPointAt_map {r : ℕ} (F : RankFrame r) (xs : List RawPoint) (i : ℕ) :
    rawPointAt (xs.map F.decode) i=F.decode (rawPointAt xs i) := by
  have E : rawBase.map F.decode=rawBase := by simp [rawBase,RankFrame.decode_base]
  unfold rawPointAt
  have M : rawBase++xs.map F.decode=(rawBase++xs).map F.decode := by simp [List.map_append,E]
  rw [M,List.getElem?_map]
  cases h : (rawBase++xs)[i]? <;> simp [h,RankFrame.decode_base]

theorem rawPointAt_bound {r : ℕ} (xs : List RawPoint) (i : ℕ) (H : ∀ p∈xs,p.2<2^r) :
    (rawPointAt xs i).2<2^r := by
  unfold rawPointAt
  cases E : (rawBase++xs)[i]? with
  | none => exact Nat.two_pow_pos r
  | some p =>
    have P : p∈rawBase++xs := List.mem_of_getElem? E
    rcases List.mem_append.1 P with P|P
    · have z : p.2=0 := by simp [rawBase] at P; rcases P with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
      simp [z,Nat.two_pow_pos]
    · exact H p P

theorem mapped_layer_allowed {r : ℕ} (F : RankFrame r) (layer : Option ℕ) (p : RawPoint)
    (P : p.2<2^r) (L : ∀ l,layer=some l→l<2^r) :
    allows (layer.map F.layers.act) (F.decode p)=allows layer p := by
  cases layer with
  | none => rfl
  | some l =>
    have M : (F.layers.act p.2=F.layers.act l) ↔ p.2=l := ⟨F.injectiveOn P (L l rfl),congrArg F.layers.act⟩
    have N : (F.layers.act p.2=0) ↔ p.2=0 := by
      exact ⟨fun H=>F.injectiveOn P (Nat.two_pow_pos _) (H.trans F.layers.atZero.symm),
        fun H=>H.symm ▸ F.layers.atZero⟩
    apply Bool.eq_iff_iff.2
    simp only [allows,Option.map_some,RankFrame.decode]
    simp only [Bool.or_eq_true,beq_iff_eq,M,N]

theorem mapped_quad_zero {r : ℕ} (F : RankFrame r) (xs : List RawPoint)
    (B : ∀ p∈xs,p.2<2^r) (t : Quad) :
    (quadSum (rawPointAt (xs.map F.decode)) t=(0,0)) ↔ (quadSum (rawPointAt xs) t=(0,0)) := by
  obtain ⟨i,j,k,l⟩ := t
  simp only [quadSum,rawPointAt_map,←F.decode_xor]
  have bound := Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (rawPointAt_bound xs i B) (rawPointAt_bound xs j B))
    (Nat.xor_lt_two_pow (rawPointAt_bound xs k B) (rawPointAt_bound xs l B))
  nth_rewrite 1 [←F.decode_base 0]
  exact ⟨F.decode_inj bound (Nat.two_pow_pos _),congrArg F.decode⟩

theorem mapped_repair {r : ℕ} (F : RankFrame r) (xs : List RawPoint)
    (B : ∀ p∈xs,p.2<2^r) (layer : Option ℕ) (L : ∀ l,layer=some l→l<2^r) :
    repairs (xs.map F.decode) (layer.map F.layers.act)=repairs xs layer := by
  unfold repairs rawRows
  simp only [List.length_map]
  congr 3
  apply List.filter_congr
  intro t _
  have Z := mapped_quad_zero F xs B t
  have E : (quadSum (rawPointAt (xs.map F.decode)) t == (0,0))=(quadSum (rawPointAt xs) t == (0,0)) :=
    Bool.eq_iff_iff.2 (by simpa using Z)
  rw [E]
  congr 1
  obtain ⟨i,j,k,l⟩ := t
  simp only [allInLayer,rawPointAt_map,mapped_layer_allowed F layer _ (rawPointAt_bound xs _ B) L]

/-- Both unrestricted repair and the exclusion of a repair in a single
layer are invariant under normalized re-encoding of the exterior span. -/
theorem crossRepairs_normalized {r : ℕ} (F : RankFrame r) (xs : List RawPoint)
    (B : ∀ p∈xs,p.2<2^r) : crossRepairs (xs.map F.decode)=crossRepairs xs := by
  unfold crossRepairs hasSingleLayerRepair
  rw [show repairs (xs.map F.decode) none=repairs xs none from mapped_repair F xs B none (by simp)]
  simp only [List.any_map,Function.comp_def]
  have H (x : RawPoint) (X : x∈xs) :
      repairs (List.map F.decode xs) (some (F.decode x).2)=repairs xs (some x.2) :=
    mapped_repair F xs B (some x.2) (by intro l E; simpa [←Option.some.inj E] using B x X)
  congr 1
  apply congrArg Bool.not
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true]
  exact exists_congr (fun x=>and_congr_right (fun X=>by rw [H x X]))

end P0302

namespace P0302

abbrev Pattern := ℕ×List (ℕ×Bool)

def advance (p : Pattern) : List Pattern :=
  (p.1+1,(1,true)::p.2.map (fun (l,f)=>(2*l,f))) ::
    ((List.range (2^p.1)).filter (0<·)).map (fun l=>(p.1,(l,false)::p.2))

def patterns : ℕ→List Pattern
  | 0 => [(0,[])]
  | n+1 => (patterns n).flatMap advance

def payload (shape : List (ℕ×Bool)) : List (List RawPoint) :=
  match shape with
  | [] => [[]]
  | (l,true)::tail => (payload tail).map (fun xs=>(0,l)::xs)
  | (l,false)::tail => (payload tail).flatMap (fun xs=>(List.range 16).map (fun a=>(a,l)::xs))

theorem payload_length (p : List (ℕ×Bool)) (xs : List RawPoint) (H : xs∈payload p) : xs.length=p.length := by
  induction p generalizing xs with
  | nil => simpa [payload] using H
  | cons head tail ih =>
    rcases head with ⟨l,f⟩
    cases f
    · obtain ⟨ys,MS,MY⟩ := List.mem_flatMap.1 H
      obtain ⟨a,_,rfl⟩ := List.mem_map.1 MY
      simp [ih ys MS]
    · obtain ⟨ys,S,rfl⟩ := List.mem_map.1 H
      simp [ih ys S]

theorem payload_double (p : List (ℕ×Bool)) (xs : List RawPoint) (H : xs∈payload p) :
    xs.map bumpLabel ∈ payload (p.map (fun (l,f)=>(2*l,f))) := by
  induction p generalizing xs with
  | nil => simp [payload] at H ⊢; simp [H]
  | cons head tail ih =>
    rcases head with ⟨l,f⟩
    cases f
    · obtain ⟨ys,MS,MY⟩ := List.mem_flatMap.1 H
      obtain ⟨a,P,rfl⟩ := List.mem_map.1 MY
      apply List.mem_flatMap.2
      exact ⟨ys.map bumpLabel,ih _ MS,List.mem_map.2 ⟨a,P,rfl⟩⟩
    · obtain ⟨ys,S,rfl⟩ := List.mem_map.1 H
      exact List.mem_map.2 ⟨ys.map bumpLabel,ih _ S,rfl⟩

/-- Every normal form is covered by the finite pattern/payload generator.
The payload generator varies only the offsets of dependent positions. -/
theorem normalized_pattern {r : ℕ} {xs : List RawPoint} (N : Normalized r xs) :
    ∃ p, (r,p)∈patterns xs.length ∧ xs∈payload p := by
  induction N with
  | nil => exact ⟨[],by simp [patterns],by simp [payload]⟩
  | @dependent r xs a l N A P B ih =>
    obtain ⟨p,H,X⟩ := ih
    refine ⟨(l,false)::p,?_,?_⟩
    · apply List.mem_flatMap.2
      refine ⟨(r,p),H,List.mem_cons_of_mem _ (List.mem_map.2 ⟨l,?_,rfl⟩)⟩
      exact List.mem_filter.2 ⟨List.mem_range.2 B,decide_eq_true P⟩
    · exact List.mem_flatMap.2 ⟨xs,X,List.mem_map.2 ⟨a,List.mem_range.2 A,rfl⟩⟩
  | @independent r xs N ih =>
    obtain ⟨p,H,X⟩ := ih
    refine ⟨(1,true)::p.map (fun (l,f)=>(2*l,f)),?_,?_⟩
    · simp only [List.length_cons,List.length_map,patterns,List.mem_flatMap]
      exact ⟨(r,p),H,List.mem_cons_self ..⟩
    · exact List.mem_map.2 ⟨xs.map bumpLabel,payload_double p xs X,rfl⟩

end P0302

namespace P0302

def legalCorners (d e w : ℕ) : Bool :=
  (pointBits[w]?.getD 0 != 0 && pointBits[w^^^d^^^e]?.getD 0 != 0) ||
  (pointBits[w^^^d]?.getD 0 != 0 && pointBits[w^^^e]?.getD 0 != 0)

def perfectMatch (d e : ℕ) : Bool :=
  let x := edgeBits[d]?.getD 0
  let y := edgeBits[e]?.getD 0
  let z := edgeBits[d^^^e]?.getD 0
  (x != 0) && (y != 0) && (z != 0) && (x &&& y == 0) && (x &&& z == 0) && (y &&& z == 0)

def layerGroups (xs : List RawPoint) : List (List RawPoint) :=
  (xs.map Prod.snd).eraseDups.map (fun l=>xs.filter (fun p=>p.2==l))

def shapeFromGroups (n : ℕ) (d s : List (List RawPoint)) : Bool :=
  match d with
  | [x,y] =>
    match s with
    | [z] =>
      match x with
      | [a,a'] =>
        match y with
        | [b,b'] =>
          match z with
          | [c] => (n==5) && (a.2^^^b.2^^^c.2==0) &&
              perfectMatch (a.1^^^a'.1) (b.1^^^b'.1) &&
              legalCorners (a.1^^^a'.1) (b.1^^^b'.1) (a.1^^^b.1^^^c.1)
          | _ => false
        | _ => false
      | _ => false
    | _ => false
  | _ => false

/-- A qualifying coordinate shape has two double layers and a singleton
layer, the three labels XOR to zero, and the two offsets pass the matching
and four-corner conditions. -/
def goodSupportShape (xs : List RawPoint) : Bool :=
  let G := layerGroups xs
  shapeFromGroups xs.length (G.filter (fun l=>l.length==2)) (G.filter (fun l=>l.length==1))

theorem payload_labels (p : List (ℕ×Bool)) (xs : List RawPoint) (H : xs∈payload p) :
    xs.map Prod.snd=p.map Prod.fst := by
  induction p generalizing xs with
  | nil => simpa [payload] using H
  | cons head tail ih =>
    rcases head with ⟨l,f⟩
    cases f
    · obtain ⟨ys,MS,MY⟩ := List.mem_flatMap.1 H
      obtain ⟨a,_,rfl⟩ := List.mem_map.1 MY
      simp [ih ys MS]
    · obtain ⟨ys,S,rfl⟩ := List.mem_map.1 H
      simp [ih ys S]

def readyQuads (ys : List RawPoint) (l : Option ℕ) : List Quad :=
  (quads (6+ys.length)).filter fun t=>(quadSum (rawPointAt ys) t).2==0 && allInLayer ys l t

theorem coordinates_of_labels (xs ys : List RawPoint) (h : xs.map Prod.snd=ys.map Prod.snd) (n : ℕ) :
    (rawPointAt xs n).2=(rawPointAt ys n).2 := by
  have E : (rawBase++xs).map Prod.snd=(rawBase++ys).map Prod.snd := by simp [h]
  have I := congrArg (fun ls : List ℕ=>ls[n]?) E
  simp only [List.getElem?_map] at I
  unfold rawPointAt
  cases X : (rawBase++xs)[n]? <;> cases Y : (rawBase++ys)[n]? <;> simp_all

theorem sameLayerQuads (xs ys : List RawPoint) (H : xs.map Prod.snd=ys.map Prod.snd) (l : Option ℕ) :
    readyQuads xs l=readyQuads ys l := by
  have L := congrArg List.length H
  simp only [List.length_map] at L
  unfold readyQuads
  rw [L]
  apply List.filter_congr
  intro t _
  obtain ⟨i,j,k,z⟩ := t
  cases l <;> simp only [quadSum,pointXor,allInLayer,allows,coordinates_of_labels xs ys H]

def usingQuads (xs : List RawPoint) (qs : List Quad) : Bool :=
  let rows := (qs.filter fun t=>(quadSum (rawPointAt xs) t).1==0).map quadMask
  (subsetParities rows).contains 63

theorem readyQuads_correct (xs ys : List RawPoint) (H : xs.map Prod.snd=ys.map Prod.snd) (l : Option ℕ) :
    usingQuads xs (readyQuads ys l)=repairs xs l := by
  rw [←sameLayerQuads xs ys H l]
  unfold usingQuads readyQuads repairs rawRows
  dsimp only
  rw [List.filter_filter]
  congr 3
  apply List.filter_congr
  intro t _
  apply Bool.eq_iff_iff.2
  cases h : quadSum (rawPointAt xs) t
  simp [h,and_assoc]

def crossWith (proto : List RawPoint) (main : List Quad) (single : List (List Quad)) (xs : List RawPoint) : Bool :=
  usingQuads xs main && !(single.any (usingQuads xs))

theorem crossWith_correct (proto xs : List RawPoint) (E : xs.map Prod.snd=proto.map Prod.snd) :
    crossWith proto (readyQuads proto none) ((proto.map Prod.snd).map (fun z=>readyQuads proto (some z))) xs =
      crossRepairs xs := by
  simp only [crossWith,crossRepairs,hasSingleLayerRepair,readyQuads_correct xs proto E none]
  rw [←E,List.any_map,List.any_map]
  congr 2
  apply List.any_congr rfl
  intro p
  exact readyQuads_correct xs proto E (some p.2)

def boundCheck (p : Pattern) : Bool :=
  let proto := p.2.map (fun (l,_)=>((0:ℕ),l))
  let main := readyQuads proto none
  let single := (proto.map Prod.snd).map (fun l=>readyQuads proto (some l))
  (payload p.2).all (fun xs=>
    !decide xs.Nodup || (crossWith proto main single xs == goodSupportShape xs))

/-- Connect the elementary finite check with the complete quantified model;
no runtime result or externally computed row count is a premise. -/
theorem validatePattern (p : Pattern) (V : boundCheck p=true) (xs : List RawPoint)
    (W : xs∈payload p.2) (D : xs.Nodup) : crossRepairs xs=goodSupportShape xs := by
  have E := payload_labels p.2 xs W
  have F : xs.map Prod.snd=((p.2.map fun (l,_)=>((0:ℕ),l)).map Prod.snd) := by
    rw [E,List.map_map]
    rfl
  have B := List.all_eq_true.1 V xs W
  simp only [decide_eq_true D,Bool.not_true,Bool.false_or,beq_iff_eq] at B
  rw [←crossWith_correct _ xs F]
  exact B

end P0302

namespace P0302

local infixl:65 " ⊕₄ " => xor16

-- Unique unordered base-edge coordinates, ordered by base vertex index.
def matchingEdge (d : Fin 16) : Fin 6 × Fin 6 :=
  (#[ (0,0),(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),(4,5),
      (0,4),(1,4),(2,4),(3,5),(3,4),(2,5),(1,5),(0,5)] : Array (Fin 6×Fin 6))[d.val]?.getD (0,0)

def matchOrder (d e : Fin 16) (i : Fin 6) : Fin 6 :=
  let a := matchingEdge d
  let b := matchingEdge e
  let c := matchingEdge (d ⊕₄ e)
  match i with
  | ⟨0,_⟩ => a.1
  | ⟨1,_⟩ => a.2
  | ⟨2,_⟩ => b.1
  | ⟨3,_⟩ => b.2
  | ⟨4,_⟩ => c.1
  | ⟨5,_⟩ => c.2

theorem edge_difference (d : Fin 16) :
    basePoints (matchingEdge d).1 ⊕₄ basePoints (matchingEdge d).2=d := by
  fin_cases d <;> decide

theorem matching_order_inj (d e : Fin 16) (M : perfectMatch d.val e.val=true) : Function.Injective (matchOrder d e) := by
  revert M e
  show ∀ e : Fin 16,perfectMatch d.val e.val=true →
    ∀ x y : Fin 6,matchOrder d e x=matchOrder d e y→x=y
  fin_cases d <;> decide

def flipD (d e w : Fin 16) : Bool :=
  w != (basePoints (matchingEdge (d ⊕₄ e)).1) && (w ⊕₄ e) != (basePoints (matchingEdge (d ⊕₄ e)).1)

def flipE (d e w : Fin 16) : Bool :=
  w != (basePoints (matchingEdge (d ⊕₄ e)).1) && (w ⊕₄ d) != (basePoints (matchingEdge (d ⊕₄ e)).1)

theorem matching_corner_choose (d e w : Fin 16) (M : perfectMatch d.val e.val=true)
    (W : legalCorners d.val e.val w.val=true) :
    basePoints (matchingEdge (d ⊕₄ e)).1 ⊕₄ (if flipD d e w then d else 0) ⊕₄
      (if flipE d e w then e else 0)=w := by
  revert e w M W
  fin_cases d <;> decide

theorem match_fast (d e : Fin 16) : perfectMatch d.val e.val=matchingDifferences d e := by
  revert e
  fin_cases d <;> decide

theorem corners_fast (d e w : Fin 16) : legalCorners d.val e.val w.val=decide (w∈admissibleCorners d e) := by
  have C (x : Fin 16) : (pointBits[x.val]?.getD 0 != 0)=baseMember x := by fin_cases x <;> decide
  change ((pointBits[w.val]?.getD 0 != 0 && pointBits[(w ⊕₄ d ⊕₄ e).val]?.getD 0 != 0) ||
    (pointBits[(w ⊕₄ d).val]?.getD 0 != 0 && pointBits[(w ⊕₄ e).val]?.getD 0 != 0))= _
  simp [C,admissibleCorners]

theorem matching_affine_action (d e w : Fin 16) (M : matchingDifferences d e=true) (W : w∈admissibleCorners d e) :
    ∃ (f : Equiv.Perm (Fin 16)) (p : Equiv.Perm (Fin 6)) (a b : Fin 16),
      IsNibbleAffine f ∧ (∀ i,f (basePoints i)=basePoints (p i)) ∧
      f 0 ⊕₄ f 1=d ∧ f 0 ⊕₄ f 6=e ∧ (a=0 ∨ a=d) ∧ (b=0 ∨ b=e) ∧ f 8 ⊕₄ a ⊕₄ b=w := by
  classical
  have MF : perfectMatch d.val e.val=true := (match_fast d e).trans M
  have WF : legalCorners d.val e.val w.val=true := (corners_fast d e w).trans (decide_eq_true W)
  let p := Equiv.ofBijective (matchOrder d e) ((Fintype.bijective_iff_injective_and_card _).2 ⟨matching_order_inj d e MF,rfl⟩)
  obtain ⟨f,F,B⟩ := base_permutation_affine p
  let a := if flipD d e w then d else 0
  let b := if flipE d e w then e else 0
  have D₁ : f 0 ⊕₄ f 1=d := by
    change f (basePoints 0) ⊕₄ f (basePoints 1)=d
    rw [B,B]
    exact edge_difference d
  have D₂ : f 2 ⊕₄ f 4=e := by
    change f (basePoints 2) ⊕₄ f (basePoints 3)=e
    rw [B,B]
    exact edge_difference e
  have E : f 0 ⊕₄ f 6=e := by
    rw [show (6:Fin 16)=((2:Fin 16) ⊕₄ 4) from rfl,F 2 4]
    rw [nibble_comm (f 0) (f 2 ⊕₄ f 4 ⊕₄ f 0),nibble_cancel,D₂]
  refine ⟨f,p,a,b,F,B,D₁,E,?_,?_,?_⟩
  · unfold a; split <;> simp
  · unfold b; split <;> simp
  · change f (basePoints 4) ⊕₄ a ⊕₄ b=w
    rw [B]
    exact matching_corner_choose d e w MF WF

end P0302

namespace P0302

local infixl:65 " ⊕₄ " => xor16
local instance : Std.Associative xor16 := ⟨nibble_assoc⟩
local instance : Std.Commutative xor16 := ⟨nibble_comm⟩

theorem layer_self {q : ℕ} (x : LayerLabel q) : sumLayer x x=zeroLayer q := Fin.ext (Nat.xor_self x.val)

theorem linear_layer_zero {q : ℕ} {f : LayerLabel q→LayerLabel q}
    (F : ∀ x y,f (sumLayer x y)=sumLayer (f x) (f y)) : f (zeroLayer q)=zeroLayer q := by
  have e := F (zeroLayer q) (zeroLayer q)
  simpa only [layer_self] using e

theorem linear_shift_zero {q : ℕ} {f : LayerLabel q→Fin 16}
    (F : ∀ x y,f (sumLayer x y)=f x ⊕₄ f y) : f (zeroLayer q)=0 := by
  have e := F (zeroLayer q) (zeroLayer q)
  simpa only [layer_self,nibble_self] using e

def affineLift {q : ℕ} (f : Equiv.Perm (Fin 16)) (g : Equiv.Perm (LayerLabel q))
    (s : LayerLabel q→Fin 16) : Equiv.Perm (Ambient q) where
  toFun x := (f x.1 ⊕₄ s x.2,g x.2)
  invFun x := (f.symm (x.1 ⊕₄ s (g.symm x.2)),g.symm x.2)
  left_inv x := by simp [nibble_cancel]
  right_inv x := by simp [nibble_cancel]

theorem lift_affine {q : ℕ} (f : Equiv.Perm (Fin 16)) (g : Equiv.Perm (LayerLabel q))
    (s : LayerLabel q→Fin 16) (F : IsNibbleAffine f)
    (G : ∀ x y,g (sumLayer x y)=sumLayer (g x) (g y))
    (S : ∀ x y,s (sumLayer x y)=s x ⊕₄ s y) : IsAmbientAffine (affineLift f g s) := by
  intro x y z
  apply Prod.ext
  · change f (x.1 ⊕₄ y.1 ⊕₄ z.1) ⊕₄ s (sumLayer (sumLayer x.2 y.2) z.2)=
      (f x.1 ⊕₄ s x.2) ⊕₄ (f y.1 ⊕₄ s y.2) ⊕₄ (f z.1 ⊕₄ s z.2)
    rw [F.three,S,S]
    ac_rfl
  · change g (sumLayer (sumLayer x.2 y.2) z.2)=sumLayer (sumLayer (g x.2) (g y.2)) (g z.2)
    rw [G,G]

theorem lift_base {q : ℕ} (f : Equiv.Perm (Fin 16)) (g : Equiv.Perm (LayerLabel q))
    (s : LayerLabel q→Fin 16) (p : Equiv.Perm (Fin 6)) (B : ∀ i,f (basePoints i)=basePoints (p i))
    (G : ∀ x y,g (sumLayer x y)=sumLayer (g x) (g y))
    (S : ∀ x y,s (sumLayer x y)=s x ⊕₄ s y) :
    (baseSupport q).image (affineLift f g s)=baseSupport q := by
  calc
    _ = Finset.univ.image (fun i=> (basePoints (p i),zeroLayer q)) := by
      unfold baseSupport
      rw [Finset.image_image]
      congr 1
      funext i
      change (f (basePoints i) ⊕₄ s (zeroLayer q),g (zeroLayer q))= _
      rw [B,linear_layer_zero G,linear_shift_zero S,nibble_zero]
    _ = _ := by
      unfold baseSupport
      change Finset.univ.image ((fun i : Fin 6 => (basePoints i,zeroLayer q)) ∘ (p : Fin 6→Fin 6))=_
      rw [←Finset.image_image,Finset.image_univ_of_surjective p.surjective]

def canonicalLayers (q : ℕ) (Q : 2≤q) : LayerLabel q×LayerLabel q :=
  let p : 4≤2^q := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) Q
  (⟨1,by omega⟩,⟨2,by omega⟩)

def referenceCoordinates (q : ℕ) (Q : 2≤q) : QuotientCoordinates q :=
  (canonicalLayers q Q,⟨(1,6),(0,0,8)⟩)

theorem reference_mem (q : ℕ) (Q : 2≤q) : referenceCoordinates q Q∈quotientCoordinates q := by
  refine Finset.mem_product.2 ⟨?_,?_⟩
  · change canonicalLayers q Q∈increasingDoubleLayers q
    unfold increasingDoubleLayers canonicalLayers
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_,?_⟩,show (1:Nat)<2 by decide⟩ <;>
      simp [nonzeroLabels,zeroLayer]
  · change (⟨(1,6),(0,0,8)⟩ : Shape)∈fixedLayerWitnesses
    decide

theorem xorShifted (x y d a : Fin 16) (D : x ⊕₄ y=d) :
    y ⊕₄ (x ⊕₄ a)=a ⊕₄ d := by rw [←D]; ac_rfl

theorem xorShiftCenter (x a b r s w : Fin 16)
    (H : x ⊕₄ r ⊕₄ s=w) (z : Fin 16) : x ⊕₄ ((z ⊕₄ (a ⊕₄ r)) ⊕₄ (z ⊕₄ (b ⊕₄ s)))=a ⊕₄ b ⊕₄ w := by
  calc
    _ = ((x ⊕₄ r ⊕₄ s) ⊕₄ a ⊕₄ b) ⊕₄ (z ⊕₄ z) := by ac_rfl
    _ = _ := by rw [nibble_self,nibble_zero,H]; ac_rfl

theorem flipPair {q : ℕ} (a d m : Fin 16) (l : LayerLabel q) (M : m=0 ∨ m=d) :
    ({(a ⊕₄ m,l),((a ⊕₄ m) ⊕₄ d,l)}:Finset (Ambient q))={(a,l),(a ⊕₄ d,l)} := by
  rcases M with rfl|rfl
  · simp [nibble_zero]
  · rw [nibble_cancel,Finset.pair_comm]

theorem move_from_reference {q : ℕ} (Q : 2≤q) (w : QuotientCoordinates q) (W : w∈quotientCoordinates q) :
    ∃ e : Equiv.Perm (Ambient q),IsAmbientAffine e ∧ (baseSupport q).image e=baseSupport q ∧
      (externalSupport (referenceCoordinates q Q)).image e=externalSupport w := by
  classical
  rcases w with ⟨⟨u,v⟩,⟨⟨d,e⟩,⟨a,b,k⟩⟩⟩
  obtain ⟨H,S⟩ := Finset.mem_product.1 W
  have L := Finset.mem_filter.1 H
  obtain ⟨U,V⟩ := Finset.mem_product.1 L.1
  have uNe := (Finset.mem_erase.1 U).1
  have vNe := (Finset.mem_erase.1 V).1
  have uv := ne_of_lt L.2
  obtain ⟨ds,cs⟩ := Finset.mem_sigma.1 S
  have M : matchingDifferences d e=true := (Finset.mem_filter.1 ds).2
  have K := (Finset.mem_product.1 (Finset.mem_product.1 cs).2).2
  obtain ⟨f,p,m,n,F,B,D,E,mChoice,nChoice,center⟩ := matching_affine_action d e k M K
  let i := (canonicalLayers q Q).1
  let j := (canonicalLayers q Q).2
  have iNe : i≠zeroLayer q := by
    intro h
    have v := congrArg Fin.val h
    change (1:Nat)=0 at v
    omega
  have jNe : j≠zeroLayer q := by
    intro h
    have v := congrArg Fin.val h
    change (2:Nat)=0 at v
    omega
  have ij : i≠j := by
    intro h
    have v := congrArg Fin.val h
    change (1:Nat)=2 at v
    omega
  obtain ⟨g,G,gi,gj⟩ := quotient_pair_action iNe jNe ij uNe vNe uv
  obtain ⟨s,T,si,sj⟩ := quotient_shear iNe jNe ij (f 0 ⊕₄ (a ⊕₄ m)) (f 0 ⊕₄ (b ⊕₄ n))
  let A := affineLift f g s
  refine ⟨A,lift_affine f g s F G T,lift_base f g s p B G T,?_⟩
  have atI : A (0,i)=(a ⊕₄ m,u) := by
    change (f 0 ⊕₄ s i,g i)=_
    rw [si,gi,←nibble_assoc,nibble_self,zero_nibble]
  have atI' : A (1,i)=((a ⊕₄ m) ⊕₄ d,u) := by
    change (f 1 ⊕₄ s i,g i)=_
    rw [si,gi,xorShifted (f 0) (f 1) d _ D]
  have atJ : A (0,j)=(b ⊕₄ n,v) := by
    change (f 0 ⊕₄ s j,g j)=_
    rw [sj,gj,←nibble_assoc,nibble_self,zero_nibble]
  have atJ' : A (6,j)=((b ⊕₄ n) ⊕₄ e,v) := by
    change (f 6 ⊕₄ s j,g j)=_
    rw [sj,gj,xorShifted (f 0) (f 6) e _ E]
  have atZ : A ((8:Fin 16),sumLayer i j)=(singletonOffset a b k,sumLayer u v) := by
    change (f 8 ⊕₄ s (sumLayer i j),g (sumLayer i j))=(a ⊕₄ b ⊕₄ k,sumLayer u v)
    rw [T,G,si,sj,gi,gj,xorShiftCenter (f 8) a b m n k center (f 0)]
  have refEq : externalSupport (referenceCoordinates q Q)=
      (({(0,i),(1,i)}:Finset (Ambient q)) ∪ {(0,j),(6,j)}) ∪ {(8,sumLayer i j)} := by
    change (({(0,i),(0 ⊕₄ (1:Fin 16),i)}:Finset (Ambient q)) ∪ {(0,j),(0 ⊕₄ (6:Fin 16),j)}) ∪
        {(singletonOffset 0 0 8,sumLayer i j)} = _
    simp [singletonOffset,zero_nibble]
  rw [refEq]
  rw [Finset.image_union,Finset.image_union]
  simp only [Finset.image_insert,Finset.image_singleton,atI,atI',atJ,atJ',atZ,flipPair a d m u mChoice,
    flipPair b e n v nChoice] <;> rfl

theorem affine_trans {q : ℕ} (f g : Equiv.Perm (Ambient q)) (F : IsAmbientAffine f) (G : IsAmbientAffine g) :
    IsAmbientAffine (f.trans g) := by
  intro x y z
  change g (f (ambientSum (ambientSum x y) z))=_
  rw [F,G]
  rfl

theorem affine_symm {q : ℕ} (f : Equiv.Perm (Ambient q)) (F : IsAmbientAffine f) : IsAmbientAffine f.symm := by
  intro x y z
  apply f.injective
  rw [f.apply_symm_apply,F,f.apply_symm_apply,f.apply_symm_apply,f.apply_symm_apply]

theorem undo_image {A : Type} [DecidableEq A] (f : Equiv.Perm A) (s : Finset A) :
    (s.image f).image f.symm=s := by
  rw [Finset.image_image]
  simp [Function.comp_def]

/-- The counted coordinate family is one orbit under affine permutations
preserving the six base points as a set. -/
theorem counted_support_orbit {q : ℕ} (Q : 2≤q) (w w' : QuotientCoordinates q)
    (H : w∈quotientCoordinates q) (H' : w'∈quotientCoordinates q) :
    ∃ e : Equiv.Perm (Ambient q), IsAmbientAffine e ∧ (baseSupport q).image e=baseSupport q ∧
      (externalSupport w).image e=externalSupport w' := by
  obtain ⟨f,F,B,U⟩ := move_from_reference Q w H
  obtain ⟨g,G,C,V⟩ := move_from_reference Q w' H'
  refine ⟨f.symm.trans g,affine_trans f.symm g (affine_symm f F) G,?_,?_⟩
  · have BF : (baseSupport q).image f.symm=baseSupport q := by
      calc
        _ = ((baseSupport q).image f).image f.symm := by rw [B]
        _ = _ := undo_image f _
    rw [show (↑(f.symm.trans g) : Ambient q→Ambient q)=g∘f.symm from rfl,←Finset.image_image,BF,C]
  · rw [show (↑(f.symm.trans g) : Ambient q→Ambient q)=g∘f.symm from rfl,←Finset.image_image,←U,undo_image,V]

end P0302

namespace P0302

theorem layer_inj_iff {r : ℕ} (F : RankFrame r) (a b : ℕ)
    (A : a<2^r) (B : b<2^r) : (F.layers.act a == F.layers.act b)=(a==b) :=
  Bool.eq_iff_iff.2 (by simpa using (show F.layers.act a=F.layers.act b ↔ a=b from
    ⟨F.injectiveOn A B,congrArg F.layers.act⟩))

theorem dedup_transport {r : ℕ} (F : RankFrame r) (ls : List ℕ)
    (B : ∀ l∈ls,l<2^r) : (ls.map F.layers.act).eraseDups=(ls.eraseDups).map F.layers.act := by
  induction n : ls.length using Nat.strong_induction_on generalizing ls with
  | h n ih =>
    cases ls with
    | nil => rfl
    | cons l rest =>
      have X : l<2^r := B l (List.mem_cons_self ..)
      have R (v : ℕ) (M : v∈rest) : v<2^r := B v (List.mem_cons_of_mem _ M)
      have E : (rest.map F.layers.act).filter (fun x=> !(x==F.layers.act l))=
          (rest.filter (fun x=> !(x==l))).map F.layers.act := by
        rw [List.filter_map]
        congr 1
        apply List.filter_congr
        intro v V
        simp only [Function.comp_def,layer_inj_iff F v l (R v V) X]
      simp only [List.map_cons,List.eraseDups_cons,E]
      congr 1
      refine ih _ ?_ _ (fun u M=>R u (List.mem_filter.1 M).1) rfl
      have c : (rest.filter (fun x=> !(x==l))).length≤rest.length := List.length_filter_le _ _
      simp only [List.length_cons] at n
      omega

theorem group_transport {r : ℕ} (F : RankFrame r) (xs : List RawPoint)
    (B : ∀ p∈xs,p.2<2^r) : layerGroups (xs.map F.decode)=(layerGroups xs).map (List.map F.decode) := by
  have X (l : ℕ) (M : l∈xs.map Prod.snd) : l<2^r := by
    obtain ⟨p,P,rfl⟩ := List.mem_map.1 M
    exact B p P
  have labels : (xs.map F.decode).map Prod.snd=(xs.map Prod.snd).map F.layers.act := by rw [List.map_map,List.map_map]; rfl
  unfold layerGroups
  rw [labels,dedup_transport F _ X,List.map_map,List.map_map]
  apply List.map_congr_left
  intro l L
  simp only [Function.comp_def]
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro p P
  exact layer_inj_iff F p.2 l (B p P) (X l (List.mem_eraseDups.1 L))

theorem group_membership (xs : List RawPoint) (g : List RawPoint) (H : g∈layerGroups xs) :
    ∃ l,∀ p∈g,p∈xs ∧ p.2=l := by
  obtain ⟨l,L,rfl⟩ := List.mem_map.1 H
  exact ⟨l,fun p P=>⟨(List.mem_filter.1 P).1,beq_iff_eq.1 (List.mem_filter.1 P).2⟩⟩

theorem paired_offset {r : ℕ} (F : RankFrame r) (a b : RawPoint) (E : a.2=b.2) :
    (F.decode a).1^^^(F.decode b).1=a.1^^^b.1 := by
  change (a.1^^^F.shift.act a.2)^^^(b.1^^^F.shift.act b.2)=_
  rw [xor_shuffle,E,Nat.xor_self,Nat.xor_zero]

theorem centered_offset {r : ℕ} (F : RankFrame r) (a b c : RawPoint)
    (Z : a.2^^^b.2^^^c.2=0) :
    (F.decode a).1^^^(F.decode b).1^^^(F.decode c).1=a.1^^^b.1^^^c.1 := by
  change (a.1^^^F.shift.act a.2)^^^(b.1^^^F.shift.act b.2)^^^(c.1^^^F.shift.act c.2)=_
  haveI : Std.Associative Nat.xor := ⟨Nat.xor_assoc⟩
  haveI : Std.Commutative Nat.xor := ⟨Nat.xor_comm⟩
  calc
    _ = (a.1^^^b.1^^^c.1)^^^(F.shift.act a.2^^^F.shift.act b.2^^^F.shift.act c.2) := by ac_rfl
    _ = _ := by rw [←F.shift.onXor,←F.shift.onXor,Z,F.shift.atZero,Nat.xor_zero]

theorem corners_transport {r : ℕ} (F : RankFrame r) (n : ℕ) (a a' b b' c : RawPoint)
    (A : a.2=a'.2) (B : b.2=b'.2) (aL : a.2<2^r) (bL : b.2<2^r) (cL : c.2<2^r) :
    shapeFromGroups n [[F.decode a,F.decode a'],[F.decode b,F.decode b']] [[F.decode c]]=
    shapeFromGroups n [[a,a'],[b,b']] [[c]] := by
  have V := Nat.xor_lt_two_pow (Nat.xor_lt_two_pow aL bL) cL
  have E : ((F.decode a).2^^^(F.decode b).2^^^(F.decode c).2==0)=(a.2^^^b.2^^^c.2==0) := by
    change (F.layers.act a.2^^^F.layers.act b.2^^^F.layers.act c.2==0)=_
    rw [←F.layers.onXor,←F.layers.onXor]
    nth_rewrite 1 [←F.layers.atZero]
    exact layer_inj_iff F _ 0 V (Nat.two_pow_pos _)
  simp only [shapeFromGroups,E,paired_offset F a a' A,paired_offset F b b' B]
  by_cases Z : a.2^^^b.2^^^c.2=0
  · rw [centered_offset F a b c Z]
  · have z : (a.2^^^b.2^^^c.2==0)=false := beq_eq_false_iff_ne.2 Z
    rw [z]
    simp only [Bool.and_false,Bool.false_and]

theorem check_filter_map {α β : Type} (g : α→β) (xs : List α) (p : α→Bool) (q : β→Bool)
    (H : ∀ x,q (g x)=p x) : (xs.map g).filter q=(xs.filter p).map g := by
  rw [List.filter_map]
  congr 1
  exact List.filter_congr (fun x _=>H x)

theorem computed_groups_transport {r : ℕ} (F : RankFrame r) (n : ℕ) (d s : List (List RawPoint))
    (D : ∀ g∈d, ∃ l,∀ p∈g,p.2=l ∧ p.2<2^r)
    (S : ∀ g∈s,∀ p∈g,p.2<2^r) :
    shapeFromGroups n (d.map (List.map F.decode)) (s.map (List.map F.decode))=shapeFromGroups n d s := by
  cases d with
  | nil => rfl
  | cons a tail =>
    cases tail with
    | nil => rfl
    | cons b tail =>
      cases tail with
      | cons _ _ => rfl
      | nil =>
        cases s with
        | nil => rfl
        | cons c tail =>
          cases tail with
          | cons _ _ => rfl
          | nil =>
            cases a with
            | nil => rfl
            | cons a₀ atail =>
              cases atail with
              | nil => rfl
              | cons a₁ atail =>
                cases atail with
                | cons _ _ => rfl
                | nil =>
                  cases b with
                  | nil => rfl
                  | cons b₀ btail =>
                    cases btail with
                    | nil => rfl
                    | cons b₁ btail =>
                      cases btail with
                      | cons _ _ => rfl
                      | nil =>
                        cases c with
                        | nil => rfl
                        | cons c₀ ctail =>
                          cases ctail with
                          | cons _ _ => rfl
                          | nil =>
                            obtain ⟨u,H⟩ := D [a₀,a₁] (by simp)
                            obtain ⟨v,J⟩ := D [b₀,b₁] (by simp)
                            have HA := H a₀ (by simp)
                            have HB := J b₀ (by simp)
                            exact corners_transport F n a₀ a₁ b₀ b₁ c₀ (HA.1.trans (H a₁ (by simp)).1.symm)
                              (HB.1.trans (J b₁ (by simp)).1.symm) HA.2 HB.2 (S [c₀] (by simp) c₀ (by simp))

/-- Re-encoding preserves the matching differences and the centered corner,
as well as the three layer occupancies. -/
theorem goodShape_normalized {r : ℕ} (F : RankFrame r) (xs : List RawPoint) (B : ∀ p∈xs,p.2<2^r) :
    goodSupportShape (xs.map F.decode)=goodSupportShape xs := by
  unfold goodSupportShape
  dsimp only
  rw [group_transport F xs B,List.length_map]
  rw [check_filter_map _ _ _ _ (fun p=>by rw [List.length_map]),
    check_filter_map _ _ _ _ (fun p=>by rw [List.length_map])]
  apply computed_groups_transport
  · intro g G
    obtain ⟨l,H⟩ := group_membership xs g (List.mem_filter.1 G).1
    exact ⟨l,fun p P=>⟨(H p P).2,B p (H p P).1⟩⟩
  · intro g G p P
    obtain ⟨_,H⟩ := group_membership xs g (List.mem_filter.1 G).1
    exact B p (H p P).1

end P0302


