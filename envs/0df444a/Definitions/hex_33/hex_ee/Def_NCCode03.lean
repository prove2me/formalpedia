-- Prove2me | Definitions.hex_33.hex_ee.Def_NCCode03
-- name    : NCCode03
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:16:06.105001+00:00
-- url     : https://prove2.me/theorems/33ee5ee0-be53-543e-a7e8-7d929be661c3
-- title:
--   Conditional records in the entropy comparison
-- statement:
--   The comparison experiment associates records to the chosen coordinates and to the measurements on surviving registers. Its conditional distributions specify the deletion, recovery and comparison steps used to bound the entropy loss.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.PivotModel, Noncomputability.PivotReadModel, Noncomputability.ComparisonModel, Noncomputability.ClusterModel.

import Definitions.hex_8c.hex_aa.Def_NCCode02
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Nat.Log

/- Noncomputability.PivotModel -/
section
/-! # Ordered pivots on the physical comparisons -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)
abbrev Ranks (n m : ℕ) := Fin n → Option (Fin m)
abbrev Differences (b n : ℕ) := Fin n × Fin n → Word b

variable {n m b : ℕ}

/-- An absent label is allowed at an isolated vertex or a noncandidate. -/
def earlier (v : Option (Fin m)) (k : Fin m) : Prop := ∀ s, v = some s → s < k

def group (l : Ranks n m) (k : Fin m) : Masks n := univ.filter fun i => l i = some k

/-- Labels are given in physical order on both sides. True means the
second symbol is the pivot for this class. The tag is indexed by the
physical first port, which can be used at most once. -/
structure Ordered (side : Fin m → Bool) (σ : Equiv.Perm (Fin n)) (a c : Widths n)
    (E : Edges n) (l r tag : Ranks n m) : Prop where
  aligned : ∀ i, l i = r (σ i)
  zeroX : ∀ i k, l i = some k → side k = false → a i = none
  zeroY : ∀ j k, r j = some k → side k = true → c j = none
  step : ∀ i j k, (i,j) ∈ E → tag i = some k →
    if side k then r j = some k ∧ earlier (l i) k
    else l i = some k ∧ earlier (r j) k

def subset (second : Bool) (E : Edges n) (tag : Ranks n m) (k : Fin m) : Masks n :=
  (E.filter fun e => tag e.1 = some k).image (if second then Prod.snd else Prod.fst)

def diffs (E : Edges n) (x y : Rows b n) : Differences b n :=
  fun e => if e ∈ E then x e.1 - y e.2 else 0

def block (tag : Ranks n m) (k : Fin m) (v : Differences b n) : Differences b n :=
  fun e => if tag e.1 = some k then v e else 0

/-- Give all words outside the current class. Inside the class give
only the ordinary partner observations. -/
def outside (l : Ranks n m) (k : Fin m) (x : Rows b n) := retain x (group l k)ᶜ

def reports (a c : Widths n) (h : Tables b n) (x y : Rows b n) :=
  (message (draws a h.1) x,message (draws c h.2) y)

def hidden (l r : Ranks n m) (k : Fin m) (x y : Rows b n) :=
  (outside l k x,outside r k y)

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.PivotReadModel -/
section
/-! # Physical observations, private class labels and the entropy target -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- The physical flags F determine which pairs of ports are compared.
Tag and the two label lists are accounting variables only. -/
structure Experiment (Ω F : Type) (b n m : ℕ) where
  side : Fin m → Bool
  X : Ω → Rows b n
  Y : Ω → Rows b n
  σ : Ω → Equiv.Perm (Fin n)
  h : Ω → Tables b n
  flag : Ω → F
  edges : F → Edges n
  a : Ω → Widths n
  c : Ω → Widths n
  l : Ω → Ranks n m
  r : Ω → Ranks n m
  tag : Ω → Ranks n m

namespace Experiment
variable {Ω F : Type} {b n m : ℕ} (P : Experiment Ω F b n m)

def E (t : Ω) := P.edges (P.flag t)
def valid := ∀ t, Ordered P.side (P.σ t) (P.a t) (P.c t) (P.E t) (P.l t) (P.r t) (P.tag t)
def labels (t : Ω) := (P.l t,P.r t,P.a t,P.c t)
def marks (t : Ω) := (P.flag t,P.tag t)
def record (t : Ω) := (P.X t,P.Y t,P.σ t,P.h t,P.labels t)
def output (t : Ω) := reports (P.a t) (P.c t) (P.h t) (P.X t) (P.Y t)
def Z (t : Ω) := (P.flag t,P.h t,P.output t)
def W (t : Ω) := diffs (P.E t) (P.X t) (P.Y t)

variable (k : Fin m)

def src (t : Ω) := if P.side k then P.Y t else P.X t
def dst (t : Ω) := if P.side k then P.X t else P.Y t
def perm (t : Ω) := if P.side k then (P.σ t).symm else P.σ t
def J (t : Ω) := group (if P.side k then P.r t else P.l t) k
def I (t : Ω) := subset (P.side k) (P.E t) (P.tag t) k
def drawAt (t : Ω) := draws (if P.side k then P.a t else P.c t)
  (if P.side k then (P.h t).1 else (P.h t).2)
def U (t : Ω) :=
  (P.h t,P.labels t,hidden (P.l t) (P.r t) k (P.X t) (P.Y t),P.output t)
def part (t : Ω) := block (P.tag t) k (P.W t)
def revealed (t : Ω) := (P.Z t,P.tag t,fun i : Fin k.val => P.part (Fin.castLE k.isLt.le i) t)
def pivots (t : Ω) := retain (P.src k t) (P.I k t)
def target (t : Ω) :=
  ∑ i ∈ P.I k t, (missing b (P.drawAt k t (P.perm k t i)) : ℝ)

/-- One public instruction per physical first port is enough for the
proof to identify the pivots. Only the entropy of marks is charged. -/
def sparse [Fintype Ω] (w : Ω → ℝ) (δ : ℝ) :=
  ∀ j, Rare w P.record (P.I j) δ

end Experiment

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.ComparisonModel -/
section
/-! # One experiment for the erased tuple and retained differences -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- A choice of ordinary arrows among the mutually nominated pairs.
All other executions, including equality checks, erase without keeping a
difference. The base sample includes the two arrays and the public hashes. -/
structure Test (D : Type) (b n Δ : ℕ) where
  G : Nomination.Graph n Δ
  base : D → ℝ
  X : D → Rows b n
  Y : D → Rows b n
  h : D → Tables b n
  p : Fin n → Port n → ℝ
  r : Fin n → Port n → ℝ
  arrows : Flags n → Edges n

namespace Test
variable {D Ω : Type} {b n Δ : ℕ} (T : Test D b n Δ)

def w := mass T.base T.p T.r
def X₀ (t : Noncomputability.Sampling.Nomination.Trial D n) := T.X t.1
def Y₀ (t : Noncomputability.Sampling.Nomination.Trial D n) := T.Y t.1
def V := erasedPair T.G T.X T.Y
def O := ordinary T.G T.X T.Y T.h
def W (t : Noncomputability.Sampling.Nomination.Trial D n) := diffs (T.arrows t.2) (T.X t.1) (T.Y t.1)
def σ (π : Rule b n) (d : D) := π (T.X d,T.Y d)
def charge (π : Rule b n) [Fintype D] :=
  (b : ℝ) * (∑ t, T.w t * erasedWidth T.G (T.σ π) t)

/-- The probabilistic hypotheses concern the original sampling experiment.
The matching cost and deficits will be charged only at the stated rates. -/
structure Valid [Fintype D] (q κ : ℝ) : Prop where
  even : 2 ∣ b
  hκ : 0 < κ
  pos : ∀ d, 0 ≤ T.base d
  one : ∑ d, T.base d = 1
  hx : ∀ a y, law T.base (fun d => (T.h d,T.X d)) (y,a) = law T.base T.h y * law T.base T.X a
  hy : ∀ a y, law T.base (fun d => (T.h d,T.Y d)) (y,a) = law T.base T.h y * law T.base T.Y a
  hp : Bounds T.p q κ
  hr : Bounds T.r q κ
  pp : ∀ i, ∑ x, T.p i x = 1
  rr : ∀ i, ∑ x, T.r i x = 1
  support : ∀ t, T.w t ≠ 0 →
    (∀ i j, t.2.1 i = .inr j → j ∈ T.G.first i) ∧
    (∀ j i, t.2.2 j = .inr i → i ∈ T.G.second j)
  executed : ∀ t : Noncomputability.Sampling.Nomination.Trial D n, ∀ e ∈ T.arrows t.2, executes T.G t e.1 e.2

/-- The extension is only for the analysis. For instance the isolated
vertices can receive fresh independent labels. No label is a channel output. -/
def lift (π : Rule b n) (f : Ω → Noncomputability.Sampling.Nomination.Trial D n) (side : Fin 6 → Bool)
    (l r tag : Ω → Ranks n 6) : Experiment Ω (Flags n) b n 6 where
  side := side
  X := fun s => T.X (f s).1
  Y := fun s => T.Y (f s).1
  σ := fun s => T.σ π (f s).1
  h := fun s => T.h (f s).1
  flag := fun s => (f s).2
  edges := T.arrows
  a := fun s => post (firstW (f s)) (erasedX T.G (f s))
  c := fun s => post (secondW (f s)) (erasedY T.G (f s))
  l := l
  r := r
  tag := tag

def defect [Fintype D] :=
  max ((n:ℝ)*b - bits (law T.base T.X)) ((n:ℝ)*b - bits (law T.base T.Y))

end Test

/-- The first term pays for label lists and flag entropies. The last two
terms are proportional to the probabilities of erasure and pivot selection. -/
def overhead (n Δ : ℕ) (K d q κ δ : ℝ) :=
  8*(n:ℝ) + 6*(2*(n:ℝ)*QIT.log2 ((Δ:ℝ)+3) + 3*n) +
  (Δ:ℝ)*(6*q^2/κ^2) * (3*K + 2*(d + 6*n)) + 6*δ * (3*K + 2*(d + 12*n))

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.ClusterModel -/
section
/-! # Components in the graph on matched vertices -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {n : ℕ}

/-- A physical arrow (i,j) joins vertex i to the vertex matched with j. -/
def ends (σ : Equiv.Perm (Fin n)) (e : Fin n × Fin n) : Masks n := {e.1,σ.symm e.2}

def vertices (σ : Equiv.Perm (Fin n)) (C : Edges n) : Masks n := C.biUnion (ends σ)

/-- Every proper nonempty set of arrows can be extended across its boundary. -/
def Connected (σ : Equiv.Perm (Fin n)) (C : Edges n) : Prop :=
  ∀ A ⊆ C, A.Nonempty → A ≠ C →
    ∃ e ∈ C \ A, ∃ i ∈ ends σ e, i ∈ vertices σ A

/-- An entire component with at least one edge. -/
structure Component (σ : Equiv.Perm (Fin n)) (E C : Edges n) : Prop where
  sub : C ⊆ E
  nonempty : C.Nonempty
  conn : Connected σ C
  closed : ∀ e ∈ E, ∀ i ∈ ends σ e, i ∈ vertices σ C → e ∈ C

/-- The class of an isolated vertex is empty. -/
def cluster (σ : Equiv.Perm (Fin n)) (E : Edges n) (i : Fin n) : Edges n :=
  E.filter fun e => ∃ C, Component σ E C ∧ i ∈ vertices σ C ∧ e ∈ C

/-- Physical pairs that can receive a mutual nomination. -/
def Possible {Δ : ℕ} (G : Nomination.Graph n Δ) (C : Edges n) : Prop :=
  ∀ e ∈ C, e.2 ∈ G.first e.1 ∧ e.1 ∈ G.second e.2

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.TraceModel -/
section
/-! # Linear order along a connected set of arrows -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {n : ℕ}

/-- At most one incoming and one outgoing arrow per matched vertex. -/
structure Simple (C : Edges n) : Prop where
  tail : ∀ e ∈ C, ∀ f ∈ C, e.1 = f.1 → e = f
  head : ∀ e ∈ C, ∀ f ∈ C, e.2 = f.2 → e = f

/-- In traversal order the second port of one arrow is matched to the
first port of the next. The last may lead back to the first. -/
structure Trace (σ : Equiv.Perm (Fin n)) (C : Edges n) where
  pos : 0 < C.card
  order : Fin C.card ≃ ↥C
  step : ∀ i j : Fin C.card, j.val = i.val + 1 → (order i).val.2 = σ (order j).val.1

namespace Trace
variable {σ : Equiv.Perm (Fin n)} {C : Edges n} (L : Trace σ C)

def start : Fin C.card := ⟨0,L.pos⟩
def last : Fin C.card := ⟨C.card-1,Nat.sub_lt L.pos Nat.one_pos⟩
def src (i : Fin C.card) := (L.order i).val.1
def dst (i : Fin C.card) := (L.order i).val.2
def closed := L.dst L.last = σ (L.src L.start)

end Trace

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.NearModel -/
section
/-! # Local enumeration of small components in the nomination graph -/

namespace Noncomputability.Sampling.Pivot
open Finset

variable {n Δ : ℕ}

/-- The two lists at a vertex provide all possible incident arrows. A list
may additionally contain pairs for which only one nomination is permitted. -/
def incidentList (G : Nomination.Graph n Δ) (σ : Equiv.Perm (Fin n)) (i : Fin n) : Edges n :=
  (G.first i).image (fun j => (i,j)) ∪ (G.second (σ i)).image (fun k => (k,σ i))

/-- Keep the current set, or add one arrow that touches it. -/
def extensions (G : Nomination.Graph n Δ) (σ : Equiv.Perm (Fin n)) (C : Edges n) :
    Finset (Edges n) :=
  insert C ((vertices σ C).biUnion fun i => (incidentList G σ i).image (fun e => insert e C))

/-- Start at a single arrow incident to i and extend at most twice. -/
def nearby (G : Nomination.Graph n Δ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    Finset (Edges n) :=
  (((incidentList G σ i).image (fun e => ({e} : Edges n))).biUnion
    (extensions G σ)).biUnion (extensions G σ)

/-- The bound uses only the maximum number of nominations at a port. -/
def nearCount (Δ : ℕ) : ℕ := 2*Δ * (1 + 2*(2*Δ)) * (1 + 4*(2*Δ))

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.WipeModel -/
section
/-! # Removing both nominations of every comparison in a component -/

namespace Noncomputability.Sampling.Pivot
open Nomination Finset

/-- Reset the two sets of endpoints in physical port order. Only
the public choices change, with no change to the arrays or tables. -/
def wipe {D : Type} {n : ℕ} (t : Noncomputability.Sampling.Nomination.Trial D n) (C : Edges n) : Noncomputability.Sampling.Nomination.Trial D n :=
  (t.1, (fun i => if i ∈ C.image Prod.fst then .inl none else t.2.1 i),
    fun j => if j ∈ C.image Prod.snd then .inl none else t.2.2 j)

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.LocalPivotModel -/
section
/-! # A local choice of labels on short components and a uniform auxiliary tape -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- A rule sees the matching, both lists of surviving widths, and only
the arrows of the component being labelled. The labels are in matched
vertex order. The tags are indexed by physical tails. -/
structure Policy (n : ℕ) where
  side : Fin 6 → Bool
  label : Equiv.Perm (Fin n) → Widths n → Widths n → Edges n → Ranks n 6
  mark : Equiv.Perm (Fin n) → Widths n → Widths n → Edges n → Ranks n 6

/-- Independently choose one of seven labels at every vertex. Only the
choices at vertices outside the short components will be used. -/
abbrev Aug (D : Type) (n : ℕ) := Noncomputability.Sampling.Nomination.Trial D n × Ranks n 6

/-- The constants count the possible components and the old labels on
their vertices. The dimension and the word width do not enter. -/
def pivotRate (Δ : ℕ) (q κ : ℝ) :=
  ((nearCount Δ * 7^6 : ℕ) : ℝ) * (q^2 / κ^2)

namespace Test

variable {D : Type} {n Δ b : ℕ} (T : Test D b n Δ)

/-- A fixed set of potential comparisons distinguishes ordinary arrows
from equality checks. Nomination, not the labels, determines execution. -/
def LocalArrows : Prop :=
  ∃ A : Edges n, ∀ t : Noncomputability.Sampling.Nomination.Trial D n, ∀ e, e ∈ T.arrows t.2 ↔ e ∈ A ∧ executes T.G t e.1 e.2

def auxMass (s : Aug D n) := T.w s.1 / Fintype.card (Ranks n 6)

def left (t : Noncomputability.Sampling.Nomination.Trial D n) := post (firstW t) (erasedX T.G t)
def right (t : Noncomputability.Sampling.Nomination.Trial D n) := post (secondW t) (erasedY T.G t)

variable (π : Rule b n)
def piece (t : Noncomputability.Sampling.Nomination.Trial D n) := cluster (T.σ π t.1) (T.arrows t.2)

/-- For a second-side pivot, look up its vertex on the first side. -/
def root (second : Bool) (i : Fin n) (t : Noncomputability.Sampling.Nomination.Trial D n) :=
  if second then (T.σ π t.1).symm i else i

def chosen (second : Bool) (i : Fin n) (s : Aug D n) :=
  T.piece π s.1 (T.root π second i s.1)

variable (P : Policy n)

def rawLabel (s : Aug D n) (i : Fin n) : Option (Fin 6) :=
  let C := T.piece π s.1 i
  if C.Nonempty ∧ C.card ≤ 3 then
    P.label (T.σ π s.1.1) (T.left s.1) (T.right s.1) C i
  else s.2 i

/-- Exclude a vertex from a class if its pivot symbol is visible. -/
def labelAt (s : Aug D n) (i : Fin n) : Option (Fin 6) :=
  match T.rawLabel π P s i with
  | none => none
  | some k =>
    if (if P.side k then T.right s.1 (T.σ π s.1.1 i) else T.left s.1 i) = none then some k
    else none

def tagAt (s : Aug D n) (i : Fin n) : Option (Fin 6) :=
  let C := T.piece π s.1 i
  if C.Nonempty ∧ C.card ≤ 3 then
    P.mark (T.σ π s.1.1) (T.left s.1) (T.right s.1) C i
  else none

def experiment : Experiment (Aug D n) (Flags n) b n 6 :=
  T.lift π Prod.fst P.side (T.labelAt π P)
    (fun s j => T.labelAt π P s ((T.σ π s.1.1).symm j)) (T.tagAt π P)

/-- On the cancelled vertices set the auxiliary choices to the original
raw labels. The newly isolated vertices then reproduce the same record. -/
def erasePiece (C : Edges n) (s : Aug D n) : Aug D n :=
  (wipe s.1 C,fun j => if j ∈ vertices (T.σ π s.1.1) C then T.rawLabel π P s j else s.2 j)

def eraseAt (second : Bool) (i : Fin n) (s : Aug D n) :=
  T.erasePiece π P (T.chosen π second i s) s

end Test

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.CreditModel -/
section
/-! # The arrow count less the cycle and endpoint losses -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {n : ℕ}

/-- Credit in units of a full symbol for one comparison. -/
def credit (side : Fin 6 → Bool) (σ : Equiv.Perm (Fin n)) (a c : Widths n)
    (tag : Ranks n 6) (e : Fin n × Fin n) : ℝ :=
  match tag e.1 with
  | none => 0
  | some k => 1 - fraction (if side k then a (σ.symm e.2) else c (σ e.1))

/-- Every nonempty component appears once, including loops. -/
def pieces (σ : Equiv.Perm (Fin n)) (E : Edges n) :=
  E.image fun e => cluster σ E e.1

namespace Trace
variable {σ : Equiv.Perm (Fin n)} {C : Edges n} (L : Trace σ C)

/-- One lost symbol on a cycle, or the product of the two surviving
endpoint widths on a path. -/
def penalty (a c : Widths n) : ℝ :=
  if L.closed then 1 else fraction (c (σ (L.src L.start))) * fraction (a (σ.symm (L.dst L.last)))

end Trace

def toll (σ : Equiv.Perm (Fin n)) (a c : Widths n) (C : Edges n) : ℝ :=
  if h : Nonempty (Trace σ C) then (Classical.choice h).penalty a c else 0

def netWidth (σ : Equiv.Perm (Fin n)) (a c : Widths n) (E : Edges n) : ℝ :=
  (E.card : ℝ) - ∑ C ∈ pieces σ E, toll σ a c C

namespace Test
variable {D : Type} {b Δ : ℕ} (T : Test D b n Δ)

/-- The second array is either read in full or absent on supported trials. -/
def BinarySecond := ∀ t : Noncomputability.Sampling.Nomination.Trial D n, T.w t ≠ 0 → ∀ j, T.right t j ≠ some false

def net (π : Rule b n) (t : Noncomputability.Sampling.Nomination.Trial D n) :=
  netWidth (T.σ π t.1) (T.left t) (T.right t) (T.arrows t.2)

end Test

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.AllArrowsModel -/
section
/-! # Comparisons with no separate equality checks -/

namespace Noncomputability.Sampling.Pivot.Test
open Nomination

/-- Every mutual nomination that executes retains a difference. -/
def AllArrows {D : Type} {b n Δ : ℕ} (T : Test D b n Δ) : Prop :=
  ∀ t : Noncomputability.Sampling.Nomination.Trial D n, ∀ e, e ∈ T.arrows t.2 ↔ executes T.G t e.1 e.2

end Noncomputability.Sampling.Pivot.Test
end

/- Noncomputability.ComparisonReadModel -/
section
/-! # The alphabet of the ordinary observation in a nomination test -/

namespace Noncomputability.Sampling.Pivot.Test
open Sharing Nomination

/-- Public flags, public tables, and the two arrays of surviving messages. -/
abbrev Observed (b n : ℕ) :=
  Flags n × Tables b n × (Fin n → Word b × Word (b/2)) × (Fin n → Word b × Word (b/2))

end Noncomputability.Sampling.Pivot.Test
end

/- Noncomputability.EndpointModel -/
section
/-! # The cycle count plus the missing fractions at path endpoints -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {n : ℕ}

/-- A cycle costs one full word. A path costs the product of the
unseen fractions on the two exterior ports, before erasure. -/
def endpointLoss (σ : Equiv.Perm (Fin n)) (a c : Widths n) (C : Edges n) : ℝ :=
  if h : Nonempty (Trace σ C) then
    let L := Classical.choice h
    if L.closed then 1 else
      (1 - fraction (c (σ (L.src L.start)))) * (1 - fraction (a (σ.symm (L.dst L.last))))
  else 0

namespace Test
variable {D : Type} {Δ b : ℕ} (T : Test D b n Δ)

def pathLoss (π : Rule b n) (t : Noncomputability.Sampling.Nomination.Trial D n) :=
  ∑ C ∈ pieces (T.σ π t.1) (T.arrows t.2),
    endpointLoss (T.σ π t.1) (firstW t) (secondW t) C

end Test

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.MeanLossModel -/
section
/-! # Averaging the path and cycle term over public choices -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {n : ℕ}

/-- First ports where the two matchings differ. -/
def moved (σ τ : Equiv.Perm (Fin n)) := univ.filter fun i => σ i ≠ τ i

/-- The realized loss in (10), before averaging over flags. -/
def graphLoss (σ : Equiv.Perm (Fin n)) (a c : Widths n) (E : Edges n) :=
  ∑ C ∈ pieces σ E, endpointLoss σ a c C

namespace Test
variable {D : Type} {b Δ : ℕ} (T : Test D b n Δ)

def flagMass (z : Flags n) := (∏ i, T.p i (z.1 i)) * ∏ j, T.r j (z.2 j)

/-- The function F in (10) evaluated on a fixed matching. -/
def meanLoss (σ : Equiv.Perm (Fin n)) :=
  ∑ z : Flags n, T.flagMass z * graphLoss σ (fun i => width (z.1 i))
    (fun j => width (z.2 j)) (T.arrows z)

end Test

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.ShortValueModel -/
section
/-! # Short contributions to the comparison cost at fixed matching -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {n : ℕ}

/-- Connected sets of at most three ordinary arrows, with no repeated
port. The orientations are those of the physical pairs, even on a cycle. -/
def shortSets (σ : Equiv.Perm (Fin n)) (G : Edges n) :=
  G.powerset.filter fun C => C.Nonempty ∧ Connected σ C ∧ C.card ≤ 3 ∧ Simple C

/-- The mean visible fraction of the symbol at port i. -/
def meanFraction (p : Fin n → Port n → ℝ) (i : Fin n) :=
  ∑ u, p i u * fraction (width u)

/-- A cycle has no unused ports. An open path has one unused port on
each side. The same formula handles both cases. -/
def walkValue (σ : Equiv.Perm (Fin n)) (x y : Fin n → ℝ) (z : ℝ) (C : Edges n) :=
  z ^ C.card * ((∏ j ∈ (vertices σ C).image σ \ C.image Prod.snd, (1 - y j)) *
    ∏ i ∈ vertices σ C \ C.image Prod.fst, (1 - x i))

def shortValue (σ : Equiv.Perm (Fin n)) (G : Edges n) (x y : Fin n → ℝ) (z : ℝ) :=
  ∑ C ∈ shortSets σ G, walkValue σ x y z C

namespace Test
variable {D : Type} {b Δ : ℕ} (T : Test D b n Δ)

/-- The ordinary pairs and their two nomination probabilities. The
remaining choices at a port may include a separate check. -/
structure ExactArrows (G : Edges n) (q : ℝ) : Prop where
  rule : ∀ w : Flags n, ∀ e, e ∈ T.arrows w ↔
    e ∈ G ∧ w.1 e.1 = .inr e.2 ∧ w.2 e.2 = .inr e.1
  first : ∀ e ∈ G, T.p e.1 (.inr e.2) = q
  second : ∀ e ∈ G, T.r e.2 (.inr e.1) = q

end Test

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.CheckModel -/
section
/-! # Diagonal checks executed alongside ordinary comparisons -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {n : ℕ}

/-- A representative is checked only if both its ports nominate one another. -/
def checks (S : Masks n) (w : Flags n) :=
  S.filter fun i => w.1 i = .inr i ∧ w.2 i = .inr i

/-- Erasure of a fixed pair costs one symbol. Elsewhere the two
exterior observations reduce the cost of erasing two symbols. -/
def checkCost (σ : Equiv.Perm (Fin n)) (x y : Fin n → ℝ) (i : Fin n) : ℝ :=
  if σ i = i then 1 else 2 - y (σ i) - x (σ.symm i)

namespace Test
variable {D : Type} {b Δ : ℕ} (T : Test D b n Δ)

/-- Distinguish ordinary comparisons, which retain a difference, from
the diagonal checks. These are all the executions. -/
structure ExactChecks (S : Masks n) (q : ℝ) : Prop where
  rule : ∀ t : Noncomputability.Sampling.Nomination.Trial D n, ∀ i j, executes T.G t i j ↔
    (i,j) ∈ T.arrows t.2 ∨ (i = j ∧ i ∈ checks S t.2)
  separate : ∀ w, ∀ i ∈ checks S w, (i,i) ∉ T.arrows w
  first : ∀ i ∈ S, T.p i (.inr i) = q^3
  second : ∀ i ∈ S, T.r i (.inr i) = q^3

/-- The exterior fractions after every erasure, including other checks. -/
def checkTotal (S : Masks n) (σ : Equiv.Perm (Fin n)) (t : Noncomputability.Sampling.Nomination.Trial D n) :=
  ∑ i ∈ checks S t.2, checkCost σ (fraction ∘ T.left t) (fraction ∘ T.right t) i

end Test

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.DeletionModel -/
section
/-! # Classical deletion test before the comparison stages -/

noncomputable section
namespace Noncomputability.Sampling
open Control Survival Switching Finset
open scoped Classical
set_option synthInstance.maxSize 8192

variable {b n : ℕ}

/-- The pre-deletion observation types and the set of marked raw reports. -/
abbrev Plan (b n : ℕ) := (Fin n → Draw b) × Masks n

def markedRaw (D : Plan b n) : Prop := ∀ i ∈ D.2, (D.1 i).1 = some true

/-- Keep all unmarked observations and the marked observations in I.
The unused hash is still public at a deleted position. -/
def surviving (D : Plan b n) (I : Masks n) (i : Fin n) : Draw b :=
  if i ∈ D.2 ∧ i ∉ I then (none,(D.1 i).2) else D.1 i

def kept (D : Plan b n) (I : Masks n) (x : Rows b n) :=
  message (surviving D I) x

/-- Both sets of public choices and all surviving observations.
The two masks of independent survival coins are fixed in this expression. -/
def remaining (D E : Plan b n) (I J : Masks n) (z : Arrays b n) :=
  (D,E,kept D I z.1,kept E J z.2)

/-- Entropy of all marked symbols given the public data and surviving
reports. The joint law of the arrays and the two plans is arbitrary.
The independent survival masks have rate 1-r. -/
def deletionLoss {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (r : ℝ)
    (z : Ω → Arrays b n) (D E : Ω → Plan b n) : ℝ :=
  ∑ I : Masks n, maskMass (1-r) I * ∑ J : Masks n, maskMass (1-r) J *
    given w (fun t => (retain (z t).2 (E t).2,retain (z t).1 (D t).2))
      (fun t => remaining (D t) (E t) I J (z t))

/-- Mean missing width of one observation after a marked raw deletion. -/
def meanMissing (r : ℝ) (D : Plan b n) (i : Fin n) : ℝ :=
  (missing b (D.1 i) : ℝ) + if i ∈ D.2 then r*b else 0

end Noncomputability.Sampling
end
end

/- Noncomputability.DeletionCostModel -/
section
/-! # Pair costs for the two deletion stages -/

noncomputable section
namespace Noncomputability.Sampling
open Finset

variable {b N n k : ℕ}

/-- Complete the surviving first reports on partners of marked second
positions. Then complete the original second reports on partners of
marked first positions. -/
def pairCharge (r : ℝ) (D E : Plan b N) (i j : Fin N) : ℝ :=
  (if j ∈ E.2 then meanMissing r D i else 0) +
  (if i ∈ D.2 then (missing b (E.1 j) : ℝ) else 0)

/-- Draw both plans independently of the arrays and of one another. -/
def planLaw {I J : Type} (q : Arrays b N → ℝ) (v : I → ℝ) (w : J → ℝ)
    (t : Arrays b N × I × J) : ℝ := q t.1 * (v t.2.1 * w t.2.2)

/-- Activation and switching are measured before the final deletions.
The rates of marked positions include the initial probability of
observing the corresponding raw symbol. -/
structure PublicPlans {I J : Type} [Fintype I] [Fintype J]
    (v : I → ℝ) (w : J → ℝ) (D : I → Plan b N) (E : J → Plan b N)
    (typeOf : Fin N → Fin k) (x a p : ℝ) : Prop where
  first_nn : ∀ i, 0 ≤ v i
  first_one : ∑ i, v i = 1
  second_nn : ∀ j, 0 ≤ w j
  second_one : ∑ j, w j = 1
  first_raw : ∀ i, markedRaw (D i)
  second_raw : ∀ j, markedRaw (E j)
  first_mark : ∀ s, (∑ i, if s ∈ (D i).2 then v i else 0) =
    a * (((typeOf s).val + 1 : ℝ) / k)
  second_mark : ∀ s, (∑ j, if s ∈ (E j).2 then w j else 0) =
    p * (((typeOf s).val + 1 : ℝ) / k)
  first_width : ∀ s, (∑ i, v i * (missing b ((D i).1 s) : ℝ)) = b * (1-x)
  second_width : ∀ s, (∑ j, w j * (missing b ((E j).1 s) : ℝ)) = b * (1-p)

/-- Conjugate a permutation of the array indices by the numbering of ports. -/
def typedRule (e : Repair.Port n (Fin k) ≃ Fin N) (π : Rule b N) (z : Arrays b N) :
    Repair.Matching n (Fin k) := (e.trans (π z)).trans e.symm

def planLoss {I J : Type} [Fintype I] [Fintype J] (q : Arrays b N → ℝ)
    (v : I → ℝ) (w : J → ℝ) (D : I → Plan b N) (E : J → Plan b N) (p : ℝ) :=
  deletionLoss (planLaw q v w) (p^3) Prod.fst (fun t => D t.2.1) (fun t => E t.2.2)

end Noncomputability.Sampling
end
end

/- Noncomputability.CheckRepairModel -/
section
/-! # Counts at the representative types -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open PermutationTest

variable {m k N : ℕ} (e : Repair.Port m (Fin k) ≃ Fin N) (U : Finset (Fin k))

/-- Check the representatives at every site in the chosen numbering. -/
def representatives := (univ ×ˢ U).image e

/-- Mean number of fresh symbols conditional on a check at each
representative and on the array pair. The equality bit stays hidden. -/
def freshSymbols (γ : Fin k → ℝ) (E : Repair.Port m (Fin k) → Bool) :=
  ∑ i ∈ univ ×ˢ U, (1 + γ i.2 * (1 - ((E i).toNat : ℝ)))

/-- Equality of the measured entries at a representative. -/
def agrees {b : ℕ} (z : Arrays b N) (i : Repair.Port m (Fin k)) :=
  decide (z.1 (e i) = z.2 (e i))

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.FreshCountModel -/
section
/-! # Fresh symbols at executed checks -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.Test
open Nomination Finset

variable {D : Type} {n b Δ m k : ℕ} (T : Test D b n Δ)
    (e : Repair.Port m (Fin k) ≃ Fin n) (U : Finset (Fin k))

/-- Each executed check supplies a uniform symbol. On disagreement it
supplies a second independent symbol with the indicated probability. -/
def freshCount (γ : Fin k → ℝ) (t : Noncomputability.Sampling.Nomination.Trial D n) : ℝ :=
  ∑ i ∈ univ ×ˢ U, if e i ∈ checks (representatives e U) t.2 then
    1 + γ i.2 * (1 - ((agrees e (T.X t.1,T.Y t.1) i).toNat : ℝ)) else 0

end Noncomputability.Sampling.Pivot.Test
end
end

/- Noncomputability.FreshWordsModel -/
section
/-! # Independent fresh words in the selected output registers -/

namespace Noncomputability.Sampling
open Sharing

/-- The words on s are uniform and independent. All other words are
fixed to zero. The inverse cut restores the physical register order. -/
noncomputable def freshWords {I : Type} [Fintype I] [DecidableEq I]
    (s : Finset I) (b : ℕ) : QIT.State (I → Word b) :=
  ((QIT.State.maximallyMixed (Cyclic.Words (Word b) s)).prod
    (QIT.Classical.basisState (0 : Cyclic.Words (Word b) sᶜ))).reindex
      (Cyclic.cut (Word b) s).symm

end Noncomputability.Sampling
end

/- Noncomputability.FreshOutputModel -/
section
/-! # Conditional preparation and the public coins -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

abbrev Slot (m k : ℕ) := Repair.Port m (Fin k) × Bool
abbrev Coins (m k : ℕ) := Repair.Port m (Fin k) → Bool
abbrev Strings (m k b : ℕ) := Slot m k → Word b

namespace Test
variable {D : Type} {n b Δ m k : ℕ} (T : Test D b n Δ)
    (e : Repair.Port m (Fin k) ≃ Fin n) (U : Finset (Fin k))

/-- Only the first word is always fresh at an executed check.
The second requires a disagreement and a successful coin. -/
def liveSlots (t : Noncomputability.Sampling.Nomination.Trial D n) (c : Coins m k) : Finset (Slot m k) :=
  ((univ ×ˢ U) ×ˢ univ).filter fun j =>
    e j.1 ∈ checks (representatives e U) t.2 ∧
      (j.2 = false ∨ c j.1 = true ∧ agrees e (T.X t.1,T.Y t.1) j.1 = false)

/-- Only the bias of a coin on trials where it is used will matter. -/
structure CoinLaw (γ : Fin k → ℝ) (p : Noncomputability.Sampling.Nomination.Trial D n → Coins m k → ℝ) : Prop where
  nonnegative : ∀ t c, 0 ≤ p t c
  mass : ∀ t, ∑ c, p t c = T.w t
  success : ∀ t i, i ∈ univ ×ˢ U → e i ∈ checks (representatives e U) t.2 →
    (∑ c, if c i = true then p t c else 0) = T.w t * γ i.2

/-- The distribution of the fresh registers agrees with the flag
experiment. Group the residual states by this choice. The output
mixture omits the label of the group. -/
structure Appends [Fintype D] {B : Type} [Fintype B] [DecidableEq B]
    (p : Noncomputability.Sampling.Nomination.Trial D n → Coins m k → ℝ) (ρ : QIT.State B)
    (ω : QIT.State (Strings m k b × B)) where
  side : QIT.Ensemble (Finset (Slot m k)) B
  before : side.averageState = ρ
  weights : ∀ S, (side.probs S : ℝ) =
    ∑ t, ∑ c, if T.liveSlots e U t c = S then p t c else 0
  after : ω.matrix = ∑ S, (side.probs S : ℝ) •
    ((freshWords S b).prod (side.states S)).matrix

end Test

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.ComparisonScaleModel -/
section
/-! # A dimension-independent constant for comparison loss -/

noncomputable section
namespace Noncomputability.Sampling.Pivot

/-- The four summands cover public labels, recovery of erased symbols,
selection of pivots, and the tail of long components. -/
def comparisonConstant (Δ : ℕ) (A : ℝ) : ℝ :=
  (26 + 12 * |QIT.log2 ((Δ : ℝ) + 3)|) +
  24 * Δ * (5*A + 12) + 24 * (nearCount Δ * 7^6 : ℕ) * (5*A + 24) + 8 * Δ^4

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.ShortCycleModel -/
section
/-!
# The arrows of a short-relation network

A dart records both its designated relation and its position in that
relation. Keeping this provenance makes absence of parallel arrows a
property to prove, even when the underlying graph is viewed as a predicate.
-/

namespace Noncomputability.PermutationTest.Relations
variable {V : Type} (R : Relations V)

/-- The two traversals of a pair and the three steps of a triple. -/
inductive Dart where
  | forward (p : ↥R.pairs)
  | backward (p : ↥R.pairs)
  | first (t : ↥R.triples)
  | second (t : ↥R.triples)
  | third (t : ↥R.triples)
  deriving Fintype

def endpoints : R.Dart → V × V
  | .forward p => p.val
  | .backward p => p.val.swap
  | .first t => (t.val.1, t.val.2.1)
  | .second t => (t.val.2.1, t.val.2.2)
  | .third t => (t.val.2.2, t.val.1)

def Arrow (x y : V) : Prop := ∃ d : R.Dart, R.endpoints d = (x,y)

/-- Directed cycles of lengths two and three, counted up to cyclic rotation.
The statements do not need a distinct-vertices premise because loops are excluded. -/
structure ShortCycles : Prop where
  loopless : ∀ x, ¬ R.Arrow x x
  simple : Function.Injective R.endpoints
  two : ∀ x y, R.Arrow x y ∧ R.Arrow y x ↔ (x,y) ∈ R.pairs ∨ (y,x) ∈ R.pairs
  three : ∀ x y z, R.Arrow x y ∧ R.Arrow y z ∧ R.Arrow z x ↔
    (x,y,z) ∈ R.triples ∨ (y,z,x) ∈ R.triples ∨ (z,x,y) ∈ R.triples

end Noncomputability.PermutationTest.Relations
end

/- Noncomputability.IndependentPlanModel -/
section
/-! # Independent draws for a typed classical deletion experiment -/

noncomputable section
namespace Noncomputability.Sampling
open Switching Finset

/-- The extra bit records a mark for possible deletion. A hash is
preassigned regardless of the observation type. -/
abbrev MarkedDraw (b : ℕ) := Draw b × Bool
abbrev Marks (b N : ℕ) := Fin N → MarkedDraw b

variable {b N k : ℕ}

def isMarked (d : MarkedDraw b) : Bool :=
  (d.1.1 == some true) && d.2

def markPlan (s : Marks b N) : Plan b N :=
  (fun i => (s i).1, univ.filter fun i => isMarked (s i))

def typeShare (i : Fin k) : ℝ := ((i.val : ℝ)+1)/k

/-- A retained payload of rate θ is always unmarked. A raw activation
of rate a is marked in proportion to its type. Hashes are unmarked. -/
def markMass (θ a u t : ℝ) (d : MarkedDraw b) : ℝ :=
  (match d.1.1,d.2 with
   | some true,true => a*t
   | some true,false => θ+a*(1-t)
   | some false,false => u
   | none,false => 1-θ-a-u
   | _,_ => 0) / (Fintype.card (Hash b) : ℝ)

def markLaw (τ : Fin N → Fin k) (θ a u : ℝ) (s : Marks b N) :=
  ∏ i, markMass θ a u (typeShare (τ i)) (s i)

/-- First observe payloads, raw reports or hashes. Second observe the
payload on every switch. In either plan only marked full words can be deleted. -/
def typedLoss (q : Arrays b N → ℝ) (τ : Fin N → Fin k) (θ a u p : ℝ) :=
  planLoss q (markLaw τ θ a u) (markLaw τ 0 p 0) markPlan markPlan p

end Noncomputability.Sampling
end
end

/- Noncomputability.DeletionOutputModel -/
section
/-! # Simultaneous tests of the measured arrays -/

noncomputable section
namespace Noncomputability.Sampling
open Finset

/-- The original matching is chosen before assigning types to ports.
For each numbering it controls the typed deletion loss. A repair then
works for every subset of representative types. -/
def ReadoutTests {b N : ℕ} (q : Arrays b N → ℝ) (p Ξ : ℝ) : Prop :=
  let a := p * (2:ℝ)^(-60 : ℤ)/5
  let c := 35607808 * (18*17090328+132) * 5 * (2:ℝ)^60
  let K := c * Ξ / p^2
  ∃ π : Rule b N, Routes q π K ∧
    ∀ (n k : ℕ) (e : Repair.Port n (Fin k) ≃ Fin N),
      (typedLoss q (fun i => (e.symm i).2) (4/5) a a p ≤
        (n + 1 : ℝ) * b * Repair.Tdel (4/5+a+a/2) a p (Repair.rate (k := k) p) -
          (a * p ^ 7 * b / (2 * (k : ℝ) ^ 2)) *
            (∑ z, q z * Repair.mismatches (typedRule e π z)) +
          (2*c*p*Ξ + 4*N)) ∧
      ∃ σ : Arrays b N → Fin k → PermutationTest.Perm n,
        (∀ z, Repair.Repairs (typedRule e π z) (σ z)) ∧
        ∀ U : Finset (Fin k),
          let E := fun (z : Arrays b N) (i : Repair.Port n (Fin k)) =>
            decide (z.1 (e i) = z.2 (e i))
          (∑ z, q z * (((Repair.extra U (E z) (Repair.fixed (σ z))).card : ℝ) * b)) ≤ 4*K

end Noncomputability.Sampling
end
end

/- Noncomputability.QuantumDeletionModel -/
section
/-! # A measurement criterion for the quantum deletion loss -/

noncomputable section
namespace Noncomputability.Sampling
open Control Sharing Finset
open scoped Classical
set_option synthInstance.maxSize 8192

variable {b N k : ℕ}

abbrev Survivors (b N : ℕ) :=
  Plan b N × Plan b N × (Fin N → Word b × Word (b/2)) × (Fin N → Word b × Word (b/2))

/-- Pad the two erased records by zero, in the order of restoration. -/
def erased (D E : Plan b N) (I J : Masks N) (z : Arrays b N) : Arrays b N :=
  (retain z.2 (E.2 \ J),retain z.1 (D.2 \ I))

/-- For each pair of public survival masks, measuring only the remaining
quantum systems must reproduce the joint law of the erased symbols,
the original public plans and the surviving observations. -/
def MeasuresDeletion (q : Arrays b N → ℝ) (τ : Fin N → Fin k) (θ a u p : ℝ)
    {B : Type} [Fintype B] [DecidableEq B]
    (ρ : Masks N → Masks N → QIT.State (Arrays b N × B))
    (Φ : Masks N → Masks N → QIT.Channel B (Survivors b N)) : Prop :=
  let w := planLaw q (markLaw (b := b) τ θ a u) (markLaw (b := b) τ 0 p 0)
  ∀ I J,
    (((QIT.Channel.idChannel (Arrays b N)).prod (Φ I J)).applyState (ρ I J)).matrix =
      Matrix.diagonal (fun x => (law w (fun t =>
        let D := markPlan t.2.1
        let E := markPlan t.2.2
        (erased D E I J t.1, remaining D E I J t.1)) x : ℂ))

/-- For each flag the entropy decrease on discarding the erased
register is precisely its conditional entropy given the other output. -/
def quantumLoss {B : Type} [Fintype B] [DecidableEq B]
    (p : ℝ) (ρ : Masks N → Masks N → QIT.State (Arrays b N × B)) :=
  ∑ I, maskMass (1-p^3) I * ∑ J, maskMass (1-p^3) J * (ρ I J).conditionalEntropy

end Noncomputability.Sampling
end
end

/- Noncomputability.ReplacementModel -/
section
/-! # The replaced sites for each value of the public flags -/

namespace Noncomputability.Sampling

def selectedSites {n : ℕ} (w : Fin n → Bool) := Finset.univ.filter fun i => w i = true

end Noncomputability.Sampling
end

/- Noncomputability.ReplacementBlockModel -/
section
/-! # Data for replacing the registers of one block -/

namespace Noncomputability.Sampling
open Sharing Finset
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- There are m+1 sites. The rejection rates at individual sites may
differ, but their mean is r. The output entropy S includes the flags. -/
structure ReplacementBlock (m : ℕ) (ξ τ S₀ r S : ℝ) where
  W : ℕ
  D : Type
  Z : Type
  B : (Fin (m+1) → Bool) → Type
  [instFD : Fintype D]
  [instDD : DecidableEq D]
  [instFZ : Fintype Z]
  [instDZ : DecidableEq Z]
  [instFB : ∀ w, Fintype (B w)]
  [instDB : ∀ w, DecidableEq (B w)]
  E : QIT.Ensemble (Fin (m+1) → Bool) Z
  rates : Fin (m+1) → ℝ
  lo : 0 ≤ ξ
  hi : ξ ≤ 1
  scale : ξ * W = τ
  budget : ξ * (1 + QIT.log2 (Fintype.card D)) ≤ 1
  law : ∀ w, (E.probs w : ℝ) = ∏ i, if w i = true then ξ else 1 - ξ
  old : ∀ w, QIT.State ((↥(selectedSites w) → D) × B w)
  side : ∀ w, QIT.Ensemble (Finset ↥(selectedSites w)) (B w)
  new : ∀ w, QIT.State ((↥(selectedSites w) → Word W) × B w)
  start : ∀ w, (old w).vonNeumann = S₀
  finish : ∀ w, (new w).vonNeumann = (E.states w).vonNeumann
  before : ∀ w, (side w).averageState = (old w).marginalB
  after : ∀ w, (new w).matrix = ∑ R, ((side w).probs R : ℝ) •
    ((freshWords R W).prod ((side w).states R)).matrix
  reject : ∀ w, ∀ i : ↥(selectedSites w),
    (∑ R, if i ∈ R then ((side w).probs R : ℝ) else 0) = rates i.val
  sum_rates : ∑ i, rates i = (m+1:ℝ) * r
  entropy : S = E.cqState.vonNeumann

end Noncomputability.Sampling
end

/- Noncomputability.AccountingModel -/
section
/-! # Registers and entropy identities for the block converse -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- Cost of an adaptive matching, before the factor Ξ/p². -/
def matchingConstant : ℝ := 35607808 * (18*17090328+132) * 5 * (2:ℝ)^60

def rawRate (p : ℝ) := p * (2:ℝ)^(-60 : ℤ) / 5

def deletionMean (k : ℕ) (p : ℝ) :=
  let a := rawRate p
  Repair.Tdel (4/5+a+a/2) a p (Repair.rate (k := k) p)

/-- The preliminary entropy u includes all public flags except the
replacement flags. F is the identity comparison loss for one site. -/
def baseline (k b : ℕ) (p u F ξ : ℝ) :=
  u + (-(QIT.xlog2 ξ + QIT.xlog2 (1-ξ))) - b * (deletionMean k p + F)

/-- Uniform error in bits per use. The constant 250 combines the 246
in the excess and the four bits per position in the deletion bound. -/
def lowerError (k Δ : ℕ) :=
  1 + (k:ℝ) * (250 + 2*(Δ:ℝ)^4 + comparisonConstant Δ matchingConstant + 4*Δ)

/-- Sufficient inequalities on the scale. They are independent of the
input state, the blocklength and the number of bits in a symbol. -/
structure SmallCosts (L : PermutationTest) (k Δ : ℕ) (p : ℝ) : Prop where
  pos : 0 < p
  unit : p ≤ 1
  sample : p ≤ 1/(20*(1+17090328))
  localRate : 2*p^4 ≤ 1
  cycles : 80*(Δ:ℝ)*(p^5)^2 ≤ 7
  excess : 2*matchingConstant*p + comparisonConstant Δ matchingConstant*p^6 +
    4*matchingConstant*p^28 + 4*matchingConstant*p^29 ≤ 1
  mismatch : 2*Δ*p^10 + 2*p^30 ≤ rawRate p*p^7/(2*(k:ℝ)^2)
  defect : (∑ i, 17 * ((L.words i).length : ℝ))*p ≤ 1/4
  missed : p ≤ 1/12

/-- Data for the converse on one joint input. The alphabets may depend
on that input. The baseline parameters and the two graph sizes are fixed
before the blocklength is chosen. No matching or repair is given here. -/
structure ReadoutBlock (L : PermutationTest) (m k Δ b : ℕ) (p u F ξ S : ℝ) where
  n : ℕ
  e : Repair.Port m (Fin k) ≃ Fin n
  D : Type
  D₀ : Type
  [fd : Fintype D]
  [dd : DecidableEq D]
  [fd₀ : Fintype D₀]
  T : Test D b n Δ
  U : Test D₀ b k Δ
  valid : T.Valid (p^5) (p/2)
  single : U.Valid (p^5) (p/2)
  identity : U.meanLoss 1 = F
  R : PermutationTest.Relations (Fin k)
  g : Fin L.generators → Fin k
  reps : Fin L.queries → Option (Fin k)
  covers : R.Covers L g reps
  cycles : R.ShortCycles
  H : Edges k
  types : ∀ i j, (i,j) ∈ H ↔ R.Arrow i j
  outdeg : ∀ i, (univ.filter fun j => (i,j) ∈ H).card ≤ Δ
  indeg : ∀ j, (univ.filter fun i => (i,j) ∈ H).card ≤ Δ
  G : Edges n
  copies : ∀ i j, (e i,e j) ∈ G ↔ i.1 = j.1 ∧ (i.2,j.2) ∈ H
  ordinary : T.ExactArrows G (p^5)
  reference : U.ExactArrows H (p^5)
  checks : T.ExactChecks (representatives e (Repair.repSet L reps)) (p^5)
  binary : T.BinarySecond
  left : ∀ i, meanFraction T.p (e i) = meanFraction U.p i.2
  right : ∀ i, meanFraction T.r (e i) = meanFraction U.r i.2
  first : ∀ i, 4/5 ≤ meanFraction U.p i
  γ : Fin k → ℝ
  rate : ∀ i ∈ Repair.repSet L reps, γ i = 1 - meanFraction U.p i - meanFraction U.r i
  bias : ∀ i ∈ Repair.repSet L reps, 1/12 ≤ γ i ∧ γ i ≤ 1
  X : ℝ
  size : 8*(n:ℝ) ≤ X
  tests : Tests (law T.base (fun d => (T.X d,T.Y d))) (rawRate p) (rawRate p) p
    ((18*17090328+132)*X)
  /-- The state with the erased records still present, for each pair of masks. -/
  A : Type
  [fa : Fintype A]
  [da : DecidableEq A]
  δ : Masks n → Masks n → QIT.State (Arrays b n × A)
  measure : Masks n → Masks n → QIT.Channel A (Survivors b n)
  deletion : MeasuresDeletion (law T.base (fun d => (T.X d,T.Y d)))
    (fun i => (e.symm i).2) (4/5) (rawRate p) (rawRate p) p δ measure
  /-- Entropy after deletion and reversible rearrangement into the
  symbols about to be discarded, differences and side information. -/
  B : Type
  [fb : Fintype B]
  [db : DecidableEq B]
  ρ : QIT.State (Arrays b n × (Differences b n × B))
  start : (m+1:ℝ)*u + X - 246*n - quantumLoss p δ = ρ.vonNeumann
  Φ : QIT.Channel (Differences b n × B) (Differences b n × Test.Observed b n)
  joint : (((QIT.Channel.idChannel (Arrays b n)).prod Φ).applyState ρ).matrix =
    Matrix.diagonal (fun z => (law T.w (fun t => (T.V t,T.W t,T.O t)) z : ℂ))
  /-- The fresh registers are prepared locally from this label. -/
  P : Nomination.Trial D n → Coins m k → ℝ
  coins : T.CoinLaw e (Repair.repSet L reps) γ P
  I : Type
  [fi : Fintype I]
  [di : DecidableEq I]
  label : QIT.State (I × (Differences b n × B))
  kept : label.marginalB = ρ.marginalB
  live : I → Finset (Slot m k)
  weights : ∀ J, (∑ a, if live a = J then (label.marginalA.matrix a a).re else 0) =
    ∑ t, ∑ c, if T.liveSlots e (Repair.repSet L reps) t c = J then P t c else 0
  final : ReplacementBlock m ξ (b*p^31)
    ((((QIT.Channel.prepare fun i => freshWords (live i) b).prod
      (QIT.Channel.idChannel (Differences b n × B))).applyState label).vonNeumann)
    (∑ z, law T.base (fun d => (T.X d,T.Y d)) z * Repair.rejection L reps (agrees e z)) S

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.EventualCosts -/
section
/-! # Simultaneous cost bounds for sufficiently large scales -/

namespace Noncomputability.Sampling.Pivot
open Filter Topology

/-- For a fixed test, one choice of the scale suffices for all cost
comparisons. The choice is independent of the blocklength. -/
theorem eventual_costs (k Δ : ℕ) (hk : 0 < k) (A C J : ℝ) (x : ℕ → ℝ)
    (hx : Tendsto x atTop atTop) :
    ∀ᶠ i in atTop,
      let p := (x i)⁻¹
      let a := p * (2:ℝ)^(-60:ℤ) / 5
      0 < p ∧ p ≤ 1 ∧ 2*p^4 ≤ 1 ∧ 80*(Δ:ℝ)*(p^5)^2 ≤ 7 ∧
      2*A*p + J*p^6 + 4*A*p^28 + 4*A*p^29 ≤ 1 ∧
      2*Δ*p^10 + 2*p^30 ≤ a*p^7/(2*(k:ℝ)^2) ∧ C*p ≤ 1/4 ∧ p ≤ 1/12 := by
  have small (f : ℝ → ℝ) (r : ℝ) (cont : Continuous f) (lt : f 0 < r) :
      ∀ᶠ i in atTop, f ((x i)⁻¹) ≤ r :=
    ((cont.tendsto 0).comp hx.inv_tendsto_atTop).eventually_le_const lt
  let D := (2:ℝ)^(-60:ℤ) / 5 / (2*(k:ℝ)^2)
  have pos : 0 < D := by unfold D; positivity
  filter_upwards [hx.eventually (eventually_gt_atTop 0),
    small (fun p => 2*p^4) 1 (by fun_prop) (by norm_num),
    small (fun p => 80*(Δ:ℝ)*(p^5)^2) 7 (by fun_prop) (by norm_num),
    small (fun p => 2*A*p + J*p^6 + 4*A*p^28 + 4*A*p^29) 1 (by fun_prop) (by norm_num),
    small (fun p => 2*Δ*p^2 + 2*p^22) D (by fun_prop) (by simpa using pos),
    small (fun p => C*p) (1/4) (by fun_prop) (by norm_num),
    small id (1/12) continuous_id (by norm_num)] with i hi h₁ h₂ h₃ h₄ h₅ h₆
  intro p a
  refine ⟨inv_pos.mpr hi, h₆.trans (by norm_num), h₁, h₂, h₃, ?_, h₅, h₆⟩
  -- The mismatch penalty has order p^8. Compare the coefficients first.
  calc
    _ = (2*Δ*p^2 + 2*p^22) * p^8 := by ring
    _ ≤ D * p^8 := mul_le_mul_of_nonneg_right h₄ (by positivity)
    _ = _ := by unfold D a; ring

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.ReadoutScaleBounds -/
section
/-! # Simultaneous readout conditions at the physical scale -/

namespace Noncomputability.Sampling.Pivot
open Filter

/-- The test and graph are fixed before the scale is chosen. -/
theorem eventual_small_costs (L : PermutationTest) (k Δ : ℕ) (hk : 0 < k)
    (x : ℕ → ℝ) (hx : Tendsto x atTop atTop) :
    ∀ᶠ i in atTop, SmallCosts L k Δ (x i)⁻¹ := by
  have costs := eventual_costs k Δ hk matchingConstant
    (∑ i, 17 * ((L.words i).length : ℝ)) (comparisonConstant Δ matchingConstant) x hx
  have sample := hx.inv_tendsto_atTop.eventually_le_const
    (show (0 : ℝ) < 1/(20*(1+17090328)) by norm_num)
  filter_upwards [costs, sample] with i h hi
  obtain ⟨pos,unit,localRate,cycles,excess,mismatch,defect,missed⟩ := h
  exact ⟨pos,unit,hi,localRate,cycles,excess,mismatch,defect,missed⟩

/-- The physical symbol width gives a constant tail allowance and
the required rejection penalty. -/
theorem scale_parameters (x : ℕ) (hx : 1 ≤ x) :
    let p := (x:ℝ)⁻¹
    let b : ℕ := 2*x^40
    (b:ℝ)*p^40 = 2 ∧ (b:ℝ)*p^31 = tau x := by
  have pos : (0:ℝ) < x := by exact_mod_cast (show 0 < x from hx)
  dsimp only
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, inv_pow, inv_pow, tau]
  constructor
  · rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ pos.ne'), mul_one]
  · rw [show (x:ℝ)^40 = (x:ℝ)^9 * (x:ℝ)^31 from pow_add _ 9 31,
      ← mul_assoc, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ pos.ne'), mul_one]

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.ReplacementParametersModel -/
section
/-! # The replacement width and probability at a fixed output dimension -/

namespace Noncomputability.Sampling

/-- One bit for the hidden rejection event, plus the old output length. -/
def replacementDenom (d : ℕ) := 1 + Nat.clog 2 d

def replacementWidth (x d : ℕ) := 2 * x^9 * replacementDenom d

noncomputable def replacementRate (d : ℕ) : ℝ := 1 / (replacementDenom d : ℝ)

/-- In a signed fraction code, the denominator is stored minus one. -/
def replacementCode (d : ℕ) : Fraction := (1, 0, Nat.clog 2 d)

end Noncomputability.Sampling
end

/- Noncomputability.ReplacementParameters -/
section
/-! # Effective replacement parameters and the one-bit error budget -/

namespace Noncomputability.Sampling

/-- The width is chosen using an integer ceiling, with no approximation
of a real logarithm needed by the channel description. -/
theorem replacement_parameters (x d : ℕ) (hx : 1 ≤ x) :
    let b : ℕ := 2 * x^40
    let p := (x : ℝ)⁻¹
    let W := replacementWidth x d
    let ξ := replacementRate d
    0 < W ∧ 0 < ξ ∧ ξ ≤ 1 ∧ ξ * W = tau x ∧ ξ * W = b*p^31 ∧
      ξ * (1 + QIT.log2 d) ≤ 1 := by
  intro b p W ξ
  have bound : QIT.log2 d ≤ Nat.clog 2 d := by
    by_cases h : d = 0
    · simp [h,QIT.log2]
    have pos : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero h
    have le : (d:ℝ) ≤ (2:ℝ)^(Nat.clog 2 d) := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) d
    refine (QIT.log2_mono_of_pos pos le).trans_eq ?_
    rw [QIT.log2, Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  have den : (1:ℝ) ≤ replacementDenom d := by
    simp [replacementDenom]
  have nz : (0:ℝ) < replacementDenom d := zero_lt_one.trans_le den
  have scale : ξ * W = tau x := by
    dsimp only [ξ, W, replacementRate, replacementWidth]
    rw [Nat.cast_mul, mul_comm, mul_assoc, one_div, mul_inv_cancel₀ nz.ne', mul_one]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, tau]
  refine ⟨?_, div_pos one_pos nz, ?_, scale,
    scale.trans (Pivot.scale_parameters x hx).2.symm, ?_⟩
  · have xd : 0 < x := hx
    unfold W replacementWidth replacementDenom
    positivity
  · exact (div_le_iff₀ nz).mpr (by simpa using den)
  · unfold ξ replacementRate
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ nz, one_mul]
    simpa only [replacementDenom, Nat.cast_add, Nat.cast_one] using add_le_add_right bound 1

theorem replacementCode_val (d : ℕ) : (replacementCode d).val = replacementRate d := by
  rw [Fraction.val_eq]
  simp [replacementCode, replacementRate, replacementDenom, add_comm]

open Primrec

theorem clog_two_rec : Primrec (Nat.clog 2) := by
  refine Primrec.of_graph ⟨id, Primrec.id, fun d => ?_⟩ ?_
  · exact Nat.clog_le_of_le_pow (show d ≤ 2^d from
      (Nat.lt_pow_self (by decide : 1 < (2:ℕ))).le)
  · change PrimrecPred fun z : ℕ × ℕ => Nat.clog 2 z.1 = z.2
    refine ((nat_le.comp fst (Binary.pow_rec.comp (const 2) snd)).and
      ((Primrec.eq.comp snd (const 0)).or
        (nat_lt.comp (Binary.pow_rec.comp (const 2) (nat_sub.comp snd (const 1))) fst))).of_eq ?_
    intro z
    rw [← Nat.clog_le_iff_le_pow (by decide : 1 < (2:ℕ)),
      ← Nat.lt_clog_iff_pow_lt (by decide : 1 < (2:ℕ))]
    omega

theorem replacementDenom_rec : Primrec replacementDenom := by
  exact nat_add.comp (const 1) clog_two_rec

theorem replacementWidth_rec : Primrec₂ replacementWidth := by
  exact nat_mul.comp (nat_mul.comp (const 2) (Binary.pow_rec.comp fst (const 9)))
    (replacementDenom_rec.comp snd)

theorem replacementCode_rec : Primrec replacementCode := by
  exact (const 1).pair ((const 0).pair clog_two_rec)

end Noncomputability.Sampling
end

/- Noncomputability.CopyGraphModel -/
section
/-! # Paired uniform symbols on the graph of comparisons -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {b n : ℕ}

/-- A symbol can be absent, visible through its hash, or fully visible. -/
def readWord (a : Option Bool) (h : Hash b) : Word b →+ Word b × Word (b/2) where
  toFun x := (if a = some true then x else 0, if a = some false then h.map x else 0)
  map_zero' := by simp
  map_add' := by
    intro x y
    rcases a with _|(_|_) <;> simp

/-- Common shifts of a pair of copies invisible to both records. -/
abbrev Invisible (a c : Option Bool) (h l : Hash b) :=
  {x : Word b // readWord a h x = 0 ∧ readWord c l x = 0}

/-- The unobserved shift of a connected component. Every first and
second port that is used for a difference has been erased. -/
abbrev FreeShift (σ : Equiv.Perm (Fin n)) (a c : Widths n) (h : Tables b n) (C : Edges n) :=
  {x : Word b //
    (∀ i ∈ vertices σ C, i ∉ C.image Prod.fst → readWord (a i) (h.1 i) x = 0) ∧
    (∀ j ∈ (vertices σ C).image σ, j ∉ C.image Prod.snd → readWord (c j) (h.2 j) x = 0)}

/-- One independent shift per component with at least one edge. -/
abbrev Shifts (σ : Equiv.Perm (Fin n)) (a c : Widths n) (h : Tables b n) (E : Edges n) :=
  ∀ C : ↥(pieces σ E), FreeShift σ a c h C.val

/-- Fixed flags on the two ports of each matched pair. The second
array is the permutation of the independent uniform first symbols. -/
def copyReports (σ : Equiv.Perm (Fin n)) (a c : Widths n) (h : Tables b n) :=
  fun x : Rows b n => reports a c h x (x ∘ σ.symm)

/-- Form the differences and retain the records outside the arrows. -/
def copyAfter (σ : Equiv.Perm (Fin n)) (a c : Widths n) (h : Tables b n) (E : Edges n) :=
  fun x : Rows b n => (diffs E x (x ∘ σ.symm),
    copyReports σ (post a (E.image Prod.fst)) (post c (E.image Prod.snd)) h x)

/-- Shannon entropy in bits when each first symbol is independent and uniform. -/
def copyBits {Y : Type} [Fintype Y] [DecidableEq Y] (f : Rows b n → Y) : ℝ :=
  bits (law (fun _ => (Fintype.card (Rows b n) : ℝ)⁻¹) f)

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.CopyMeanModel -/
section
/-! # Mean entropy of the surviving copy records -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace Test

/-- At fixed public choices the diagonal checks remove both records.
The other arrows retain their differences. The hash tables may be
chosen separately at each flag. -/
def copyMean {D : Type} {b n Δ : ℕ} (T : Test D b n Δ) (S : Masks n)
    (σ : Equiv.Perm (Fin n)) (h : Flags n → Tables b n) :=
  ∑ w : Flags n, T.flagMass w *
    copyBits (copyAfter σ (post (width ∘ w.1) (checks S w))
      (post (width ∘ w.2) (checks S w)) (h w) (T.arrows w))

end Test

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.BellFreshModel -/
section
/-! # Possible fresh outputs for a pair of matched copies -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Nomination Finset

/-- The first word can be nonzero at every executed check. The second
also needs a successful coin and a position moved by the matching. -/
def bellSlots {n m k : ℕ} (e : Repair.Port m (Fin k) ≃ Fin n) (U : Finset (Fin k))
    (σ : Equiv.Perm (Fin n)) (w : Flags n) (c : Coins m k) : Finset (Slot m k) :=
  ((univ ×ˢ U) ×ˢ univ).filter fun j =>
    e j.1 ∈ checks (representatives e U) w ∧
      (j.2 = false ∨ c j.1 = true ∧ σ (e j.1) ≠ e j.1)

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.BellPlanModel -/
section
/-! # A typed pairing and the public choices for the Bell estimate -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- The alphabet of the one-site experiment is numbered before copying it
at the m+1 sites. Both short defects vanish for the chosen assignment. -/
structure BellPlan (m k Δ b : ℕ) (p F : ℝ) where
  n : ℕ
  e : Repair.Port m (Fin k) ≃ Fin n
  D : Type
  D₀ : Type
  [fd : Fintype D]
  [fd₀ : Fintype D₀]
  T : Test D b n Δ
  U : Test D₀ b k Δ
  valid : T.Valid (p^5) (p/2)
  single : U.Valid (p^5) (p/2)
  identity : U.meanLoss 1 = F
  R : PermutationTest.Relations (Fin k)
  cycles : R.ShortCycles
  H : Edges k
  types : ∀ i j, (i,j) ∈ H ↔ R.Arrow i j
  outdeg : ∀ i, (univ.filter fun j => (i,j) ∈ H).card ≤ Δ
  indeg : ∀ j, (univ.filter fun i => (i,j) ∈ H).card ≤ Δ
  G : Edges n
  copies : ∀ i j, (e i,e j) ∈ G ↔ i.1 = j.1 ∧ (i.2,j.2) ∈ H
  ordinary : T.ExactArrows G (p^5)
  reference : U.ExactArrows H (p^5)
  binary : T.BinarySecond
  left : ∀ i, meanFraction T.p (e i) = meanFraction U.p i.2
  right : ∀ i, meanFraction T.r (e i) = meanFraction U.r i.2
  first : ∀ i, 4/5 ≤ meanFraction U.p i
  initial : ∀ i, meanFraction U.p i =
    Repair.firstWidth (4/5 + rawRate p + rawRate p/2) (rawRate p) (Repair.rate p i)
  other : ∀ i, meanFraction U.r i = Repair.secondWidth p (Repair.rate p i)
  σ : Fin k → PermutationTest.Perm m
  pair : R.D₂ σ = 0
  triple : R.D₃ σ = 0
  V : Finset (Fin k)
  checked : T.ExactChecks (representatives e V) (p^5)
  γ : Fin k → ℝ
  rate : ∀ i ∈ V, γ i = 1 - meanFraction U.p i - meanFraction U.r i
  P : Nomination.Trial D n → Coins m k → ℝ
  coins : T.CoinLaw e V γ P

/-- Width of the undeleted reports at one site, in symbols. -/
def initialWidth (k : ℕ) (p : ℝ) :=
  (k:ℝ) * Repair.jointWidth (4/5 + rawRate p + rawRate p/2) p

namespace BellPlan

variable {m k Δ b : ℕ} {p F : ℝ} (r : BellPlan m k Δ b p F)

def π := (r.e.symm.trans (Repair.typed r.σ)).trans r.e
def S := representatives r.e r.V

/-- Record after erasing checked pairs and keeping ordinary differences. -/
def record (w : Flags r.n) (h : Tables b r.n) :=
  copyAfter r.π (post (width ∘ w.1) (checks r.S w))
    (post (width ∘ w.2) (checks r.S w)) h (r.T.arrows w)

def slots (w : Flags r.n) (c : Coins m k) := bellSlots r.e r.V r.π w c

/-- A refinement of the public flags can also specify masks, hash tables
and other public choices. Its law need only agree on nominations and coins.
The hidden input of the trial is summed out. -/
def Public {Ω : Type} [Fintype Ω] (a : Ω → ℝ) (w : Ω → Flags r.n) (c : Ω → Coins m k) : Prop :=
  letI := r.fd
  ∀ f : Flags r.n → Coins m k → ℝ, (∑ i, a i * f (w i) (c i)) =
    ∑ t, ∑ z, r.P t z * f t.2 z

end BellPlan

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.BellBlockModel -/
section
/-! # Conditional register identities for the Bell input -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- At one public outcome, keep a spectator C and two fresh strings.
The remaining system has a copy record and a residual state determined
by that record. A uniform auxiliary register A can supply unused copies
at isolated pairs. Both C and A can have dimension one. -/
structure BellBranch {m k b n : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]
    (f : Rows b n → Y) (s : Finset (Slot m k)) (t : ℝ) where
  A : Type
  B : Type
  C : Type
  [fa : Fintype A]
  [fb : Fintype B]
  [fc : Fintype C]
  [db : DecidableEq B]
  [dc : DecidableEq C]
  joint : QIT.State (C × Strings m k b × Y × B)
  entropy : joint.vonNeumann = t + QIT.log2 (Fintype.card A)
  μ : Strings m k b → ℝ
  nn : ∀ x, 0 ≤ μ x
  mass : ∑ x, μ x = 1
  support : ∀ x, μ x ≠ 0 → ∀ j ∉ s, x j = 0
  fresh : joint.marginalB.marginalA.matrix = Matrix.diagonal (fun x => (μ x : ℂ))
  R : Rows b n → QIT.State B
  constant : ∀ x y, f x = f y → R x = R y
  blocks : ∀ i j, ReferencePurity.block joint.marginalB.marginalB.matrix i j =
    if i = j then ∑ x, if f x = i then
      (Fintype.card (Rows b n) : ℝ)⁻¹ • (R x).matrix else 0 else 0

/-- Entropy contributions apart from the copy records and fresh strings. -/
def BellBranch.rest {m k b n : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]
    {f : Rows b n → Y} {s : Finset (Slot m k)} {t : ℝ} (d : BellBranch f s t) :=
  letI := d.fa
  letI := d.fb
  letI := d.fc
  letI := d.db
  QIT.log2 (Fintype.card d.C) - QIT.log2 (Fintype.card d.A) +
    ∑ x, (Fintype.card (Rows b n) : ℝ)⁻¹ * (d.R x).vonNeumann

/-- A public ensemble before replacement. The preliminary identity
accounts for the flags and the residual systems at the original widths.
It contains no graph loss or check correction. -/
structure BellBlock (m k Δ b : ℕ) (p u F S₀ : ℝ) where
  r : BellPlan m k Δ b p F
  small : 80 * (Δ:ℝ) * (p^5)^2 ≤ 7
  Ω : Type
  Z : Type
  [fo : Fintype Ω]
  [de : DecidableEq Ω]
  [no : Nonempty Ω]
  [fz : Fintype Z]
  [dz : DecidableEq Z]
  E : QIT.Ensemble Ω Z
  w : Ω → Flags r.n
  c : Ω → Coins m k
  h : Ω → Tables b r.n
  law : r.Public (fun i => (E.probs i : ℝ)) w c
  state : ∀ i, BellBranch (r.record (w i) (h i)) (r.slots (w i) (c i)) (E.states i).vonNeumann
  preliminary : bits (fun i => (E.probs i : ℝ)) + (∑ i, (E.probs i : ℝ) * (state i).rest) =
    (m+1:ℝ) * (u - b * initialWidth k p)
  entropy : S₀ = E.cqState.vonNeumann

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.BellPreliminaryModel -/
section
/-! # Entropy contribution of one Bell pair before deletion -/

noncomputable section
namespace Noncomputability.Sampling.Pivot

/-- The first mask retains V. An activation removes a full mixed
register. Its report contributes extra bits only at an ordinary partner.
The report is absent, raw (true), or hashed (false). -/
def preliminaryPair {I : Type} [Fintype I] (d : I → ℕ) (b : ℕ) (V : Finset I)
    (r : Option Bool) (switched : Bool) : ℝ :=
  let D : ℝ := (∑ j, d j : ℕ)
  let width : ℕ := match r with
    | none => 0
    | some true => b
    | some false => b/2
  2 * D - Mask.width d V - (if r.isSome then D else 0) +
    (if switched then 0 else (width : ℝ))

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.BellStartModel -/
section
/-! # Public masks before deletion and the initial copy distribution -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- The payload in a retained block reveals the whole symbol. A first
port can be activated only when its provisional mask is empty. -/
def initialFirst {I : Type} [DecidableEq I] (j : I) (V : Finset I) (r : Option Bool) :=
  if j ∈ V then some true else r

/-- Only the switched second ports have copy records. -/
def initialSecond {n : ℕ} (S : Masks n) (l : Fin n) : Option Bool :=
  if l ∈ S then some true else none

/-- Marginals of the public flags used in the Bell calculation. Joint
probabilities are needed only for the switch on a matched partner. -/
structure BeforeFlags {Ω : Type} [Fintype Ω] {n : ℕ} (q : Ω → ℝ)
    (σ : Equiv.Perm (Fin n)) (p : ℝ) where
  I : Type
  [fi : Fintype I]
  [di : DecidableEq I]
  d : I → ℕ
  j : I
  V : Ω → Fin n → Finset I
  r : Ω → Fin n → Option Bool
  S : Ω → Masks n
  blank : ∀ ω i, j ∈ V ω i → r ω i = none
  one : ∑ ω, q ω = 1
  retain : ∀ i l, (∑ ω, if l ∈ V ω i then q ω else 0) = 4/5
  report : ∀ i t, (∑ ω, if r ω i = some t then q ω else 0) = rawRate p
  switched : ∀ i, (∑ ω, if σ i ∈ S ω then q ω else 0) = p
  unpaired : ∀ i, (∑ ω, if j ∈ V ω i ∧ σ i ∉ S ω then q ω else 0) = (1-p)*(4/5)
  joint : ∀ i t, (∑ ω, if r ω i = some t ∧ σ i ∉ S ω then q ω else 0) = (1-p)*rawRate p

namespace BeforeFlags
variable {Ω : Type} [Fintype Ω] {n : ℕ} {q : Ω → ℝ} {σ : Equiv.Perm (Fin n)}
    {p : ℝ} (d : BeforeFlags q σ p)

def first (ω : Ω) (i : Fin n) :=
  letI := d.di
  initialFirst d.j (d.V ω i) (d.r ω i)

def base (b : ℕ) (ω : Ω) :=
  letI := d.fi
  ∑ i, preliminaryPair d.d b (d.V ω i) (d.r ω i) (decide (σ i ∈ d.S ω))

def full (b : ℕ) :=
  letI := d.fi
  (2-4/5-rawRate p-rawRate p)*n*((∑ j, d.d j : ℕ) : ℝ) +
    (1-p)*(rawRate p + rawRate p/2)*n*b

end BeforeFlags

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.BellDrawModel -/
section
/-! # Public choices before deletion -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- The provisional mask at one port. An upgrade replaces the entire
fair subset at that port by the full set. -/
def firstMask {b n : ℕ} (t : Assignment b n) (i : Fin n) : Finset Graph.Site :=
  univ.filter fun j => i ∈ t.2.1 ∨ (i,j) ∈ t.1

/-- The first coin set schedules activations and the second switches
partners. The activation bit is ignored at a nonempty port. -/
abbrev BellDraw (b n : ℕ) := Assignment b n × Masks n × Masks n

namespace BellDraw
variable {b n : ℕ} {p : ℝ}

def mask (ω : BellDraw b n) := firstMask ω.1

def report (ω : BellDraw b n) (i : Fin n) := (draw ω.1 ω.2.1 i).1

def switches (ω : BellDraw b n) := ω.2.2

def mass (up : Switching.Law n (3/5)) (act sw : Switching.Law n p) (ω : BellDraw b n) :=
  assignmentMass up ω.1 * (act.mass ω.2.1 * sw.mass ω.2.2)

end BellDraw

end Noncomputability.Sampling.Pivot
end
end


