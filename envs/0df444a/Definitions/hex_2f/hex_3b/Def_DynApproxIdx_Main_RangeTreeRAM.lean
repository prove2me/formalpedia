-- Prove2me | Definitions.hex_2f.hex_3b.Def_DynApproxIdx_Main_RangeTreeRAM
-- name    : DynApproxIdx_Main_RangeTreeRAM
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:02:24.697668+00:00
-- url     : https://prove2.me/theorems/2f3bc62a-3e91-5f30-a8fd-f8d34045ea91
-- title:
--   Word-RAM catalogs and a shared calling convention for planar range trees
-- statement:
--   Sort the input identifiers by x-coordinate. For each aligned block of up to $2^l$ consecutive x-ranks, keep its identifiers in stable y-order. The persistent memory represents the current live subset by threading the live slots in each catalog and storing occupancy bits for dyadic subblocks. Inverse ranks support deletion by identifier.
--
--   The build, deletion and report fragments share a read instruction at operation boundaries. The dyadic query procedure peels off the two unpaired endpoints, when present, before passing to the next coarser level. Its catalog multiplicities specify the query fragment's output.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, §8.1, p. 44 (PDF p. 46), lines 1778–1787 and Fact 8.3. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf The explicit memory layout, local branch relocation and dyadic representation specialize the cited range tree to the mission RAM.

import Definitions.hex_6c.hex_da.Def_DynApproxIdx_Main_RangeReport

namespace DynApproxIdx.Main.RangeTree
open DynBrooks

/-! A shared RAM representation for the two-level range tree in Fact 8.3 of
Charalampopoulos, Ellert and Radoszewski, §8.1, p. 44. Addresses, stable tie
order, and the calling convention specify one concrete implementation. -/

abbrev Points := List (ℕ × ℕ × ℕ)

def point (pts : Points) (i : ℕ) := pts[i]?.getD (0, 0, 0)

/-- Stable x-order on input identifiers. -/
def xOrder (pts : Points) : List ℕ :=
  (List.range pts.length).mergeSort (fun i j => decide ((point pts i).1 ≤ (point pts j).1))

/-- The block of up to 2^l x-ranks beginning at b * 2^l, stably sorted by y. -/
def catalog (pts : Points) (l b : ℕ) : List ℕ :=
  (((xOrder pts).drop (b * 2^l)).take (2^l)).mergeSort
    (fun i j => decide ((point pts i).2.1 ≤ (point pts j).2.1))

def height (n : ℕ) : ℕ := Nat.clog 2 (max 1 n)

/-- Pairing keeps the constant number of array indices in polynomial address space. -/
def addr (field l b slot : ℕ) : ℕ := 128 + Nat.pair field (Nat.pair l (Nat.pair b slot))

/-- The next live identifier after a given slot, encoded as its successor, or zero. -/
noncomputable def nextLive (ids : List ℕ) (S : Set ℕ) (s : ℕ) : ℕ := by
  classical
  exact (((ids.drop (s + 1)).find? (fun i => decide (i ∈ S))).map Nat.succ).getD 0

/-- A nonempty piece of the secondary search tree is occupied if a live slot lies in it. -/
noncomputable def occupied (ids : List ℕ) (S : Set ℕ) (k r : ℕ) : ℕ := by
  classical
  exact if ∃ i ∈ ((ids.drop (r * 2^k)).take (2^k)), i ∈ S then 1 else 0

/-- The persistent words at an operation boundary. All other words can be used as scratch.
Fields 0,1 store coordinates by identifier. Field 2 is the inverse x-order.
Fields 3,4 are a catalog and its inverse. Field 5 threads its active entries.
Field 6 stores the occupancy of each nonempty dyadic piece of the catalog. -/
def Represents {w : ℕ} (st : Config w) (pts : Points) (S : Set ℕ) : Prop :=
  (st.mem 4).toNat = pts.length ∧
  (∀ i < pts.length, (st.mem (addr 0 0 0 i)).toNat = (point pts i).1 ∧
    (st.mem (addr 1 0 0 i)).toNat = (point pts i).2.1) ∧
  (∀ s i, (xOrder pts)[s]? = some i → (st.mem (addr 2 0 0 i)).toNat = s) ∧
  ∀ l ≤ height pts.length, ∀ b, b * 2^l < pts.length →
    let ids := catalog pts l b
    (∀ s i, ids[s]? = some i →
      (st.mem (addr 3 l b s)).toNat = i ∧ (st.mem (addr 4 l b i)).toNat = s ∧
      (i ∈ S → (st.mem (addr 5 l b s)).toNat = nextLive ids S s)) ∧
    ∀ k ≤ l, ∀ r, r * 2^k < ids.length →
      (st.mem (addr 6 l b (Nat.pair k r))).toNat = occupied ids S k r

/-- Relocate local branches. A fragment may also branch to its end to return. -/
def relocate (base : ℕ) : Instr → Instr
  | .bltz i dst => .bltz i (base + dst)
  | .jmp dst => .jmp (base + dst)
  | instr => instr

/-- A fragment falls through at its end. At the common input boundary, tags
zero and one select deletion and report respectively. Register 4 is persistent. -/
def link (build erase query : Program) : Program :=
  let entry := build.length
  let queryBase := entry + 4
  let eraseBase := queryBase + query.length + 1
  build ++ [.read 0, .one 1, .sub 2 0 1, .bltz 2 eraseBase] ++
    query.map (relocate queryBase) ++ [.jmp entry] ++
    erase.map (relocate eraseBase) ++ [.jmp entry]

/-- At the shared read instruction with the data structure for exactly the live set S. -/
def Ready {w : ℕ} (entry : ℕ) (st : Config w) (pts : Points) (S : Set ℕ) : Prop :=
  st.pc = entry ∧ st.input = [] ∧ Represents st pts S

noncomputable def L (pts : Points) : ℝ := Real.logb 2 ((pts.length : ℝ) + 2)

def BoundedWords (xs : List ℕ) (σ : ℕ) : Prop := ∀ x ∈ xs, x ≤ σ

/-- At each level peel off unpaired endpoints of a half-open interval of block
indices, then move the paired interior to its parents. A node is (level, block). -/
def cover : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _, _ => []
  | fuel + 1, l, lo, hi =>
    if lo < hi then
      (if lo % 2 = 1 then [(l, lo)] else []) ++
      (if hi % 2 = 1 then [(l, hi - 1)] else []) ++
      cover fuel (l + 1) ((lo + 1) / 2) (hi / 2)
    else []

def containsRank (rank : ℕ) (node : ℕ × ℕ) : Bool :=
  decide (rank / 2^node.1 = node.2)

/-- The report routine emits one copy per selected catalog containing the
identifier, provided its slot is live and its y-coordinate matches. -/
noncomputable def catalogHits (pts : Points) (S : Set ℕ) (nodes : List (ℕ × ℕ))
    (c d i : ℕ) : ℕ := by
  classical
  exact if i < pts.length ∧ i ∈ S ∧ c ≤ (point pts i).2.1 ∧ (point pts i).2.1 ≤ d
    then nodes.countP (containsRank ((xOrder pts).idxOf i)) else 0

end DynApproxIdx.Main.RangeTree


