-- Prove2me | Definitions.hex_82.hex_e1.Def_OnlineListLabeling_ZenoEmbedding
-- name    : OnlineListLabeling_ZenoEmbedding
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T19:32:43.938153+00:00
-- url     : https://prove2.me/theorems/82e1a485-66be-5931-affb-6567d5eb5b58
-- title:
--   Static, dynamic, and shifted Zeno embeddings
-- statement:
--   A Zeno tree recursively splits the slot interval and chooses a pivot from the candidate ranks inside the prescribed distance from the midpoint. The smallest priority wins. Terminal subarrays place their ranks at evenly spaced integer offsets. Within each level the priority order is a uniform permutation. The two layouts of an edit share the priorities of their common elements. The shifted construction uses a uniform dummy count at the left, the complementary dummy count at the right, and crops the resulting real ranks to the physical slots. The virtual spare fraction is $\varepsilon/(2+\varepsilon)$.
-- source:
--   Bender et al., arXiv:2203.02763v3, p. 8, §§5.1–5.3, pivot candidates, hash priorities, and random shift. https://arxiv.org/pdf/2203.02763v3#page=9

import Definitions.hex_36.hex_d7.Def_OnlineListLabeling_ZenoWalk

namespace OnlineListLabeling

structure Subproblem where
  level : ℕ
  firstRank : ℕ
  count : ℕ
  firstSlot : ℕ
  width : ℕ

noncomputable def Subproblem.density (s : Subproblem) (n : ℕ) : ℝ :=
  (s.count : ℝ) / ((n : ℝ) / 2 ^ s.level)

noncomputable def Subproblem.slack (s : Subproblem) (n : ℕ) (ε : ℝ) : ℝ :=
  margin 1 (ε / 2) (s.density n)

/-- Returns zero-based ranks within this subproblem. The pivot formula uses one-based ranks. -/
noncomputable def Subproblem.candidates (s : Subproblem) (n : ℕ) (ε : ℝ) : List ℕ :=
  let middle := (s.count : ℝ) / 2
  let radius := ((n : ℝ) / 2 ^ s.level) * s.slack n ε / Real.sqrt (logCost n)
  (List.range s.count).filter fun j =>
    decide (middle - radius ≤ (j : ℝ) + 1 ∧ (j : ℝ) + 1 ≤ middle + radius)

inductive ZenoTree where
  | leaf (s : Subproblem)
  | branch (s : Subproblem) (leftCount : ℕ) (left right : ZenoTree)

def ZenoTree.root : ZenoTree → Subproblem
  | .leaf s | .branch s _ _ _ => s

def ZenoTree.levelNodes (t : ZenoTree) : ℕ → List Subproblem
  | 0 => [t.root]
  | i + 1 =>
      match t with
      | .leaf _ => []
      | .branch _ _ l r => l.levelNodes i ++ r.levelNodes i

def ZenoTree.nodeAt (t : ZenoTree) : (i : ℕ) → (Fin i → Bool) → Subproblem
  | 0, _ => t.root
  | i + 1, path =>
      match t with
      | .leaf s => s
      | .branch _ _ l r =>
          let leftIsDenser := decide (r.root.count ≤ l.root.count)
          let child := if path 0 = leftIsDenser then l else r
          child.nodeAt i (fun j => path j.succ)

def ZenoTree.slot : ZenoTree → ℕ → ℕ
  | .leaf s, j => s.firstSlot + j * s.width / s.count
  | .branch _ k l r, j => if j < k then l.slot j else r.slot (j - k)

abbrev Priority := ℕ → ℕ → ℕ

noncomputable def buildZenoTree (n : ℕ) (ε : ℝ) (priority : Priority) :
    ℕ → Subproblem → ZenoTree
  | 0, s => .leaf s
  | fuel + 1, s =>
      let candidates := s.candidates n ε
      if candidates.length ≤ 4 then .leaf s
      else
        let score := fun j => priority s.level (s.firstRank + j)
        let pivot := candidates.foldl
          (fun best j => if score j < score best then j else best) (candidates.headD 0)
        let k := pivot + 1
        let width := s.width / 2
        let left := ⟨s.level + 1, s.firstRank, k, s.firstSlot, width⟩
        let right := ⟨s.level + 1, s.firstRank + k, s.count - k,
          s.firstSlot + width, s.width - width⟩
        .branch s k (buildZenoTree n ε priority fuel left) (buildZenoTree n ε priority fuel right)

noncomputable def zenoTree (m n : ℕ) (ε : ℝ) (priority : Priority) : ZenoTree :=
  buildZenoTree n ε priority (Nat.log2 m + 1) ⟨0, 0, n, 0, m⟩

noncomputable def zenoLayout (m n : ℕ) (ε : ℝ) (priority : Priority) : RawLayout n :=
  fun j => (zenoTree m n ε priority).slot j

abbrev PriorityTable (m k : ℕ) := Fin (Nat.log2 m + 1) → Equiv.Perm (Fin k)

def PriorityTable.priority {m k : ℕ} (table : PriorityTable m k) : Priority :=
  fun level j =>
    if hl : level < Nat.log2 m + 1 then
      if hj : j < k then (table ⟨level, hl⟩ ⟨j, hj⟩).val else 0
    else 0

abbrev LayoutPair (n : ℕ) := RawLayout n × RawLayout (n + 1)

noncomputable def zenoPair (m n : ℕ) (ε : ℝ) (r : Fin (n + 1))
    (table : PriorityTable m (n + 1)) : LayoutPair n :=
  let p := PriorityTable.priority table
  let smallPriority : Priority := fun level j =>
    if hj : j < n then p level (r.succAbove ⟨j, hj⟩).val else 0
  (zenoLayout m n ε smallPriority, zenoLayout m (n + 1) ε p)

noncomputable def zenoLaw (m n : ℕ) (ε : ℝ) (r : Fin (n + 1)) : PMF (LayoutPair n) :=
  (PMF.uniformOfFintype (PriorityTable m (n + 1))).map (zenoPair m n ε r)

noncomputable def zenoEditCost (m n : ℕ) (ε : ℝ) (r : Fin (n + 1)) : ℝ :=
  mean fun table : PriorityTable m (n + 1) =>
    let a := zenoPair m n ε r table
    editCost r a.1 a.2

def liftedRank {m n : ℕ} (q : Fin (m + 1)) (r : Fin (n + 1)) : Fin (m + n + 1) :=
  ⟨q.val + r.val, by omega⟩

def cropShift {m n : ℕ} (q : Fin (m + 1)) (a : LayoutPair (m + n)) : LayoutPair n :=
  (fun i => a.1 ⟨q.val + i.val, by omega⟩ - q.val,
    fun i => a.2 ⟨q.val + i.val, by omega⟩ - q.val)

noncomputable def shiftedZenoLaw (m n : ℕ) (ε : ℝ) (r : Fin (n + 1)) :
    PMF (LayoutPair n) :=
  (PMF.uniformOfFintype (Fin (m + 1))).bind fun q =>
    (zenoLaw (2 * m) (m + n) (ε / (2 + ε)) (liftedRank q r)).map (cropShift q)

def toRawPair {m n : ℕ} (a : Layout m n × Layout m (n + 1)) : LayoutPair n :=
  (Layout.slots a.1, Layout.slots a.2)

def Realizes {m ceiling : ℕ} (A : HistoryIndependent m ceiling)
    (law : (n : ℕ) → Fin (n + 1) → PMF (LayoutPair n)) : Prop :=
  ∀ n h r, ((A.insertion n h r).joint.map toRawPair) = law n r

noncomputable def shiftedLawOf {m ceiling : ℕ}
    (A : HistoryIndependent (2 * m) (m + ceiling)) {n : ℕ}
    (h : n + 1 ≤ ceiling) (r : Fin (n + 1)) : PMF (LayoutPair n) :=
  (PMF.uniformOfFintype (Fin (m + 1))).bind fun q =>
    (A.deletion (m + n) (by omega) (liftedRank q r)).joint.map
      (fun a => cropShift q (toRawPair a))

def BoundedGaps {n : ℕ} (bound : ℕ) (a : RawLayout n) : Prop :=
  ∀ i : Fin (n - 1), a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩ ≤ bound

end OnlineListLabeling


