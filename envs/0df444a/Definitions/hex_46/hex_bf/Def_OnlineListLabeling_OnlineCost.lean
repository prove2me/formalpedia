-- Prove2me | Definitions.hex_46.hex_bf.Def_OnlineListLabeling_OnlineCost
-- name    : OnlineListLabeling_OnlineCost
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T19:34:05.840602+00:00
-- url     : https://prove2.me/theorems/46bfb7a5-9a0a-55d2-b466-8e8d3f911ec9
-- title:
--   Online policies, expected total cost, and sparse and bucketed models
-- statement:
--   An online policy begins with a random private state and consumes a fixed sequence of rank edits, using a state-dependent probability law at each edit. The expected total is taken over the distribution of the sum of charges. In a bucketed placement, ranks receive nondecreasing bucket indices and each bucket has capacity $\lfloor 8N/m\rfloor$. The relocation charge adds the greater endpoint occupancy of each bucket touched by a surviving item that changes buckets. Inserted and deleted items alone generate no bucket charge. The sparse ratio is eventually at least $16$ and bounded eventually by $N^\eta$ for every positive $\eta$. The integer bucket capacity is required to be at least one in the bucketed existence statements.
--
--   For every fixed pair $0<a\le b$, there are positive comparison constants and a threshold $x_0>0$ such that $T(y)$ is within those factors of $T(x)$ whenever $x\ge x_0$ and $ax\le y\le bx$.
-- source:
--   Bender et al., arXiv:2203.02763v3, p. 21, §2 and §7, sparse and bucketed problem definitions. https://arxiv.org/pdf/2203.02763v3#page=22

import Definitions.hex_ad.hex_0d.Def_OnlineListLabeling_Layouts

open scoped ENNReal

namespace OnlineListLabeling

inductive Edit (ceiling : ℕ) : ℕ → ℕ → Type where
  | insert {n : ℕ} (r : Fin (n + 1)) (fits : n + 1 ≤ ceiling) : Edit ceiling n (n + 1)
  | delete {n : ℕ} (r : Fin (n + 1)) (fits : n + 1 ≤ ceiling) : Edit ceiling (n + 1) n

inductive Trace (ceiling : ℕ) : ℕ → ℕ → Type where
  | nil (n : ℕ) : Trace ceiling n n
  | snoc {start n k : ℕ} : Trace ceiling start n → Edit ceiling n k → Trace ceiling start k

def Trace.length {ceiling start : ℕ} : {n : ℕ} → Trace ceiling start n → ℕ
  | _, .nil _ => 0
  | _, .snoc previous _ => previous.length + 1

def Trace.insertOnly {ceiling start : ℕ} : {n : ℕ} → Trace ceiling start n → Prop
  | _, .nil _ => True
  | _, .snoc previous (.insert _ _) => previous.insertOnly
  | _, .snoc _ (.delete _ _) => False

/-- An online policy may retain arbitrary private state between edits. -/
structure Policy (Placement : ℕ → Type) (ceiling : ℕ) where
  State : ℕ → Type
  initial : PMF (State 0)
  layout {n : ℕ} : State n → Placement n
  update {n k : ℕ} : Edit ceiling n k → State n → PMF (State k)

abbrev Charge (Placement : ℕ → Type) (ceiling : ℕ) :=
  ⦃n k : ℕ⦄ → Edit ceiling n k → Placement n → Placement k → ℕ

noncomputable def Policy.run {Placement : ℕ → Type} {ceiling start : ℕ}
    (A : Policy Placement ceiling) (charge : Charge Placement ceiling)
    (initial : PMF (A.State start)) : {n : ℕ} → Trace ceiling start n → PMF (A.State n × ℕ)
  | _, .nil _ => initial.map fun s => (s, 0)
  | _, .snoc previous edit =>
      (A.run charge initial previous).bind fun (s, spent) =>
        (A.update edit s).map fun t => (t, spent + charge edit (A.layout s) (A.layout t))

noncomputable def Policy.expectedTotal {Placement : ℕ → Type} {ceiling n : ℕ}
    (A : Policy Placement ceiling) (charge : Charge Placement ceiling)
    (trace : Trace ceiling 0 n) : ℝ≥0∞ :=
  let costs := (A.run charge A.initial trace).map Prod.snd
  ∑' k : ℕ, costs k * (k : ℝ≥0∞)

noncomputable def relabelCharge {m ceiling : ℕ} : Charge (Layout m) ceiling
  | _, _, .insert r _, a, b => editCost r (Layout.slots a) (Layout.slots b)
  | _, _, .delete r _, a, b => editCost r (Layout.slots b) (Layout.slots a)

def Policy.amortized {Placement : ℕ → Type} {ceiling : ℕ}
    (A : Policy Placement ceiling) (charge : Charge Placement ceiling) (bound : ℝ) : Prop :=
  ∀ n (trace : Trace ceiling 0 n),
    A.expectedTotal charge trace ≤ ENNReal.ofReal ((trace.length : ℝ) * bound)

def SparseBound (ratio bound : ℕ → ℝ) : Prop :=
  ∃ N₀ : ℕ, 2 ≤ N₀ ∧
    ∀ N ≥ N₀, ∀ m : ℕ, ratio N * (N : ℝ) ≤ (m : ℝ) →
      ∃ A : Policy (Layout m) N, A.amortized relabelCharge (bound N)

def SparseRatio (τ : ℕ → ℝ) : Prop :=
  (∃ N₀ : ℕ, ∀ N ≥ N₀, 16 ≤ τ N) ∧
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N ≥ N₀, τ N ≤ (N : ℝ) ^ η

structure BucketLayout (m N n : ℕ) where
  bucket : Fin n →o Fin m
  capacity : ∀ b : Fin m, (Finset.univ.filter (fun i => bucket i = b)).card ≤ 8 * N / m

def BucketLayout.size {m N n : ℕ} (a : BucketLayout m N n) (b : Fin m) : ℕ :=
  (Finset.univ.filter (fun i => a.bucket i = b)).card

noncomputable def bucketEditCost {m N n : ℕ} (r : Fin (n + 1))
    (small : BucketLayout m N n) (large : BucketLayout m N (n + 1)) : ℕ :=
  let moved := Finset.univ.filter fun i => small.bucket i ≠ large.bucket (r.succAbove i)
  let touched := moved.image small.bucket ∪ moved.image (fun i => large.bucket (r.succAbove i))
  ∑ b ∈ touched, max (small.size b) (large.size b)

noncomputable def bucketCharge {m N : ℕ} : Charge (BucketLayout m N) N
  | _, _, .insert r _, a, b => bucketEditCost r a b
  | _, _, .delete r _, a, b => bucketEditCost r b a

def BucketBound (κ : ℝ) (bound : ℕ → ℝ) : Prop :=
  ∃ m₀ : ℕ, 2 ≤ m₀ ∧
    ∀ m ≥ m₀, ∀ N : ℕ, κ * (m : ℝ) ≤ N → m ≤ 8 * N →
      ∃ A : Policy (BucketLayout m N) N, A.amortized bucketCharge (bound m)

def NonnegativeConvex (T : ℝ → ℝ) : Prop :=
  (∀ x ≥ 0, 0 ≤ T x) ∧ ConvexOn ℝ (Set.Ici 0) T

/-- Constant-factor changes in a sufficiently large argument preserve the order of T. -/
def EventuallyStableScaling (T : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b →
    ∃ x₀ c C : ℝ, 0 < x₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ x y : ℝ, x₀ ≤ x → a * x ≤ y → y ≤ b * x → c * T x ≤ T y ∧ T y ≤ C * T x

noncomputable def sparseReductionCost (T : ℝ → ℝ) (τ : ℕ → ℝ) (N : ℕ) : ℝ :=
  T (logCost N / Real.logb 2 (τ N)) * Real.logb 2 (τ N)

end OnlineListLabeling


