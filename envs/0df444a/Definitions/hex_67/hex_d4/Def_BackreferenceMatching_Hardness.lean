-- Prove2me | Definitions.hex_67.hex_d4.Def_BackreferenceMatching_Hardness
-- name    : BackreferenceMatching_Hardness
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-01T16:13:46.339361+00:00
-- url     : https://prove2.me/theorems/67d47249-6b35-540f-a356-d47e421385ed
-- title:
--   Dominating Set reductions and orthogonal-vector lower bounds
-- statement:
--   A parameterized many-one reduction from Dominating Set takes a graph and $k$ and outputs a matching instance $(E,w)$ with the same answer. It runs in fixed-parameter time and bounds $|E|$ by a computable function of $k$.
--
--   For $h$ sets of $N$ distinct Boolean vectors, an orthogonal choice picks one vector from every set so that every coordinate has a zero among the chosen vectors. The $h$-OV hypothesis excludes exponent $h-\varepsilon$ for every positive $\varepsilon$ and every dimension function growing faster than $\log N$. Fixed-expression algorithms take only the word as input.
-- source:
--   Soh Kumabe and Yuya Uezato, On the Complexity of the Matching Problem of Regular Expressions with Backreferences, arXiv:2605.07289, §§3.1 and 3.3. https://arxiv.org/abs/2605.07289

import Definitions.hex_a3.hex_a8.Def_BackreferenceMatching_Algorithms
import Mathlib.Computability.Partrec
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace BackreferenceMatching

structure InputGraph where
  vertices : ℕ
  edges : List (Fin vertices × Fin vertices)
  increasing : ∀ e ∈ edges, e.1 < e.2
  distinct : edges.Nodup

def InputGraph.adjacent (g : InputGraph) (u v : Fin g.vertices) : Prop :=
  (u, v) ∈ g.edges ∨ (v, u) ∈ g.edges

def InputGraph.code (g : InputGraph) : List ℕ :=
  g.vertices :: g.edges.length :: g.edges.flatMap (fun e => [e.1.val, e.2.val])

def InputGraph.hasTriangle (g : InputGraph) : Prop :=
  ∃ u v z, g.adjacent u v ∧ g.adjacent v z ∧ g.adjacent z u

def InputGraph.dominatedBy (g : InputGraph) (k : ℕ) : Prop :=
  ∃ s : Finset (Fin g.vertices), s.card = k ∧
    ∀ v, v ∈ s ∨ ∃ u ∈ s, g.adjacent u v

def dominatingInput (k : ℕ) (g : InputGraph) : List ℕ :=
  List.replicate k 1 ++ [0] ++ g.code ++ List.range g.vertices

def DominatingSetReduction : Prop :=
  ∃ (q : ℕ) (p : Program) (a d : ℕ) (f : ℕ → ℕ), Computable f ∧
    ∀ (k : ℕ) (g : InputGraph),
      let input := dominatingInput k g
      ∃ (e : Expr q) (w : Word q) (t : ℕ),
        Lax808846.Ram.RunsTo (wordBits a (input.length + q + 8)) p input (regexInput e w) t ∧
        t ≤ f k * (input.length + 1)^d ∧ e.size ≤ f k ∧ (g.dominatedBy k ↔ Matches e w)

abbrev VectorInstance (h n d : ℕ) := Fin h → Fin n → Fin d → Bool

def vectorCode {h n d : ℕ} (v : VectorInstance h n d) : List ℕ :=
  [h, n, d] ++ (List.finRange h).flatMap (fun i =>
    (List.finRange n).flatMap (fun j =>
      (List.finRange d).map (fun l => if v i j l then 1 else 0)))

def OrthogonalChoice {h n d : ℕ} (v : VectorInstance h n d) : Prop :=
  ∃ pick : Fin h → Fin n, ∀ l, ∃ i, v i (pick i) l = false

def Superlogarithmic (dim : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, ∃ n₀, ∀ n ≥ n₀, c * logFactor n ≤ dim n

def DecidesInPower (p : Program) (a scale : ℕ) (input : List ℕ)
    (claim : Prop) (c n : ℕ) (exponent : ℝ) : Prop :=
  ∃ t out, Lax808846.Ram.RunsTo (wordBits a scale) p input out t ∧
    CorrectBit claim out ∧ (t : ℝ) ≤ c * ((n : ℝ) + 2)^exponent

def OVAlgorithm (h : ℕ) (dim : ℕ → ℕ) (exponent : ℝ) : Prop :=
  ∃ (p : Program) (a c : ℕ), ∀ (n : ℕ) (v : VectorInstance h n (dim n)),
    (∀ i, Function.Injective (v i)) →
      let input := vectorCode v
      DecidesInPower p a (input.length + h + n + dim n + 8) input
        (OrthogonalChoice v) c n exponent

def OVHypothesis (h : ℕ) : Prop :=
  ∀ dim, Superlogarithmic dim → ∀ ε : ℝ, 0 < ε → ¬ OVAlgorithm h dim ((h : ℝ) - ε)

def FixedAlgorithm {q : ℕ} (e : Expr q) (exponent : ℝ) : Prop :=
  ∃ (p : Program) (a c : ℕ), ∀ w : Word q,
    DecidesInPower p a (w.length + q + 8) (wordCode w) (Matches e w) c w.length exponent

end BackreferenceMatching


