-- Prove2me | Definitions.hex_a6.hex_18.Def_Prove2MeTomVailayaWeightedTrace
-- name    : Prove2MeTomVailayaWeightedTrace
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T03:25:56.344317+00:00
-- url     : https://prove2.me/theorems/a618be65-91a3-560e-b966-96d62c8e561f
-- title:
--   The weighted forest-triple trace equals the closure chromatic quasisymmetric function — definitions
-- statement:
--   For the closure, enumerate actual colorings with equal endpoints. Keep one vertex weight for that shared color and keep the ascent and properness check for each original directed arc. For diagonal j append j−1 vertices along a forced path from the original last vertex. Each forest chooses at most one larger parent per original nonterminal vertex. The canonical tree order starts with the smallest available vertex of each component and then repeatedly chooses the least unlisted forest neighbor. Consecutive composition sections encode the parts within each ordered tree. The first part of the first tree is j and the last part of the tree containing the original final vertex is at least j. The sign, inversion exponent, elementary factors and leading q-integers match the published weight.
-- source:
--   Tom–Vailaya, published Conjecture 74 and arXiv Conjecture 5.16, Definition 21, https://arxiv.org/pdf/2503.19344#page=29

import Mathlib

namespace Prove2MeTomVailayaWeightedTrace

def UnitInterval {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ u v w, u < v → v < w → G.Adj u w → G.Adj u v ∧ G.Adj v w

noncomputable def closure {n m : ℕ} (G : SimpleGraph (Fin n)) (q : ℝ) (x : Fin m → ℝ) : ℝ := by
  classical
  exact ∑ c : Fin n → Fin m,
    if (∀ u v, u.val=0 → v.val+1=n → c u=c v) ∧
      (∀ u v, G.Adj u v → c u ≠ c v) then
      q^((Finset.univ.product (Finset.univ : Finset (Fin n))).filter
        (fun (u,v) => u < v ∧ G.Adj u v ∧ c u < c v)).card *
      (∏ u ∈ Finset.univ.filter (fun u : Fin n => u.val ≠ 0), x (c u))
    else 0

abbrev Parent (a : ℕ) := Fin a → Option (Fin a)
abbrev Word (a : ℕ) := Equiv.Perm (Fin a)
abbrev Section (a : ℕ) := Fin a → Fin a

def OriginalArc {n a : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin a) : Prop :=
  ∃ u' v' : Fin n, u'.val=u.val ∧ v'.val=v.val ∧ G.Adj u' v'

def AugmentedAdj {n a : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin a) : Prop :=
  OriginalArc G u v ∨ (n-1 ≤ u.val ∧ v.val=u.val+1)

def Forest {n a : ℕ} (G : SimpleGraph (Fin n)) (p : Parent a) : Prop :=
  ∀ u,
    (u.val+1 < n → ∀ v, p u=some v → u < v ∧ OriginalArc G u v) ∧
    (n ≤ u.val+1 →
      if u.val+1 < a then ∃ v : Fin a, p u=some v ∧ v.val=u.val+1 else p u=none)

def ForestAdj {a : ℕ} (p : Parent a) (u v : Fin a) : Prop :=
  p u=some v ∨ p v=some u

def First {a : ℕ} (s : Section a) (i : Fin a) : Prop :=
  ∀ j, j < i → s j ≠ s i

def Consecutive {a : ℕ} (s : Section a) : Prop :=
  (∀ i : Fin a, i.val=0 → (s i).val=0) ∧
  ∀ i j : Fin a, j.val=i.val+1 → s j=s i ∨ (s j).val=(s i).val+1

def Available {a : ℕ} (p : Parent a) (w : Word a) (b : Section a) (i j : Fin a) : Prop :=
  ∃ k, k < i ∧ b k=b j ∧ ForestAdj p (w k) (w j)

def CanonicalForestWord {a : ℕ} (p : Parent a) (w : Word a) (b : Section a) : Prop :=
  Consecutive b ∧
  (∀ i j, b i=b j ↔ Relation.ReflTransGen (ForestAdj p) (w i) (w j)) ∧
  (∀ i, First b i → ∀ j, b i=b j → w i ≤ w j) ∧
  (∀ i j, i < j → First b i → First b j → w i < w j) ∧
  ∀ i, ¬ First b i → Available p w b i i ∧
    ∀ j, i ≤ j → b i=b j → Available p w b i j → w i ≤ w j

def partSize {a : ℕ} (s : Section a) (i : Fin a) : ℕ :=
  (Finset.univ.filter (fun j => s j=s i)).card

def Composition {a : ℕ} (b s : Section a) : Prop :=
  Consecutive s ∧ ∀ i j, s i=s j → b i=b j

def PermittedEnds {a : ℕ} (n j : ℕ) (w : Word a) (b s : Section a) : Prop :=
  (∀ i : Fin a, i.val=0 → partSize s i=j) ∧
  ∀ i : Fin a, (w i).val+1=n → ∃ e : Fin a,
    b e=b i ∧ j ≤ partSize s e ∧ ∀ d, b d=b i → s d ≤ s e

noncomputable def inversions {n a : ℕ} (G : SimpleGraph (Fin n)) (w : Word a) : ℕ := by
  classical
  exact ((Finset.univ.product (Finset.univ : Finset (Fin a))).filter
    (fun (u,v) => u < v ∧ AugmentedAdj G u v ∧ w.symm v < w.symm u)).card

noncomputable def elementary {m : ℕ} (x : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, ∏ i ∈ S, x i

noncomputable def weight {a m : ℕ} (b s : Section a) (q : ℝ) (x : Fin m → ℝ) : ℝ := by
  classical
  let bCount := (Finset.univ.image b).card
  let sCount := (Finset.univ.image s).card
  exact (-1 : ℝ)^(sCount-bCount) *
    ∏ i ∈ Finset.univ.filter (fun i => i.val ≠ 0 ∧ First s i),
      elementary x (partSize s i) * (if First b i then ∑ d ∈ Finset.range (partSize s i), q^d else 1)

noncomputable def diagonal {n m : ℕ} (G : SimpleGraph (Fin n)) (j : ℕ) (q : ℝ) (x : Fin m → ℝ) : ℝ := by
  classical
  let a := n+j-1
  exact ∑ p : Parent a, ∑ w : Word a, ∑ b : Section a, ∑ s : Section a,
    if Forest G p ∧ CanonicalForestWord p w b ∧ Composition b s ∧ PermittedEnds n j w b s then
      q^(inversions G w)*weight b s q x
    else 0

end Prove2MeTomVailayaWeightedTrace


