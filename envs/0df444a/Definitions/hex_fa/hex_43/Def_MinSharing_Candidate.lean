-- Prove2me | Definitions.hex_fa.hex_43.Def_MinSharing_Candidate
-- name    : MinSharing_Candidate
-- status  : Definition
-- author  : @Jie Luo
-- created : 2026-12-12T01:24:01.348075+00:00
-- url     : https://prove2.me/theorems/fa439f89-6fba-5952-8243-5963c7b1b95a
-- title:
--   Column access to a proposed consumption graph for fair division
-- statement:
--   A candidate consists of a real valuation matrix with $n$ agents and $m$ objects and a proposed support $G$. The degree counts allowed agents for a column and the prefix counter counts earlier columns of degree greater than one. The sharing count is
--   $$\sum_o (\deg_G(o)-1)_+.$$
--   Validity requires every column to have positive degree and the sharing count to meet a specified cutoff. The weight condition requires positive welfare weights making every allowed agent a weighted maximizer. A fair witness is feasible, fair for the specified notion, and supported on allowed edges.
--
--   The access condition formalizes how algorithms can process these data with the costed scan calculus. It permits a fixed finite set of registers to be updated on each column using the index, prior count, valuations and incidence indicators, and allows queries for incidence and prior counts.
-- source:
--   Sandomirskiy and Segal-Halevi, Efficient Fair Division with Minimal Sharing, https://arxiv.org/pdf/1908.01669v3, p.14, steps 1–3 of the proof of Theorem 3.6(a), and p.9, Lemma 2.3. Auxiliary data and machine access specification.

import Definitions.hex_10.hex_3d.Def_MinSharing_CostedScan
import Definitions.hex_4e.hex_25.Def_MinSharing_Setting

set_option autoImplicit false
noncomputable section
namespace MinSharing
open Scan Finset CompetitiveChores.RichFamily

/-- An instance and a proposed consumption graph. -/
structure Candidate (n : ℕ) where
  m : ℕ
  v : Fin n → Fin m → ℝ
  G : Fin n → Fin m → Prop

open scoped Classical

variable {n : ℕ}

namespace Candidate

def edge (d : Candidate n) (i : Fin n) (j : Fin d.m) : ℝ :=
  if d.G i j then 1 else 0

def degree (d : Candidate n) (j : Fin d.m) : ℕ :=
  (univ.filter fun i => d.G i j).card

def shares (d : Candidate n) : ℕ := ∑ j, (d.degree j - 1)

def prior (d : Candidate n) (r : ℕ) : ℕ :=
  (univ.filter fun j : Fin d.m => j.val < r ∧ 1 < d.degree j).card

def supported (d : Candidate n) (z : Fin n → Fin d.m → ℝ) : Prop :=
  ∀ i j, 0 < z i j → d.G i j

def weights (d : Candidate n) : Prop :=
  ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ ∀ i l j, d.G i j → w l * d.v l j ≤ w i * d.v i j

def fair (d : Candidate n) (F : Fairness) (z : Fin n → Fin d.m → ℝ) : Prop :=
  IsFeasible z ∧ IsFair F d.v z ∧ d.supported z

def valid (d : Candidate n) (b : ℕ) : Prop :=
  (∀ j, 0 < d.degree j) ∧ d.shares ≤ b

/-- Access to a stream of columns via bounded-register folds and queries. -/
structure Readable {X L : Type} (S : Source X L) (T : X → ℕ) (D : X → Candidate n) : Prop where
  fold : ∀ {I : Type} [Fintype I] (u : X → ℕ → I → ℝ),
    (∀ i, Can S T (fun x => u x 0 i)) →
    (∀ {Y K : Type} (Q : Source Y K) (U : Y → ℕ) (f : Y → X) (j : ∀ y, Fin (D (f y)).m),
      Can Q U (fun y => ((j y).val : ℝ)) →
      (∀ i, Can Q U (fun y => u (f y) (j y).val i)) →
      (∀ i, Can Q U (fun y => (D (f y)).v i (j y))) →
      (∀ i, Can Q U (fun y => (D (f y)).edge i (j y))) →
      Can Q U (fun y => ((D (f y)).prior (j y).val : ℝ)) →
      ∀ i, Can Q U (fun y => u (f y) ((j y).val+1) i)) →
    ∀ i, Can S T (fun x => u x (D x).m i)
  query : ∀ (j : ∀ x, Fin (D x).m), Can S T (fun x => ((j x).val : ℝ)) →
    (∀ i, Can S T (fun x => (D x).edge i (j x))) ∧
    Can S T (fun x => ((D x).prior (j x).val : ℝ))

end Candidate
end MinSharing


