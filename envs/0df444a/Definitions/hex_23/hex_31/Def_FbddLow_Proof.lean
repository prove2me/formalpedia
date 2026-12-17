-- Prove2me | Definitions.hex_23.hex_31.Def_FbddLow_Proof
-- name    : FbddLow_Proof
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T00:37:20.628717+00:00
-- url     : https://prove2.me/theorems/233108f9-80a9-56f4-949b-cc788bcc4fbb
-- title:
--   Boolean ANF supports, degrees, and residue layers
-- statement:
--   For a family $A$ of subsets of $\{0,\ldots,n-1\}$, define the associated Boolean algebraic normal form over $\mathbb F_2$ by $$f_A(x)=\sum_{T\in A}\prod_{i\in T}x_i.$$ This module defines monomial evaluation, Hamming weight, indicator inputs, the subfamily of monomials of degree at most a bound, exact-degree candidates after zero restrictions, and sums grouped by monomial degree and residue of the binary support code. Residues use Lean's $\operatorname{ZMod}(p)$; in particular, $p=0$ is permitted by the definitions. These are model components for sparse branching-program research, not a running-time theorem.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, extending the public SparseBDD model https://prove2.me/definitions/84e421ab-4c17-590e-adbe-adf1cfc4211c .

import Definitions.hex_84.hex_e4.Def_P10SparseResult

@[expose] public section
set_option autoImplicit false

namespace FbddLow
open Finset

def monomialEval {n : ℕ} (x : SparseBDD.X n) (T : SparseBDD.Term n) : SparseBDD.F :=
  ∏ i ∈ T, if x i then 1 else 0

/-- Evaluation of a Boolean ANF from its monomial support. -/
def anfEval {n : ℕ} (A : SparseBDD.Support n) (x : SparseBDD.X n) : SparseBDD.F :=
  ∑ T ∈ A, monomialEval x T

def ones {n : ℕ} (x : SparseBDD.X n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i = true)

def weight {n : ℕ} (x : SparseBDD.X n) : ℕ := (ones x).card

def indicator {n : ℕ} (S : SparseBDD.Term n) : SparseBDD.X n :=
  fun i => decide (i ∈ S)


def lowPart {n : ℕ} (A : SparseBDD.Support n) (d : ℕ) : SparseBDD.Support n :=
  A.filter (fun T => T.card ≤ d)























 def boolToF2 (b : Bool) : SparseBDD.F := if b then 1 else 0















def layerWeight {n : ℕ} (p k : ℕ) (r : ZMod p)
    (S : SparseBDD.Term n) : SparseBDD.F :=
  if S.card = k then
    if (SparseBDD.code S : ZMod p) = r then 1 else 0
  else 0



/-- One coefficient of the bivariate `u`/residue table: ANF terms of
u-degree `k` whose exponent code is `r` modulo `p`. -/
def uDegreeResidue {n : ℕ} (A : SparseBDD.Support n) (p k : ℕ)
    (r : ZMod p) : SparseBDD.F :=
  ∑ T ∈ A, layerWeight p k r T














/-- Exact-degree support terms compatible with a set of variables left
unfixed; all variables outside that set are fixed to zero. -/
def degreeCandidates {n : ℕ} (A : SparseBDD.Support n) (δ : ℕ)
    (U : Finset (Fin n)) : SparseBDD.Support n :=
  A.filter (fun T => T.card = δ ∧ T ⊆ U)











end FbddLow


