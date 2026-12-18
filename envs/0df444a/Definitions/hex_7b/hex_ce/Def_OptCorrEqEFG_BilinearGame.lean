-- Prove2me | Definitions.hex_7b.hex_ce.Def_OptCorrEqEFG_BilinearGame
-- name    : OptCorrEqEFG_BilinearGame
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-17T21:19:53.933439+00:00
-- url     : https://prove2.me/theorems/7bce62c0-d6d3-5b6a-9391-469769b50798
-- title:
--   Signed bilinear game for the Nash welfare reduction
-- statement:
--   Let $A_t$ be a finite family of square integer matrices. The feasibility problem asks for probability vectors $x,y$ with $x^\top A_t y=0$ for every $t$. The game has one player choosing a signed equation $(s,t)$ and two players choosing indices $i,j$. Its payoff vector is
--   $$
--   (2s A_t[i,j],-2s A_t[i,j],-2s A_t[i,j]).
--   $$
--   The binary input code lists both dimensions and the matrices in equation, row, and column order. This is the welfare variant of the signed game used in Theorem 2.
-- source:
--   Berthelsen and Hansen, On the Computational Complexity of Decision Problems about Multi-Player Nash Equilibria, https://arxiv.org/abs/2001.05196, Proposition 2, Definition 1, Lemma 1, Proposition 3 and Theorem 2, pp. 6–8.

import Definitions.hex_57.hex_b7.Def_OptCorrEqEFG_ThreePlayerTree

set_option autoImplicit false
namespace OptCorrEqEFG.BilinearGame
open HZFixp.Main

/-- The coefficients of a homogeneous bilinear system on two simplices. -/
structure System where
  n : ℕ
  k : ℕ
  a : Fin k → Fin n → Fin n → ℤ

def value (S : System) (t : Fin S.k) (x y : Fin S.n → ℝ) : ℝ :=
  ∑ i, ∑ j, (S.a t i j : ℝ) * x i * y j

def Feasible (S : System) : Prop := ∃ x y : Fin S.n → ℝ,
  AGT.IsLottery x ∧ AGT.IsLottery y ∧ ∀ k, value S k x y = 0

/-- First the positive, then the negative, copy of each equation. -/
def entry (S : System) (r : Fin (S.k+S.k)) (i j : Fin S.n) : ℤ :=
  (finSumFinEquiv.symm r).elim (fun t => S.a t i j) (fun t => -S.a t i j)

/-- The coefficient scale of the three payoffs is $(2,-2,-2)$ in $G'_0$. -/
def utility (S : System) (p : Fin 3) (r : Fin (S.k+S.k)) (i j : Fin S.n) : ℚ :=
  (if p=0 then 2 else -2) * (entry S r i j : ℚ)

def table (S : System) (p : Fin 3) : List ℚ :=
  (List.finRange (S.k+S.k)).flatMap fun r =>
    (List.finRange S.n).flatMap fun i => (List.finRange S.n).map (utility S p r i)

def normal (S : System) : NashData := ⟨[S.k+S.k,S.n,S.n],List.ofFn (table S)⟩
/-- The two dimensions and the coefficient tensor, in equation, row, column order. -/
def coeffList (S : System) : List ℚ :=
  (List.finRange S.k).flatMap fun t =>
    (List.finRange S.n).flatMap fun i => (List.finRange S.n).map (fun j => (S.a t i j : ℚ))

def code (S : System) : List Bool :=
  (FixpReciprocal.fNat S.n ++ FixpReciprocal.fNat S.k ++
   FixpReciprocal.fList FixpReciprocal.fRat (coeffList S)).flatMap EFGData.symBits

def language : Set (List Bool) :=
  {w | ∃ S : System, 0 < S.n ∧ 0 < S.k ∧ code S = w ∧ Feasible S}
end OptCorrEqEFG.BilinearGame


