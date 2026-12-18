-- Prove2me | Definitions.hex_57.hex_b7.Def_OptCorrEqEFG_ThreePlayerTree
-- name    : OptCorrEqEFG_ThreePlayerTree
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-17T20:55:53.994109+00:00
-- url     : https://prove2.me/theorems/57b79357-efa8-59e6-bda9-1c48819d7e68
-- title:
--   Extensive-form representation of a three-player strategic game
-- statement:
--   Given three finite nonempty action sets and three rational payoff tables, form a tree with one stage per player and one leaf for each pure profile. All nodes of a decision level belong to a single information set. A leaf pays the corresponding entries in the original tables. The associated normal-form decision language consists of pairs of a game and a rational threshold for the sum of the three equilibrium payoffs.
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, https://arxiv.org/abs/2507.11509v2, Section 6.1 and Appendix H.1, equations (34)–(40), p. 51. Bilò and Mavronicolas, A Catalog of ∃R-Complete Decision Problems About Nash Equilibria in Multi-Player Games, STACS 2016, Theorem 10, group II, https://doi.org/10.4230/LIPIcs.STACS.2016.17. Also Berthelsen and Hansen, https://arxiv.org/abs/2001.05196, Theorem 2, pp. 7–8.

import Definitions.hex_90.hex_85.Def_HZFixp_Main_NashProblem
import Definitions.hex_79.hex_f5.Def_OptCorrEqEFG_QBFFlatData

set_option autoImplicit false

namespace OptCorrEqEFG.ThreePlayer
open HZFixp.Main

/-- Proper prefixes of a pure profile, followed by full profiles at the leaves. -/
abbrev Profile (D : NashData) := (i : Fin 3) → Fin (D.ms i)
abbrev Vertex (D : NashData) := Unit ⊕ (Fin (D.ms 0) ⊕
  ((Fin (D.ms 0) × Fin (D.ms 1)) ⊕ Profile D))

def profile (D : NashData) (a : Fin (D.ms 0)) (b : Fin (D.ms 1)) (c : Fin (D.ms 2)) : Profile D :=
  Fin.cons a (Fin.cons b (Fin.cons c (fun j => j.elim0)))

def tablePay (D : NashData) (i : Fin 3) (s : Profile D) : ℚ :=
  (D.tables.getD i.val []).getD
    ((s 0).val * (D.ms 1 * D.ms 2) + (s 1).val * D.ms 2 + (s 2).val) 0

/-- Three sequential moves with the entire decision level in one information set.
Thus players do not see the previous choices. -/
def tree (D : NashData) : EFG (Vertex D) where
  n := 3
  acts i := [D.ms i]
  kind
    | .inl () => .player 0 0
    | .inr (.inl _) => .player 1 0
    | .inr (.inr (.inl _)) => .player 2 0
    | .inr (.inr (.inr s)) => .leaf (fun i => tablePay D i s)
  inEdge
    | .inl () => none
    | .inr (.inl a) => some (.inl (),.inr a.val)
    | .inr (.inr (.inl (a,b))) => some (.inr (.inl a),.inr b.val)
    | .inr (.inr (.inr s)) => some (.inr (.inr (.inl (s 0,s 1))),.inr (s 2).val)

def vertices (D : NashData) : List (Vertex D) :=
  let as := List.finRange (D.ms 0)
  let bs := List.finRange (D.ms 1)
  let cs := List.finRange (D.ms 2)
  [.inl ()] ++ as.map (fun a => .inr (.inl a)) ++
    (as ×ˢ bs).map (fun p => .inr (.inr (.inl p))) ++
    ((as ×ˢ bs) ×ˢ cs).map (fun p => .inr (.inr (.inr (profile D p.1.1 p.1.2 p.2))))

def flatGame (D : NashData) := (tree D).toFlat (vertices D)

/-- The normal-form input language used for the lower bound in Theorem 2:
is some equilibrium's total payoff at least the specified rational threshold? -/
def welfareLanguage : Set (List Bool) :=
  { w | ∃ (D : HZFixp.Main.NashInst) (q : ℚ),
    w = ((encNashData D.1 ++ FixpReciprocal.fRat q).flatMap EFGData.symBits) ∧
    ∃ σ : (i : Fin 3) → Fin (D.1.ms i) → ℝ,
      AGT.IsMixedNash D.1.payoff σ ∧ (q : ℝ) ≤ ∑ i, AGT.expectedPayoff D.1.payoff σ i }

end OptCorrEqEFG.ThreePlayer


