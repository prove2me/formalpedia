-- Prove2me | Definitions.hex_c2.hex_c1.Def_OptCorrEqEFG_T5K_HIF
-- name    : OptCorrEqEFG_T5K_HIF
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T05:04:34.250741+00:00
-- url     : https://prove2.me/theorems/c2c1db9e-5c88-5ec8-acb0-6cb2f55ceb69
-- title:
--   Theorem 5 proof library: hardness construction
-- statement:
--   Proof library for Theorem 5 of the mission (FIXP-completeness of computing a behavioral Nash equilibrium of an extensive-form game). This unit is one link of a chain of definition units that together hold the formal proof; it contains the reduction from basic FIXP to Nash in extensive-form games: monomial games (a chance root uniform over local games, each a binary tree of distinct movers), the gadgets (clamp, signed scaled product), the player layout, and the gadget list for a basic FIXP instance (projection by multiplier players, squaring chain for the global scale, numerator/denominator parts of each circuit wire, output gadgets).
-- source:
--   Cheval, Horn, Paul, Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Section 6.2 and Appendix H (Theorem 5, p. 54); hardness after Etessami-Yannakakis 2010, Theorem 18

import Definitions.hex_b8.hex_b6.Def_OptCorrEqEFG_Problems
import Definitions.hex_58.hex_a4.Def_FixpReciprocal_FIXPComplete
section PK_Sol5_HardIface
set_option autoImplicit false
namespace OptCorrEqEFG.T5H
open FixpReciprocal
structure Mono where
  owner : ℕ
  act : ℕ
  coef : ℚ
  others : List ℕ
structure MSpec where
  np : ℕ
  monos : List Mono
def movers (e : Mono) : List ℕ := e.owner :: e.others
def subSize (e : Mono) : ℕ := 2 ^ ((movers e).length + 1) - 1
namespace MSpec
variable (s : MSpec)
def locals : List Mono := s.monos ++ (List.range s.np).map fun p => ⟨p, 0, 0, []⟩
def E : ℕ := s.locals.length
def loc (j : ℕ) : Mono := s.locals.getD j ⟨0, 0, 0, []⟩
def base (j : ℕ) : ℕ := 1 + ((s.locals.take j).map subSize).sum
def leafOK (e : Mono) (b : ℕ) : Bool :=
  let L := (movers e).length
  decide ((b / 2 ^ (L - 1)) % 2 = e.act) &&
    (List.range (L - 1)).all fun ℓ => decide ((b / 2 ^ (L - 2 - ℓ)) % 2 = 1)
def leafPay (e : Mono) (b : ℕ) : List ℚ :=
  (List.range s.np).map fun i => if i = e.owner ∧ leafOK e b = true then e.coef else 0
def subNodes (j : ℕ) : List (FlatKind × Option (ℕ × (ℚ ⊕ ℕ))) :=
  let e := s.loc j
  let L := (movers e).length
  (List.range (L + 1)).flatMap fun ℓ => (List.range (2 ^ ℓ)).map fun b =>
    (if ℓ < L then FlatKind.player ((movers e).getD ℓ 0) 0 else FlatKind.leaf (s.leafPay e b),
     if ℓ = 0 then some (0, Sum.inl (1 / (s.E : ℚ)))
     else some (s.base j + 2 ^ (ℓ - 1) - 1 + b / 2, Sum.inr (b % 2)))
end MSpec
def monoData (s : MSpec) : EFGData :=
  ⟨s.np, List.replicate s.np [2],
    (FlatKind.chance, none) :: (List.range s.E).flatMap s.subNodes⟩
def MSpec.WF (s : MSpec) : Prop :=
  ∀ e ∈ s.monos, e.owner < s.np ∧ e.act < 2 ∧ (∀ o ∈ e.others, o < s.np) ∧ (movers e).Nodup ∧
    e.others.length ≤ 3
abbrev Poly := List (ℚ × List ℕ)
structure Gadget where
  v : ℕ
  w : ℕ
  A : Poly
  B : Poly
def Gadget.monos (g : Gadget) : List Mono :=
  g.A.map (fun m => ⟨g.w, 0, m.1, m.2⟩) ++ g.B.map (fun m => ⟨g.w, 1, m.1, g.v :: m.2⟩) ++
    [⟨g.v, 1, 1, []⟩, ⟨g.v, 1, -1, [g.w]⟩, ⟨g.v, 0, 1, [g.w]⟩]
def aff (v : ℕ) (A : Poly) : Gadget := ⟨v, v + 1, A, [(1, [])]⟩
def prodG (tw vp vn c1 c2 Pp Pn Qp Qn : ℕ) : List Gadget :=
  [aff c1 [(1, [Qp])], aff c2 [(1, [Qn])],
   ⟨vp, vp + 1, [(1, [Pp, c1]), (1, [Pn, c2])], [(1, [tw])]⟩,
   ⟨vn, vn + 1, [(1, [Pp, c2]), (1, [Pn, c1])], [(1, [tw])]⟩]
section Hard
variable (I : BasicData)
def nI : ℕ := I.circ.n
def mR : ℕ := I.rows.length
def K : ℕ := I.circ.n + I.circ.ops.length
def Lsz : ℕ := (encBasicData I).length + 1
def bexp : ℕ := 16 * (Lsz I) ^ 4
def lexp : ℕ := 64 * (Lsz I) ^ 6
def Bq : ℚ := 2 ^ bexp I
def Lam : ℚ := 2 ^ lexp I
def Rq : ℚ := (mR I + 1) * Lam I * Bq I
def kap : ℚ := 1 / (2 * (Bq I + Rq I))
def Dexp : ℕ := 2 * K I + bexp I + Lsz I + 8
def aE (r j : ℕ) : ℚ := ((I.rows.getD r ([], 0)).1).getD j 0
def bE (r : ℕ) : ℚ := (I.rows.getD r ([], 0)).2
def Xv (j : ℕ) : ℕ := j
def Pv (r : ℕ) : ℕ := 2 * nI I + r
def Yv (j : ℕ) : ℕ := 2 * nI I + mR I + 2 * j
def TB : ℕ := 4 * nI I + mR I
def Tv (i : ℕ) : ℕ := TB I + 4 * i
def Cv (i : ℕ) : ℕ := TB I + 4 * i + 2
def OB : ℕ := TB I + 4 * (Dexp I + 1)
def numV (j : ℕ) : ℕ := OB I + 4 * j
def denV (j : ℕ) : ℕ := OB I + 4 * j + 2
def CB : ℕ := OB I + 4 * nI I
def blk (k : ℕ) : ℕ := CB I + 40 * k
def Np (k : ℕ) : ℕ := blk I k
def Nn (k : ℕ) : ℕ := blk I k + 2
def Mp (k : ℕ) : ℕ := blk I k + 4
def Mn (k : ℕ) : ℕ := blk I k + 6
def tw : ℕ := Tv I (Dexp I)
def npl : ℕ := CB I + 40 * K I
def tGadgets : List Gadget :=
  aff (Tv I 0) [(1 / 2, [])] ::
  (List.range (Dexp I)).flatMap fun i =>
    [aff (Cv I i) [(1, [Tv I i])], aff (Tv I (i + 1)) [(1, [Tv I i, Cv I i])]]
def yGadgets : List Gadget :=
  (List.range (nI I)).map fun j =>
    aff (Yv I j) ([(2 * Bq I * kap I, [Xv j]), (kap I * Rq I, [])] ++
      (List.range (mR I)).map fun r => (-(kap I * Lam I * aE I r j), [Pv I r]))
def pMonos : List Mono :=
  (List.range (mR I)).flatMap fun r =>
    (List.range (nI I)).map (fun j => (⟨Pv I r, 1, aE I r j / kap I, [Yv I j]⟩ : Mono)) ++
    [⟨Pv I r, 1, -((List.range (nI I)).map (fun j => aE I r j * (Bq I + Rq I))).sum - bE I r, []⟩]
def wireGadgets (k : ℕ) : List Gadget :=
  let b := blk I k
  let t := tw I
  if k < nI I then
    [aff (Np I k) [(1 / kap I, [t, Yv I k]), (-(Rq I), [t])], aff (Nn I k) [(Bq I, [t])],
     aff (Mp I k) [(1, [t])], aff (Mn I k) []]
  else
    match I.circ.ops.getD (k - nI I) (AlgOp.const 0) with
    | AlgOp.const q =>
      [aff (Np I k) [(max q 0, [t])], aff (Nn I k) [(max (-q) 0, [t])],
       aff (Mp I k) [(1, [t])], aff (Mn I k) []]
    | AlgOp.add i j =>
      prodG t (b + 8) (b + 10) (b + 12) (b + 14) (Np I i) (Nn I i) (Mp I j) (Mn I j) ++
      prodG t (b + 16) (b + 18) (b + 20) (b + 22) (Np I j) (Nn I j) (Mp I i) (Mn I i) ++
      [aff (Np I k) [(1, [b + 8]), (1, [b + 16])], aff (Nn I k) [(1, [b + 10]), (1, [b + 18])]] ++
      prodG t (Mp I k) (Mn I k) (b + 24) (b + 26) (Mp I i) (Mn I i) (Mp I j) (Mn I j)
    | AlgOp.sub i j =>
      prodG t (b + 8) (b + 10) (b + 12) (b + 14) (Np I i) (Nn I i) (Mp I j) (Mn I j) ++
      prodG t (b + 16) (b + 18) (b + 20) (b + 22) (Np I j) (Nn I j) (Mp I i) (Mn I i) ++
      [aff (Np I k) [(1, [b + 8]), (1, [b + 18])], aff (Nn I k) [(1, [b + 10]), (1, [b + 16])]] ++
      prodG t (Mp I k) (Mn I k) (b + 24) (b + 26) (Mp I i) (Mn I i) (Mp I j) (Mn I j)
    | AlgOp.mul i j =>
      prodG t (Np I k) (Nn I k) (b + 8) (b + 10) (Np I i) (Nn I i) (Np I j) (Nn I j) ++
      prodG t (Mp I k) (Mn I k) (b + 12) (b + 14) (Mp I i) (Mn I i) (Mp I j) (Mn I j)
    | AlgOp.div i j =>
      prodG t (b + 8) (b + 10) (b + 12) (b + 14) (Np I i) (Nn I i) (Mp I j) (Mn I j) ++
      prodG t (Np I k) (Nn I k) (b + 16) (b + 18) (b + 8) (b + 10) (Np I j) (Nn I j) ++
      prodG t (b + 20) (b + 22) (b + 24) (b + 26) (Mp I i) (Mn I i) (Np I j) (Nn I j) ++
      prodG t (Mp I k) (Mn I k) (b + 28) (b + 30) (b + 20) (b + 22) (Np I j) (Nn I j)
    | AlgOp.max i j =>
      prodG t (b + 8) (b + 10) (b + 12) (b + 14) (Np I i) (Nn I i) (Mp I j) (Mn I j) ++
      prodG t (b + 16) (b + 18) (b + 20) (b + 22) (Np I j) (Nn I j) (Mp I i) (Mn I i) ++
      [aff (b + 24) [(1, [b + 8]), (1, [b + 18])], aff (b + 26) [(1, [b + 16]), (1, [b + 10])],
       aff (b + 28) [(1, [b + 26]), (-1, [b + 24])],
       aff (Np I k) [(1, [b + 24]), (1, [b + 28])], aff (Nn I k) [(1, [b + 10]), (1, [b + 18])]] ++
      prodG t (Mp I k) (Mn I k) (b + 30) (b + 32) (Mp I i) (Mn I i) (Mp I j) (Mn I j)
    | AlgOp.min i j =>
      prodG t (b + 8) (b + 10) (b + 12) (b + 14) (Np I i) (Nn I i) (Mp I j) (Mn I j) ++
      prodG t (b + 16) (b + 18) (b + 20) (b + 22) (Np I j) (Nn I j) (Mp I i) (Mn I i) ++
      [aff (b + 24) [(1, [b + 8]), (1, [b + 18])], aff (b + 26) [(1, [b + 16]), (1, [b + 10])],
       aff (b + 28) [(1, [b + 24]), (-1, [b + 26])],
       aff (Np I k) [(1, [b + 24]), (-1, [b + 28])], aff (Nn I k) [(1, [b + 10]), (1, [b + 18])]] ++
      prodG t (Mp I k) (Mn I k) (b + 30) (b + 32) (Mp I i) (Mn I i) (Mp I j) (Mn I j)
def outGadgets : List Gadget :=
  (List.range (nI I)).flatMap fun j =>
    let o := I.circ.out.getD j 0
    [aff (numV I j) [(1, [Np I o]), (Bq I, [Mp I o]), (-1, [Nn I o]), (-(Bq I), [Mn I o])],
     aff (denV I j) [(2 * Bq I, [Mp I o]), (-(2 * Bq I), [Mn I o])],
     ⟨Xv j, nI I + j, [(1, [numV I j])], [(1, [denV I j])]⟩]
def allGadgets : List Gadget :=
  tGadgets I ++ yGadgets I ++ (List.range (K I)).flatMap (wireGadgets I) ++ outGadgets I
def hardSpec : MSpec := ⟨npl I, (allGadgets I).flatMap Gadget.monos ++ pMonos I⟩
def hardData : EFGData := monoData (hardSpec I)
def hardRecov : List (ℕ × ℚ × ℚ) := (List.range (nI I)).map fun j => (2 * j + 1, 2 * Bq I, -(Bq I))
end Hard
noncomputable def evalPoly (q : ℕ → ℝ) (A : Poly) : ℝ := (A.map fun m => (m.1 : ℝ) * (m.2.map q).prod).sum
noncomputable def gain (s : MSpec) (q : ℕ → ℝ) (p : ℕ) : ℝ :=
  ((s.monos.filter (fun e => e.owner = p)).map fun e =>
    (if e.act = 1 then (1 : ℝ) else -1) * (e.coef : ℝ) * (e.others.map q).prod).sum
def GRel (q : ℕ → ℝ) (g : Gadget) : Prop :=
  q g.v * evalPoly q g.B = evalPoly q g.A ∨ (q g.v = 1 ∧ evalPoly q g.B < evalPoly q g.A) ∨
    (q g.v = 0 ∧ evalPoly q g.A < 0)
noncomputable def pGain (I : BasicData) (q : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (nI I), ((aE I r j / kap I : ℚ) : ℝ) * q (Yv I j) -
    (((List.range (nI I)).map (fun j => aE I r j * (Bq I + Rq I))).sum + bE I r : ℚ)
end OptCorrEqEFG.T5H

end PK_Sol5_HardIface


