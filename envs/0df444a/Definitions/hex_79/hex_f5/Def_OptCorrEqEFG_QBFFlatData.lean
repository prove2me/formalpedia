-- Prove2me | Definitions.hex_79.hex_f5.Def_OptCorrEqEFG_QBFFlatData
-- name    : OptCorrEqEFG_QBFFlatData
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-17T20:11:29.49908+00:00
-- url     : https://prove2.me/theorems/79f582a5-979c-5dd7-aa93-90534c108437
-- title:
--   Flat node list for the quantified-formula game
-- statement:
--   The node table first lists the chance root, then the assignment-player decisions, the second decisions, and finally the terminal histories. Each gadget is indexed by its variable or ordered pair of variables. Children identify their parent by its position in the table. The action-count lists, rational leaf utilities, objective coefficients and threshold complete the instance. The explicit order fixes one binary word for each quantified formula.
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, https://arxiv.org/abs/2507.11509v2, Section 3, pp. 10–12 and Appendix C.1, pp. 27–29 (the gadget game for Theorem 1).

import Definitions.hex_77.hex_97.Def_OptCorrEqEFG_QBFDualThreshold

set_option autoImplicit false
namespace OptCorrEqEFG
open Classical

/-- Store a tree using the given ordering of its vertices. -/
def EFG.toFlat {V : Type} [DecidableEq V] (G : EFG V) (vs : List V) : EFGData where
  n := G.n
  acts := List.ofFn G.acts
  nodes := vs.map fun v =>
    (match G.kind v with
     | .leaf u => FlatKind.leaf (List.ofFn u)
     | .chance => FlatKind.chance
     | .player i I => FlatKind.player i.val I,
     (G.inEdge v).map fun (u,l) => (vs.idxOf u,l))

namespace DNFQBF

/-- Compatibility gadgets in variable order, then each universal player's
knowledge gadgets in order followed by its doubt gadget. -/
def gadgetList (Φ : DNFQBF) : List Φ.Gad :=
  (List.finRange Φ.n).map (fun i => ⟨.compat i,trivial⟩) ++
    (List.finRange Φ.n).flatMap fun j => if h : Φ.univ j = true then
      (List.finRange j.val).map (fun i => ⟨.know j ⟨i.val,i.isLt.trans j.isLt⟩,h,i.isLt⟩) ++
        [⟨.doubt j,h⟩] else []

/-- List the chance root, first decisions, second decisions, and terminal
histories in that order. Within each level use the fixed gadget order. -/
def nodeList (Φ : DNFQBF) : List Φ.Node :=
  [.inl ()] ++ Φ.gadgetList.map (fun g => .inr (.inl g)) ++
    (Φ.gadgetList ×ˢ [false,true]).map (fun t => .inr (.inr (.inl t))) ++
    (Φ.gadgetList.sigma (fun g => [false,true] ×ˢ List.finRange (Φ.secActs g.val))).map
      (fun t => .inr (.inr (.inr t)))

/-- The binary threshold instance before packaging its validity proof. -/
noncomputable def flatThreshold (Φ : DNFQBF) : ThrData where
  game := Φ.game.toFlat Φ.nodeList
  obj := List.ofFn Φ.objΦ
  thr := 1

end DNFQBF
end OptCorrEqEFG


