-- Prove2me | Definitions.hex_77.hex_97.Def_OptCorrEqEFG_QBFDualThreshold
-- name    : OptCorrEqEFG_QBFDualThreshold
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-17T19:55:55.71355+00:00
-- url     : https://prove2.me/theorems/7797c03c-fea3-525c-b4c2-f6b9859069d8
-- title:
--   Encoding the threshold-one game of a dual quantified formula
-- statement:
--   Negating a closed prenex CNF interchanges universal and existential quantifiers and replaces each clause by the conjunction of its negated literals. The resulting DNF is padded by an unused final variable and a contradictory term. These additions preserve truth and ensure a nonempty set of variables and terms for the game construction.
--
--   A valid threshold instance represents this game if its threshold is one and a bijection on tree nodes identifies the root structure, labelled parent edges, node kinds, action counts, rational payoffs, and objective vector. Under the bijection, all action choices and all probabilities of play have their original meanings.
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, https://arxiv.org/abs/2507.11509v2, Section 3, pp. 10–12 and Appendix C.1, pp. 27–29. For CNF duality see Eriksson et al., Backdoors for Quantified Boolean Formulas, proof of Lemma 5.4.

import Definitions.hex_df.hex_fb.Def_OptCorrEqEFG_QBFGame
import Definitions.hex_d0.hex_6a.Def_OptCorrEqEFG_Encoding
import Definitions.hex_34.hex_40.Def_QBFBackdoor_encCNF

set_option autoImplicit false

namespace OptCorrEqEFG

/-- The DNF obtained by negating a closed prenex CNF. A trailing dummy
variable and a contradictory term keep the construction valid for empty inputs. -/
def dualGameFormula (x : QBFBackdoor.CNFInst) : DNFQBF where
  n := x.n + 1
  m := x.m + 1
  univ := Fin.lastCases false x.φ.q
  term := Fin.lastCases {((Fin.last x.n),false),((Fin.last x.n),true)}
    (fun k => (x.φ.clause k).image (fun l => (l.1.castSucc,!l.2)))

/-- Relabel the nodes of a game while preserving its players, actions, and labelled edges. -/
def EFG.relabel {V W : Type} (G : EFG V) (e : V ≃ W) : EFG W where
  n := G.n
  acts := G.acts
  kind := fun w => G.kind (e.symm w)
  inEdge := fun w => (G.inEdge (e.symm w)).map (fun (u,l) => (e u,l))

/-- The threshold-one game, with the distinguished player's payoff as objective,
has been written as flat input data, up to node numbering. -/
def DNFQBF.Represents (Φ : DNFQBF) (x : ThrInst) : Prop :=
  x.val.thr = 1 ∧ ∃ e : Φ.Node ≃ Fin x.val.game.nodes.length,
    (⟨x.val.game.toEFG,x.val.omega⟩ : Σ G : EFG (Fin x.val.game.nodes.length), Fin G.n → ℚ) =
    ⟨Φ.game.relabel e,Φ.objΦ⟩

end OptCorrEqEFG


