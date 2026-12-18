-- Prove2me | Definitions.hex_51.hex_b9.Def_OptCorrEqEFG_NashSentence
-- name    : OptCorrEqEFG_NashSentence
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-17T20:43:49.521682+00:00
-- url     : https://prove2.me/theorems/51b9efdc-c5c5-5ff7-87b6-0f66fdde91c8
-- title:
--   An existential sentence for Nash threshold constraints
-- statement:
--   For the real sentence representing equations (34)–(40), each distinct named variable is assigned the position of its first occurrence. Each rational literal is fixed by an integer-coefficient linear equation. For each player $i$ and leaf $v$, let $p_i(v)$ be the product of the chance and opponent factors along the path to $v$. Given a behavioral profile, introduce a payoff variable for each player and continuation values for personal histories and information sets. A history value is the sum of terminal utilities weighted by $p_i(v)$ and the values at the next information sets. The value at an information set bounds the value for every action from it. The value at the empty personal history is bounded by the player's actual expected payoff. The system includes the behavioral simplex constraints and the lower bound on the weighted sum of payoffs.
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, https://arxiv.org/abs/2507.11509v2, Appendix H.1, p. 51, equations (34)–(40).

import Definitions.hex_89.hex_18.Def_OptCorrEqEFG_Behavioral
import Definitions.hex_72.hex_b2.Def_ApproxPolySatCH_Main_Supplement_ExistentialReals

set_option autoImplicit false
namespace OptCorrEqEFG.NashFormula
open ApproxPolySatCH.Main.Supplement

/-- Variables in Appendix H.1, indexed by player and personal information. -/
inductive Name where
  | probability (i I a : ℕ)
  | payoff (i : ℕ)
  | history (i : ℕ) (h : List (ℕ × ℕ))
  | bound (i I : ℕ)
  deriving DecidableEq

abbrev Key := ℚ ⊕ Name
inductive Expr where
  | atom (k : Key)
  | add (a b : Expr)
  | mul (a b : Expr)

def c (q : ℚ) : Expr := .atom (.inl q)
def var (k : Name) : Expr := .atom (.inr k)
def sum (xs : List Expr) : Expr := xs.foldr Expr.add (c 0)
def prod (xs : List Expr) : Expr := xs.foldr Expr.mul (c 1)

structure Row where
  equality : Bool
  lhs : Expr
  rhs : Expr

def eqRow (a b : Expr) : Row := ⟨true,a,b⟩
def leRow (a b : Expr) : Row := ⟨false,a,b⟩

def Expr.keys : Expr → List Key
  | .atom k => [k]
  | .add a b | .mul a b => a.keys ++ b.keys

def Row.keys (r : Row) := r.lhs.keys ++ r.rhs.keys

local instance : BEq Key := instBEqOfDecidableEq

def slot (ks : List Key) (k : Key) : RealTerm ks.length :=
  if h : ks.idxOf k < ks.length then .var ⟨ks.idxOf k,h⟩ else .zero

def Expr.compile (ks : List Key) : Expr → RealTerm ks.length
  | .atom k => slot ks k
  | .add a b => .add (a.compile ks) (b.compile ks)
  | .mul a b => .mul (a.compile ks) (b.compile ks)

def Row.compile (ks : List Key) (r : Row) : RealFormula ks.length :=
  if r.equality then .equal (r.lhs.compile ks) (r.rhs.compile ks)
  else .neg (.less (r.rhs.compile ks) (r.lhs.compile ks))

def numeral {n : ℕ} (v : ℕ) : RealTerm n :=
  v.bits.foldr (fun b x => .add (if b then .one else .zero) (.mul (.add .one .one) x)) .zero

/-- Each rational literal gets a real variable with a linear equation fixing its value. -/
def pin (ks : List Key) (q : ℚ) : RealFormula ks.length :=
  let p := RealTerm.mul (numeral q.den) (slot ks (.inl q))
  if q.num < 0 then .equal (.add p (numeral q.num.natAbs)) .zero
  else .equal p (numeral q.num.natAbs)

def conjunction {n : ℕ} (fs : List (RealFormula n)) : RealFormula n :=
  fs.foldr RealFormula.conj (.equal .zero .zero)

def sentence (rows : List Row) : RealSentence :=
  let ks := rows.flatMap Row.keys
  let qs := ks.filterMap (fun | Sum.inl q => some q | _ => none)
  ⟨ks.length,conjunction (qs.map (pin ks) ++ rows.map (Row.compile ks))⟩

variable {N : ℕ} (G : EFG (Fin N))

def edge (excluded : Option (Fin G.n)) (e : Fin N × (ℚ ⊕ ℕ)) : Expr :=
  match G.kind e.1,e.2 with
  | .chance,.inl q => c q
  | .player j I,.inr a =>
    if excluded = some j then c 1 else
    if I < G.numInfo j ∧ a < G.numAct j I then var (.probability j.val I a) else c 0
  | _,_ => c 0

def reachExpr (excluded : Option (Fin G.n)) (v : Fin N) := prod ((G.path v).map (edge G excluded))

def leafList : List (Fin N) :=
  (List.finRange N).filter fun v => match G.kind v with | .leaf _ => true | _ => false

def utility (i : Fin G.n) (v : Fin N) : ℚ :=
  match G.kind v with | .leaf u => u i | _ => 0

def payoffExpr (i : Fin G.n) :=
  sum ((leafList G).map fun v => .mul (reachExpr G none v) (c (utility G i v)))

def histories (i : Fin G.n) := (leafList G).flatMap fun v => (G.hist i v).inits

noncomputable def historyExpr (i : Fin G.n) (h : List (ℕ × ℕ)) :=
  Expr.add (sum ((leafList G).map fun v => if G.hist i v = h then
    .mul (c (utility G i v)) (reachExpr G (some i) v) else c 0))
    (sum ((List.finRange (G.numInfo i)).map fun J =>
      if G.infoHist i J.val = h then var (.bound i.val J.val) else c 0))

noncomputable def infoRows (i : Fin G.n) (J : Fin (G.numInfo i)) : List Row :=
  let as := List.finRange (G.numAct i J.val)
  let p := fun a : Fin (G.numAct i J.val) => var (.probability i.val J.val a.val)
  eqRow (sum (as.map p)) (c 1) ::
    (as.map (fun a => leRow (c 0) (p a))) ++
    as.map (fun a => leRow (var (.history i.val (G.infoHist i J.val ++ [(J.val,a.val)])))
      (var (.bound i.val J.val)))

noncomputable def playerRows (i : Fin G.n) : List Row :=
  eqRow (var (.payoff i.val)) (payoffExpr G i) ::
  leRow (var (.history i.val [])) (var (.payoff i.val)) ::
    (histories G i).map (fun h => eqRow (var (.history i.val h)) (historyExpr G i h)) ++
    (List.finRange (G.numInfo i)).flatMap (infoRows G i)

noncomputable def rows (ω : Fin G.n → ℚ) (lam : ℚ) : List Row :=
  leRow (c lam) (sum ((List.finRange G.n).map fun i =>
    .mul (c (ω i)) (var (.payoff i.val)))) :: (List.finRange G.n).flatMap (playerRows G)

noncomputable def nashSentence (ω : Fin G.n → ℚ) (lam : ℚ) : RealSentence := sentence (rows G ω lam)
end OptCorrEqEFG.NashFormula


