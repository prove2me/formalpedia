-- Prove2me | Definitions.hex_3a.hex_13.Def_IPPComplexities_Unconditional_DiagLaw
-- name    : IPPComplexities_Unconditional_DiagLaw
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:46:29.785596+00:00
-- url     : https://prove2.me/theorems/3a13a97e-558f-52d1-9166-69e817bb117b
-- title:
--   Truncation and code-tree embedding of plans
-- statement:
--   Operations on verifier plans used to turn a resource-bounded verifier into a law on code trees.
--
--   1. `pdepth s` is the depth of a plan (halts have depth $0$; every query, send or receive node adds one level).
--   2. `ptrunc d s` truncates a plan at depth $d$: every non-halting node at depth $d$ becomes a rejecting halt.
--   3. `plabelAt s p` is the code-tree label of the node reached from the root by the path $p$ of child bits (query and receive nodes branch on the bit, a send node continues only along its own bit; missing nodes get label $0$). Labels: halt $b\mapsto b$, query $i\mapsto 2+8i$, send $b\mapsto 3+b$, receive $\mapsto 5$.
--   4. `heapPath pos` is the path from heap position $1$ to heap position $\mathrm{pos}$, and `emb s` is the code tree whose slot $\mathrm{pos}$ carries the label at `heapPath pos`.
--   5. `accProb o` is the acceptance probability of a distribution $o$ on outcomes.
--
--   A plan whose runs never exceed $d$ moves is unchanged (on every input and against every prover) by truncation at depth $d$, and a plan of depth at most $\lfloor n/16\rfloor$ runs against a table prover exactly as its embedded code tree.
-- source:
--   Amit–Goldreich, On the Complexities of Interactive Proofs of Proximity, STOC 2027 submission #297, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/297.pdf, proof of Theorem 1.1 (printed pp. 8–9) and Lemma 3.1 (p. 7)

import Definitions.hex_21.hex_fc.Def_IPPComplexities_Unconditional_DiagCode

namespace IPPComplexities.Unconditional.Diag

/-- Depth of a plan: halts have depth 0. -/
def pdepth {n : ℕ} : Plan n → ℕ
  | .halt _ => 0
  | .query _ l r => max (pdepth l) (pdepth r) + 1
  | .send _ s => pdepth s + 1
  | .receive l r => max (pdepth l) (pdepth r) + 1

/-- Truncation at depth `d`: nodes below depth `d` become rejecting halts. -/
def ptrunc {n : ℕ} : ℕ → Plan n → Plan n
  | _, .halt b => .halt b
  | 0, _ => .halt false
  | d + 1, .query i l r => .query i (ptrunc d l) (ptrunc d r)
  | d + 1, .send b s => .send b (ptrunc d s)
  | d + 1, .receive l r => .receive (ptrunc d l) (ptrunc d r)

/-- Label of the root node of a plan, in the code-tree format. -/
def prootLabel {n : ℕ} : Plan n → ℕ
  | .halt b => if b then 1 else 0
  | .query i _ _ => 2 + 8 * (i : ℕ)
  | .send b _ => if b then 4 else 3
  | .receive _ _ => 5

/-- Label at the node reached by following a path of child bits (children of halts, and the
unused child of a send, are rejecting halts). -/
def plabelAt {n : ℕ} : Plan n → List Bool → ℕ
  | s, [] => prootLabel s
  | .halt _, _ :: _ => 0
  | .query _ l r, b :: p => plabelAt (if b then r else l) p
  | .send b s, b' :: p => if b' = b then plabelAt s p else 0
  | .receive l r, b :: p => plabelAt (if b then r else l) p

/-- Path of child bits from the root (heap position 1) to heap position `pos ≥ 1`. -/
def heapPath (pos : ℕ) : List Bool :=
  if h : pos ≤ 1 then [] else heapPath (pos / 2) ++ [decide (pos % 2 = 1)]
termination_by pos
decreasing_by omega

/-- Embedding of a plan into a code tree (labels are reduced modulo `2^width` only to land in
the label type; for plans over `Fin n` this reduction is the identity). -/
def emb {n : ℕ} (s : Plan n) : CT n := fun pos =>
  ⟨plabelAt s (heapPath pos) % 2 ^ width n, Nat.mod_lt _ (by positivity)⟩

/-- Probability of acceptance of a distribution on outcomes. -/
noncomputable def accProb (o : PMF Outcome) : ℝ := ((o.map Outcome.verdict) true).toReal

end IPPComplexities.Unconditional.Diag


