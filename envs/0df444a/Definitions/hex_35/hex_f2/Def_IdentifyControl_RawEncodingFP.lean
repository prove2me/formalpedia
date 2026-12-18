-- Prove2me | Definitions.hex_35.hex_f2.Def_IdentifyControl_RawEncodingFP
-- name    : IdentifyControl_RawEncodingFP
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-17T22:57:08.000661+00:00
-- url     : https://prove2.me/theorems/35f226c3-8885-5549-8faf-37c129cbfd1c
-- title:
--   Coded forbidden-pair instances $\mathrm{mkFP}$ and $\mathrm{mkFPId}$ from raw instances
-- statement:
--   Coded instances of the forbidden-pairs problems of Theorems C.1 and C.2 (Klimm and Matuschke, *When to Identify Is to Control*, arXiv:2602.16311v1, Appendix C, pp. 21–23), built from a raw instance $r$ of the published raw encoding (a node count $N$, a list of arcs as (tail, head) numbers, terminals, a list of pairs of arc indices, and prescribed-arc flags) and a budget $k$.
--
--   1. $\mathrm{pairsOf}(r)$ is the list of raw pairs $(i,j)$ with $i,j$ valid arc indices and $i\neq j$, read as pairs of arcs of the coded digraph.
--   2. $\mathrm{mkFP}(r,k)$ is the Forbidden Pairs $s$-$t$-Path Interdiction instance $(D,s,t,\mathcal F,k)$ whose digraph $D$, terminals $s,t$ and arcs are those of the published completion code $\mathrm{mkC}(r,0)$ (nodes $\{0,\dots,N\}$, numbers clamped to $N$), and whose forbidden pairs are $\mathrm{pairsOf}(r)$.
--   3. $\mathrm{mkFPId}(r,k)$ is the instance $(D,s,t,\mathcal F,\bar E,k)$ of the completion problem with forbidden pairs, which in addition prescribes the arcs $\bar E$ flagged in $r$.
--
--   These constructions turn the raw outputs of the Theorem C.1 stage and of the three-copies stage of Theorem C.2 into problem instances, so that the hardness reductions can be stated on codes.
--
--   **Formalization Note** Dropping out-of-range or degenerate raw pairs makes $\mathrm{mkFP}$ total. On raw instances that number a typed instance with distinct pair entries, no pair is dropped.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, Appendix C, Theorems C.1 and C.2, pp. 21-23 (PDF 22-24): instances (D, s, t, F, k) and (D, s, t, F, Ebar, k)

import Definitions.hex_a3.hex_a8.Def_IdentifyControl_RawEncoding

set_option autoImplicit false

namespace IdentifyControl

namespace RawEncoding

/-- The forbidden pairs of a raw instance `rf`, as pairs of arc indices of the coded digraph
`(mkC rf 0).G`; raw pairs with an index out of range or with two equal entries are dropped. -/
def pairsOf (rf : RFP) : List (Fin (mkC rf 0).G.arcs.length × Fin (mkC rf 0).G.arcs.length) :=
  rf.2.2.2.2.1.filterMap (fun p =>
    if h : p.1 < (mkC rf 0).G.arcs.length ∧ p.2 < (mkC rf 0).G.arcs.length ∧ p.1 ≠ p.2 then
      some (⟨p.1, h.1⟩, ⟨p.2, h.2.1⟩) else none)

lemma pairsOf_ne (rf : RFP) : ∀ p ∈ pairsOf rf, p.1 ≠ p.2 := by
  intro p hp
  simp only [pairsOf, List.mem_filterMap] at hp
  obtain ⟨q, _, hq⟩ := hp
  split_ifs at hq with h
  cases hq
  intro h'
  exact h.2.2 (congrArg Fin.val h')

/-- The Forbidden Pairs `s`-`t`-Path Interdiction instance (Theorem C.1) coded by a raw instance
`rf` and a budget `k`: the digraph, terminals and arcs of `mkC rf k`, and the pairs `pairsOf rf`. -/
def mkFP (rf : RFP) (k : ℕ) : FPInst :=
  ⟨(mkC rf 0).G, (mkC rf 0).s, (mkC rf 0).t, pairsOf rf, pairsOf_ne rf, k⟩

/-- The identifying-set completion instance with forbidden pairs (Theorem C.2) coded by a raw
instance `rf` and a budget `k`: as `mkFP`, with the prescribed arcs `Ē` read from the flags of
`rf`. -/
def mkFPId (rf : RFP) (k : ℕ) : FPIdInst :=
  ⟨(mkC rf 0).G, (mkC rf 0).s, (mkC rf 0).t, pairsOf rf, pairsOf_ne rf, (mkC rf 0).Ebar, k⟩

end RawEncoding

end IdentifyControl


