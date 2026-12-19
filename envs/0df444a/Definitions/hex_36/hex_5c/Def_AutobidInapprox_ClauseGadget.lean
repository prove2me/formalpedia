-- Prove2me | Definitions.hex_36.hex_5c.Def_AutobidInapprox_ClauseGadget
-- name    : AutobidInapprox_ClauseGadget
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T00:22:09.845083+00:00
-- url     : https://prove2.me/theorems/365c81c0-788d-5500-8b15-d372c040b4e9
-- title:
--   Clause gadget with $k$ active label autobidders
-- statement:
--   The clause gadget of the MaxCover reduction (Section 4.1 and Table 5), with $k$ active label autobidders.
--
--   There are $k+2$ autobidders and two items, with multiplier cap $M$, no reserve prices and no signals:
--
--   | autobidder | clause item | incumbent clause item |
--   |---|---|---|
--   | $0$: clause autobidder $C$ | $1+\epsilon$ | $(1+\epsilon)/M$ |
--   | $1$: incumbent clause autobidder | $0$ | $1$ |
--   | $2,\dots,k+1$: active label autobidders | $1/M$ | $0$ |
--
--   The clause autobidder competes with the label autobidders active in its clause for the clause item. Each of those values it at $1/M$, while the clause autobidder values it at $1+\epsilon$. On the incumbent clause item it competes with the incumbent clause autobidder, as in Table 5.
--
--   **Formalization Note** `clauseGadget k ε M : Instance (Fin (k + 2)) (Fin 2)`; item `0` is the clause item and item `1` the incumbent clause item.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section 4.1 (p. 20: clause item) and Table 5 (p. 15), as used in the proof of Theorem 4.9 (p. 34)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model

noncomputable section
open Classical

namespace AutobidInapprox

/-- The clause gadget with `k` active label autobidders (arXiv:2602.09110v1, Section 4.1, p. 20,
and Table 5): autobidder `0` is the clause autobidder `C` (values `1 + ε` for the clause item `0`
and `(1 + ε)/M` for the incumbent clause item `1`), autobidder `1` is the incumbent clause
autobidder (values `0` and `1`), and autobidders `2, …, k + 1` are the label autobidders active in
the clause (values `1/M` and `0`). No reserve prices, no signals, multiplier cap `M`. -/
def clauseGadget (k : ℕ) (ε M : ℝ) : Instance (Fin (k + 2)) (Fin 2) :=
  Instance.mk (fun i j => if i = 0 then ![1 + ε, (1 + ε) / M] j
    else if i = 1 then ![0, 1] j else ![1 / M, 0] j) M (fun _ => 0) (fun _ _ => 0)

end AutobidInapprox


