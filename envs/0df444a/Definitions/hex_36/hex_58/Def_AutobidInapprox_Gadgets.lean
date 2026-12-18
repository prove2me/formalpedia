-- Prove2me | Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
-- name    : AutobidInapprox_Gadgets
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:49:32.353499+00:00
-- url     : https://prove2.me/theorems/3658cc60-8acf-506c-b755-42ec08871a3c
-- title:
--   Label assignment gadget (5), reserve gadget (Table 6), edge gadget (Tables 4-5), second highest multiplier
-- statement:
--   * **Label assignment gadget** (5): autobidders $\sigma\in L$, items $L\cup\{\star\}$, $v_{\sigma\sigma}=\eta M$, $v_{\sigma\sigma'}=\eta$ ($\sigma'\ne\sigma$), $v_{\sigma\star}=\eta K$; bound $M$; no reserves. `labelGadgets d` places $d$ copies side by side (zero values across copies).
--   * **Reserve gadget** (Table 6): autobidders 1, 2, target; items 1, 2, target; values $(0,2r,r)$, $(r/2,r,r/2)$, $(0,0,v)$; bound $M$; no reserves.
--   * **Edge gadget** (Tables 4, 5) inside an instance $I$: distinct autobidders $c(\sigma)$ ($\sigma\in L$, injective), edge autobidder $e$ and incumbent $b$; distinct items $\mathrm{ei}$ (edge item) and $\mathrm{ii}$ (incumbent edge item) without item reserve; $v_{e,\mathrm{ei}}=1+\varepsilon$, $v_{c(\sigma),\mathrm{ei}}=1/M$, others value $\mathrm{ei}$ at $0$; $v_{e,\mathrm{ii}}=(1+\varepsilon)/M$, $v_{b,\mathrm{ii}}=1$, others value $\mathrm{ii}$ at $0$; $e$ values no other item, $b$ values no other item.
--   * $\mathrm{secondHighest}(m)=\max_{\sigma\ne\sigma'}\min(m_\sigma,m_{\sigma'})$, the second highest entry ($0$ if $|L|\le1$).
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, equation (5) and Table 1, p. 12 (PDF 14); Tables 4-5, pp. 15-16 (PDF 17-18); Table 6, p. 37 (PDF 39); Lemma 4.3, p. 19 (PDF 21)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The label assignment gadget** (arXiv:2602.09110v1, equation (5) and Table 1, p. 12): `|L|`
autobidders (one per label `σ ∈ L`) and `|L| + 1` items (`some σ'` is item `σ'`, `none` is item
`|L| + 1`), with values
`v_{σ,σ'} = η·M` if `σ = σ'`, `η·1` if `σ ≠ σ'`, and `v_{σ,none} = η·K`.
Multiplier bound `M`, no reserve prices. -/
def labelGadget (L : Type) (η M K : ℝ) : Instance L (Option L) :=
  { val := fun σ j => η * j.elim K (fun σ' => if σ = σ' then M else 1)
    M := M
    reserve := fun _ => 0
    signal := fun _ _ => 0 }

/-- `d` label assignment gadgets side by side (Section 4.1, p. 19): autobidders `(i, σ)` and items
`(i, j)` for `i ∈ [d]`; autobidder `(i, σ)` values item `(i, j)` as in `labelGadget` and the items
of the other gadgets at `0`. -/
def labelGadgets (d : ℕ) (L : Type) (η M K : ℝ) : Instance (Fin d × L) (Fin d × Option L) :=
  { val := fun p q => if p.1 = q.1 then (labelGadget L η M K).val p.2 q.2 else 0
    M := M
    reserve := fun _ => 0
    signal := fun _ _ => 0 }

/-- **The reserve price gadget of Li and Tang** (Table 6, arXiv:2602.09110v1, p. 37). Autobidders
`0` (Autobidder 1), `1` (Autobidder 2), `2` (the target autobidder); items `0` (Item 1), `1`
(Item 2), `2` (the target item); values
`Autobidder 1: (0, 2r, r)`, `Autobidder 2: (r/2, r, r/2)`, `target autobidder: (0, 0, v)`.
Multiplier bound `M`, no reserve prices. -/
def reserveGadget (r v M : ℝ) : Instance (Fin 3) (Fin 3) :=
  { val := ![![0, 2 * r, r], ![r / 2, r, r / 2], ![0, 0, v]]
    M := M
    reserve := fun _ => 0
    signal := fun _ _ => 0 }

/-- **The edge autobidder and the incumbent edge autobidder** (Tables 4 and 5,
arXiv:2602.09110v1, pp. 14-16) inside an instance `I`. For an edge `e` there are the autobidders
`c σ` (`σ ∈ L`) with multipliers `m_{e,σ}`, the edge autobidder `edgeB` and the incumbent edge
autobidder `incB`, all distinct; there are two distinct items, the edge item and the incumbent edge
item, with no item reserve price. Values:
* edge item: `1 + ε` for `edgeB`, `1/M` for every `c σ`, `0` for every other autobidder;
* incumbent edge item: `(1 + ε)/M` for `edgeB`, `1` for `incB`, `0` for every other autobidder;
* `edgeB` values only these two items and `incB` only the incumbent edge item.
The autobidders `c σ` may take part in other gadgets of `I`. -/
structure EdgeGadget {N S L : Type} (I : Instance N S) (ε : ℝ) (edgeB incB : N) (c : L → N)
    (edgeItem incItem : S) : Prop where
  c_inj : Function.Injective c
  edge_ne_inc : edgeB ≠ incB
  edge_ne_c : ∀ σ, c σ ≠ edgeB
  inc_ne_c : ∀ σ, c σ ≠ incB
  items_ne : edgeItem ≠ incItem
  val_edge_edge : I.val edgeB edgeItem = 1 + ε
  val_c_edge : ∀ σ, I.val (c σ) edgeItem = 1 / I.M
  val_other_edge : ∀ i, i ≠ edgeB → (∀ σ, i ≠ c σ) → I.val i edgeItem = 0
  val_edge_inc : I.val edgeB incItem = (1 + ε) / I.M
  val_inc_inc : I.val incB incItem = 1
  val_other_inc : ∀ i, i ≠ edgeB → i ≠ incB → I.val i incItem = 0
  val_edge_rest : ∀ j, j ≠ edgeItem → j ≠ incItem → I.val edgeB j = 0
  val_inc_rest : ∀ j, j ≠ incItem → I.val incB j = 0
  reserve_edge : I.reserve edgeItem = 0
  reserve_inc : I.reserve incItem = 0

/-- The second highest entry of a family of multipliers `(m_σ)_{σ ∈ L}` (Lemma 4.3, p. 19): the
largest `min(m_σ, m_{σ'})` over pairs `σ ≠ σ'`. It is `0` when `|L| ≤ 1`. -/
def secondHighest {L : Type} [Fintype L] (m : L → ℝ) : ℝ :=
  (Finset.univ.offDiag).fold max 0 (fun p : L × L => min (m p.1) (m p.2))

end AutobidInapprox


