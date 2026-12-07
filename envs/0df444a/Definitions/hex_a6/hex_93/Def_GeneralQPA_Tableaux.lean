-- Prove2me | Definitions.hex_a6.hex_93.Def_GeneralQPA_Tableaux
-- name    : GeneralQPA_Tableaux
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:48.745858+00:00
-- url     : https://prove2.me/theorems/a693bf4d-5b70-51d6-9854-72e32d035858
-- title:
--   Gelfand–Tsetlin patterns, Schur polynomials, Weyl and Schur–Weyl distributions, RSK
-- statement:
--   Weyl (semistandard) tableaux $\{w\}\vdash[\varsigma]$ with entries in $\{1,\dots,d\}$ are encoded by their Gelfand–Tsetlin patterns $w_{i,b}$ ($1\le i\le b\le d$, the number of entries $\le b$ in row $i$), with top level $[\varsigma]$ and interlacing levels. The module defines:
--
--   1. the occupation numbers $\#_c(\{w\})=\sum_iw_{i,c}-\sum_iw_{i,c-1}$ and $\#_{c,\ell}(\{w\})=w_{\ell,c}-w_{\ell,c-1}$;
--   2. the Schur polynomial $s_{[\varsigma]}(q)=\sum_{\{w\}}\prod_cq_c^{\#_c}$ and the Weyl average $\langle F\rangle_{W(q,[\varsigma])}=s_{[\varsigma]}^{-1}\sum_{\{w\}}F(\{w\})\prod_cq_c^{\#_c}$ (Eq. (S58));
--   3. the Specht dimension $g_{[\varsigma]}$ (the published `spechtDim`), the Schur–Weyl distribution $\mathrm{SW}(p,n)([\varsigma])=g_{[\varsigma]}s_{[\varsigma]}(p)$ and its averages and event probabilities (Eqs. (23)–(24));
--   4. the RSK shape $\mathrm{sh}_{\mathrm{RSK}}(w)$ of a word by row insertion, and averages over i.i.d. words.
--
--   These are the probability laws in which all sector-wise and overall utilities are expressed.
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Eqs. (22)–(24) (p. 8), Eqs. (S57)–(S58) (PDF 27), Eq. (S97) (PDF 35), Definition S5.8 (PDF 58), Lemma S2.4 (PDF 26)

import Mathlib
import Definitions.hex_44.hex_fc.Def_MixedCloning_Optimal_Schur
import Definitions.hex_e6.hex_4f.Def_GeneralQPA_Diagrams

/-!
# Gelfand–Tsetlin patterns, Schur polynomials, Weyl and Schur–Weyl distributions, RSK

Li, Theil, Harrow, Chuang, arXiv:2605.21570v2: Eqs. (22)–(24) (p. 8), Eqs. (S15), (S57)–(S58)
(PDF 22–27), Eq. (S97) (PDF 35), Definition S5.8 (PDF 58), Lemma S2.4 (PDF 26).

**Weyl tableaux as GT patterns.** A Weyl (semistandard) tableau `{w} ⊢ [ς]` with entries in
`{1, …, d}` is encoded by its Gelfand–Tsetlin pattern `w_{i,b}` (`1 ≤ i ≤ b ≤ d`): `w_{i,b}` is the
number of entries `≤ b` in row `i`; the top level is `[ς]` and the levels interlace,
`w_{i,b+1} ≥ w_{i,b} ≥ w_{i+1,b+1}` (Eqs. (S61), (S85), (S97)). In Lean the pattern is a function
`w : Fin d → Fin d → ℤ`, `w i b` the entry in row `i` of level `b` (0-based: paper `w_{i+1,b+1}`),
with `w i b = 0` for `b < i`. The number of symbols `c` is `#_c = Σ_i w_{i,c} − Σ_i w_{i,c−1}`
(Eq. (S97)), and the number of symbols `c` in row `ℓ` is `#_{c,ℓ} = w_{ℓ,c} − w_{ℓ,c−1}`
(Definition S5.8). Weyl tableaux of mixed diagrams (negative rows) are GT patterns too; the Weyl
distribution is used only for ordinary diagrams, where all `#_c ≥ 0`.
-/

noncomputable section

namespace GeneralQPA

open scoped BigOperators
open Finset

attribute [local instance] Classical.propDecidable

/-- The Mathlib Young diagram of a row vector (rows with nonpositive length are empty; for an
ordinary diagram `ς ⊢_d n` these are exactly its cells, row `i` having `ς_i` cells). Cells are
`(row, column)` with the cell `(r, c)` present iff `c < ς_{i'}` for every row `i' ≤ r`. -/
def toYoungDiagram {d : ℕ} (ς : YD d) : YoungDiagram where
  cells := ((Finset.range d) ×ˢ (Finset.range ((Finset.univ : Finset (Fin d)).sup
      fun i => (ς i).toNat))).filter fun x => ∀ i : Fin d, i.val ≤ x.1 → ((x.2 : ℕ) : ℤ) < ς i
  isLowerSet := by
    intro a b hab hb
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hb ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hb
    have hab1 : b.1 ≤ a.1 := hab.1
    have hab2 : b.2 ≤ a.2 := hab.2
    refine ⟨⟨by omega, by omega⟩, fun i hi => ?_⟩
    have := h3 i (le_trans hi hab1)
    have : ((b.2 : ℕ) : ℤ) ≤ ((a.2 : ℕ) : ℤ) := by exact_mod_cast hab2
    omega

/-- `w` is a Gelfand–Tsetlin pattern with top level `[ς]` (Weyl tableau `{w} ⊢ [ς]`). -/
def IsGTPattern {d : ℕ} (ς : YD d) (w : Fin d → Fin d → ℤ) : Prop :=
  (∀ i b : Fin d, b < i → w i b = 0) ∧
  (∀ i b : Fin d, b.val + 1 = d → w i b = ς i) ∧
  (∀ i b : Fin d, ∀ h : b.val + 1 < d, ∀ hib : i.val ≤ b.val,
    w i b ≤ w i (nextRow b h) ∧ w (nextRow i (by omega)) (nextRow b h) ≤ w i b)

/-- The GT entry `w_{i+1,b+1}` addressed by natural numbers (`0` outside the range). -/
def gtEntry {d : ℕ} (w : Fin d → Fin d → ℤ) (i b : ℕ) : ℤ :=
  if h : i < d ∧ b < d then w ⟨i, h.1⟩ ⟨b, h.2⟩ else 0

/-- The finite set of GT patterns of `[ς]` (all entries lie between `−Σ|ς_i|` and `Σ|ς_i|`). -/
def gtPatterns {d : ℕ} (ς : YD d) : Finset (Fin d → Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d => Fintype.piFinset fun _ : Fin d =>
    Finset.Icc (-(∑ i, |ς i|)) (∑ i, |ς i|)).filter (IsGTPattern ς)

/-- `#_c({w})`, the number of entries equal to the symbol `c` (Eq. (S97)). -/
def weightCount {d : ℕ} (w : Fin d → Fin d → ℤ) (c : Fin d) : ℤ :=
  (∑ i, w i c) - if h : 0 < c.val then ∑ i, w i ⟨c.val - 1, by omega⟩ else 0

/-- `#_{c,ℓ}({w})`, the number of entries equal to the symbol `c` in row `ℓ`
(Definition S5.8): `w_{ℓ,c} − w_{ℓ,c−1}`. -/
def symRowCount {d : ℕ} (w : Fin d → Fin d → ℤ) (c ℓ : Fin d) : ℤ :=
  w ℓ c - if h : 0 < c.val then w ℓ ⟨c.val - 1, by omega⟩ else 0

/-- The weight `Π_c q_c^{#_c({w})}` of a tableau. -/
def weightMonomial {d : ℕ} (q : Fin d → ℝ) (w : Fin d → Fin d → ℤ) : ℝ :=
  ∏ c, q c ^ weightCount w c

/-- The Schur polynomial `s_{[ς]}(q) = Σ_{{w} ⊢ [ς]} Π_c q_c^{#_c({w})}`. -/
def schurPoly {d : ℕ} (ς : YD d) (q : Fin d → ℝ) : ℝ :=
  ∑ w ∈ gtPatterns ς, weightMonomial q w

/-- Eq. (S58): the Weyl average `⟨F⟩_{W(q,[ς])} = (1/s_{[ς]}) Σ_{{w} ⊢ [ς]} F({w}) Π_c q_c^{#_c}`
(`0` if `s_{[ς]}(q) = 0`, as in Definition S5.9). -/
def weylAvg {d : ℕ} (ς : YD d) (q : Fin d → ℝ) (F : (Fin d → Fin d → ℤ) → ℝ) : ℝ :=
  (∑ w ∈ gtPatterns ς, F w * weightMonomial q w) / schurPoly ς q

/-- `g_{[ς]}`, the dimension of the Specht module `V_{[ς]}` (number of standard Young tableaux;
the published `MixedCloning.Optimal.spechtDim`). -/
def spechtDimOf {d : ℕ} (ς : YD d) : ℕ := MixedCloning.Optimal.spechtDim (toYoungDiagram ς)

/-- Eqs. (23)–(24): the Schur–Weyl probability `SW(p,n)([ς]) = g_{[ς]} s_{[ς]}(p)`. -/
def swProb {d : ℕ} (p : Fin d → ℝ) (ς : YD d) : ℝ := (spechtDimOf ς : ℝ) * schurPoly ς p

/-- `⟨F([ς])⟩_{SW(p,n)} = Σ_{[ς] ⊢_d n} g_{[ς]} s_{[ς]}(p) F([ς])` (Eq. (24)). -/
def swAvg {d : ℕ} (p : Fin d → ℝ) (n : ℕ) (F : YD d → ℝ) : ℝ :=
  ∑ ς ∈ partitionsOf d n, swProb p ς * F ς

/-- `Pr_{SW(p,n)}[E]`. -/
def swPr {d : ℕ} (p : Fin d → ℝ) (n : ℕ) (E : YD d → Prop) : ℝ :=
  swAvg p n fun ς => if E ς then 1 else 0

/-! ### RSK on i.i.d. words (Lemma S2.4) -/

/-- Row insertion of `x` into a weakly increasing row: `x` bumps the leftmost entry strictly
larger than it (returned), or is appended. -/
def rowInsert (x : ℕ) : List ℕ → List ℕ × Option ℕ
  | [] => ([x], none)
  | y :: ys => if x < y then (x :: ys, some y) else ((y :: (rowInsert x ys).1), (rowInsert x ys).2)

/-- RSK row insertion of `x` into a tableau given as its list of rows. -/
def rskInsert : List (List ℕ) → ℕ → List (List ℕ)
  | [], x => [[x]]
  | row :: rows, x =>
    match rowInsert x row with
    | (r, none) => r :: rows
    | (r, some y) => r :: rskInsert rows y

/-- The RSK insertion tableau of a word. -/
def rskTableau (w : List ℕ) : List (List ℕ) := w.foldl rskInsert []

/-- `shRSK(w)`, the RSK shape of a word `w ∈ [d]^n`, as a row vector (row lengths). -/
def shRSK {d n : ℕ} (w : Fin n → Fin d) : YD d := fun i =>
  (((rskTableau (List.ofFn fun t => (w t).val)).getD i.val []).length : ℤ)

/-- The i.i.d. law of a word: `Pr[w] = Π_t p_{w_t}`. -/
def wordProb {d n : ℕ} (p : Fin d → ℝ) (w : Fin n → Fin d) : ℝ := ∏ t, p (w t)

/-- Expectation over i.i.d. words. -/
def wordAvg {d n : ℕ} (p : Fin d → ℝ) (F : (Fin n → Fin d) → ℝ) : ℝ :=
  ∑ w : Fin n → Fin d, wordProb p w * F w

end GeneralQPA


