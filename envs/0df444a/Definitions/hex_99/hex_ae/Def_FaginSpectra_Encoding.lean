-- Prove2me | Definitions.hex_99.hex_ae.Def_FaginSpectra_Encoding
-- name    : FaginSpectra_Encoding
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:36.158747+00:00
-- url     : https://prove2.me/theorems/99ae2656-ec79-588d-bb71-b0d688dcf036
-- title:
--   Relational similarity types $\{P_1,\dots,P_r\}$, the encoding $e(\mathfrak A)$ and $E(\mathrm A)$
-- statement:
--   `relType r deg graph` is the finite similarity type of Section 4: predicate symbols $P_1,\dots,P_r$ in the order of `Fin r`, $P_i$ of degree $m_i\ge1$, those marked by `graph` graph predicate symbols of degree 2; $r=0$ is $S=\varnothing$. For a structure $\mathfrak A$ with universe $\{1,\dots,n\}$, $b_i$ is the word of length $n^{m_i}$ whose $k$th digit is 1 iff $S_i$ holds of the $k$th member of $\{1,\dots,n\}^{m_i}$ in lexicographic order, and $e(\mathfrak A)=a\#b_1\#\cdots\#b_r$ with $a$ the binary representation of $n$ ($e(\mathfrak A)=a$ when $r=0$). $E(\mathrm A)=\{e(\mathfrak A):|\mathfrak A|=\{1,\dots,n\}\text{ for some }n\in\mathbb Z^+,\ \mathfrak A\in\mathrm A\}$, a language over $\{0,1,\#\}$.
--
--   **Formalization Note** The universe $\{1,\dots,n\}$ is represented by `Fin n` ($i$ stands for $i+1$), so the lexicographic order of tuples is unchanged.
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, Encoding e(𝔄) and E(A) (Section 4, PDF 11-12), pp. 52-53 (PDF 11-12)

import Definitions.hex_85.hex_88.Def_FaginSpectra_Logic
import Definitions.hex_4b.hex_0c.Def_FaginSpectra_Binary

set_option autoImplicit false

/-!
# Relational similarity types, the encoding `e(𝔄)` and `E(A)` (Fagin 1974, pp. 52–53)

PDF 11–12. Section 4 fixes a finite similarity type `S` containing only predicate symbols
`P₁, …, P_r` in a fixed order, `P_i` of degree `m_i ≥ 1`, and the alphabet `Σ = {0, 1, #}`.

* `relType r deg graph` is that similarity type: the symbol `P_i` (`i : Fin r`, in the order of
  `Fin r`) has degree `deg i ≥ 1`; `graph i` marks `P_i` as a graph predicate symbol (degree 2).
  `r = 0` is the empty similarity type `S = ∅`.
* For `𝔄` with universe `{1, …, n}`, `b_i ∈ {0,1}^{n^{m_i}}` has `k`th digit `1` iff `S_i` holds
  of the `k`th member of `{1, …, n}^{m_i}` in lexicographic order, and
  `e(𝔄) = a # b₁ # ⋯ # b_r` with `a` the binary representation of `n` (`e(𝔄) = a` when `r = 0`).
* `E(A) = {e(𝔄) : |𝔄| = {1, …, n} for some n ∈ ℤ⁺ and 𝔄 ∈ A}`.

Encoding: the universe `{1, …, n}` is represented by `Fin n` (the element `i : Fin n` stands for
the integer `i + 1`); lexicographic order on `Fin n`-tuples is the order of `{1, …, n}`-tuples.
-/

namespace FaginSpectra

open FirstOrder FirstOrder.Language Structure

/-- The language with predicate symbols `P_i` (`i : Fin r`) of degree `deg i`, no function
symbols. -/
def relLang (r : ℕ) (deg : Fin r → ℕ) : FirstOrder.Language.{0, 0} :=
  ⟨fun _ => Empty, fun n => {i : Fin r // deg i = n}⟩

/-- The predicate symbol `P_i` of `relLang`. -/
def relSym {r : ℕ} {deg : Fin r → ℕ} (i : Fin r) : (relLang r deg).Relations (deg i) := ⟨i, rfl⟩

/-- The finite similarity type `S = {P₁, …, P_r}` of Section 4 (p. 52): predicate symbols only,
`P_i` of degree `deg i ≥ 1`, those with `graph i` graph predicate symbols (of degree 2). -/
def relType (r : ℕ) (deg : Fin r → ℕ) (hdeg : ∀ i, 1 ≤ deg i) (graph : Fin r → Prop)
    (hgraph : ∀ i, graph i → deg i = 2) : SimType where
  L := relLang r deg
  finite_functions := Finite.of_injective
    (fun x => x.2.elim : (Σ n, (relLang r deg).Functions n) → Unit) (fun a => a.2.elim)
  finite_relations := Finite.of_surjective (fun i : Fin r => (⟨deg i, i, rfl⟩ :
      Σ n, (relLang r deg).Relations n)) (by rintro ⟨n, i, rfl⟩; exact ⟨i, rfl⟩)
  no_nullary_relations := ⟨fun x => by have := hdeg x.1; have := x.2; omega⟩
  isGraphSym := fun R => graph R.1

/-- All tuples `{1, …, n}^m` (as `Fin m → Fin n`) in lexicographic order. -/
def tuplesLex (n : ℕ) : (m : ℕ) → List (Fin m → Fin n)
  | 0 => [Fin.elim0]
  | m + 1 => (List.finRange n).flatMap fun c => (tuplesLex n m).map (Fin.cons c)

open Classical in
/-- The encoding `e(𝔄) = a # b₁ # ⋯ # b_r ∈ {0, 1, #}*` (pp. 52–53) of a structure for `relLang`
on the universe `Fin n` (standing for `{1, …, n}`). -/
noncomputable def encode {r : ℕ} {deg : Fin r → ℕ} (n : ℕ+) (inst : (relLang r deg).Structure (Fin n)) :
    List Sym3 :=
  binRep3 n ++ (List.finRange r).flatMap fun i =>
    Sym3.hash :: (tuplesLex n (deg i)).map fun c =>
      if @RelMap (relLang r deg) (Fin n) inst (deg i) (relSym i) c then Sym3.one else Sym3.zero

/-- The finite `S`-structure with universe `Fin n` (`{1, …, n}`) and interpretation `inst`. -/
def finStrOf {S : SimType} (n : ℕ+) (inst : S.L.Structure (Fin n))
    (hg : @IsGraphInterp S.L S.isGraphSym (Fin n) inst) : FinStr S :=
  @FinStr.mk S (Fin n) inst _ ⟨⟨0, n.pos⟩⟩ hg

/-- `E(A) = {e(𝔄) : |𝔄| = {1, …, n} for some n ∈ ℤ⁺ and 𝔄 ∈ A}` (p. 53). -/
noncomputable def EncSet {r : ℕ} {deg : Fin r → ℕ} {hdeg : ∀ i, 1 ≤ deg i} {graph : Fin r → Prop}
    {hgraph : ∀ i, graph i → deg i = 2} (A : Set (FinStr (relType r deg hdeg graph hgraph))) :
    Set (List Sym3) :=
  {w | ∃ (n : ℕ+) (inst : (relLang r deg).Structure (Fin n))
      (hg : @IsGraphInterp (relType r deg hdeg graph hgraph).L
        (relType r deg hdeg graph hgraph).isGraphSym (Fin n) inst),
      finStrOf (S := relType r deg hdeg graph hgraph) n inst hg ∈ A ∧ w = encode n inst}

end FaginSpectra


