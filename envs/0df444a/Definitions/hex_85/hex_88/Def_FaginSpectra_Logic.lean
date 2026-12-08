-- Prove2me | Definitions.hex_85.hex_88.Def_FaginSpectra_Logic
-- name    : FaginSpectra_Logic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:47.300121+00:00
-- url     : https://prove2.me/theorems/85882a27-1ba5-53d7-a473-c512b90be0f4
-- title:
--   Finite similarity types and structures, expansions, $\mathrm{Mod}_\omega\exists T\sigma$, $S$-spectra, spectra, closure under complement, categorical sentences
-- statement:
--   A finite similarity type is a first-order language with finitely many function symbols (constants are 0-ary) and finitely many predicate symbols, each of degree $\ge1$, some binary ones designated graph predicate symbols. A finite $S$-structure has a nonempty finite universe and interprets every symbol, graph symbols by irreflexive symmetric relations; equality is standard. For disjoint $S,T$ and a first-order $S\cup T$-sentence $\sigma$, $\mathrm{Mod}_\omega\exists T\sigma$ is the class of finite $S$-structures with an expansion to $S\cup T$ (same universe, same interpretation of $S$) satisfying $\sigma$. $A\subseteq\mathrm{Fin}(S)$ is an $S$-spectrum if $A=\mathrm{Mod}_\omega\exists T\sigma$ for some $T$ and $\sigma$; a class closed under isomorphism is `IsoClosed`. The spectrum of a $T$-sentence $\sigma$ is the set of $n\in\mathbb Z^+$ such that $\sigma$ has an $n$-element model; a spectrum is a set of positive integers of this form. `GenSpecClosedCompl`: for every $S$, the complement in $\mathrm{Fin}(S)$ of every $S$-spectrum is an $S$-spectrum; `SpecClosedCompl`: the complement in $\mathbb Z^+$ of every spectrum is a spectrum. A sentence is categorical if it has at most one model up to isomorphism of each finite cardinality. `qType` is $\{Q\}$ with $Q$ an ordinary binary predicate symbol, `graphType` is one graph predicate symbol.
--
--   **Formalization Note** Universes are types in `Type`; $S\cup T$ is Mathlib's sum language (so $S$ and $T$ are disjoint); the spectrum is evaluated on the universe `Fin n`. Mathlib's first-order logic has the paper's connectives and standard equality.
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, S-spectrum, generalized spectrum, spectrum (Section 2, PDF 7-8), pp. 47-49, 60 (PDF 6-8, 19)

import Mathlib

set_option autoImplicit false

/-!
# Finite structures, S-spectra, spectra, BIN and categorical sentences (Fagin 1974, Section 2)

R. Fagin, *Generalized first-order spectra and polynomial-time recognizable sets*,
Complexity of Computation (ed. R. Karp), SIAM-AMS Proc. 7 (1974), pp. 47–49 (PDF 6–8),
p. 60 (PDF 19: categorical sentences); the similarity types `{Q}` (pp. 63–64, PDF 22–23) and
"one graph predicate symbol" (p. 59, PDF 18).

Conventions.
* A finite similarity type is a first-order language (Mathlib `FirstOrder.Language`) with finitely
  many function symbols (degree ≥ 0; constants are 0-ary) and finitely many predicate symbols, all
  of degree ≥ 1, together with the set of its *graph predicate symbols* (binary symbols that every
  structure must interpret by an irreflexive symmetric relation).
* A finite `S`-structure has a nonempty finite universe (a type in `Type`).  Equality is always
  standard (Mathlib's semantics).
* The union `S ∪ T` of disjoint types is `S.L.sum T.L`; an expansion of `𝔅` to `S ∪ T` is an
  `T`-structure on the same universe, combined with `𝔅`'s `S`-structure by `sumStructure`.
* A spectrum is identified with a set of positive integers (`Set ℕ+`); `spectrumOf T σ` is the set
  of cardinalities of finite models of `σ` (computed on the universe `Fin n`, a stand-in for
  `{1, …, n}`; satisfaction is invariant under isomorphism).
-/

namespace FaginSpectra

open FirstOrder FirstOrder.Language Structure

/-- A finite similarity type (p. 47): a language with finitely many function symbols and finitely
many predicate symbols, every predicate symbol of degree `≥ 1`, and a designated set of binary
*graph predicate symbols*. -/
structure SimType where
  /-- the symbols -/
  L : FirstOrder.Language.{0, 0}
  /-- finitely many function (and constant) symbols -/
  finite_functions : Finite (Σ n, L.Functions n)
  /-- finitely many predicate symbols -/
  finite_relations : Finite (Σ n, L.Relations n)
  /-- every predicate symbol has a positive degree -/
  no_nullary_relations : IsEmpty (L.Relations 0)
  /-- the graph predicate symbols among the binary predicate symbols -/
  isGraphSym : L.Relations 2 → Prop

/-- Every graph predicate symbol is interpreted by a graph (irreflexive and symmetric). -/
def IsGraphInterp (L : FirstOrder.Language.{0, 0}) (G : L.Relations 2 → Prop) (M : Type) [L.Structure M] :
    Prop :=
  ∀ R : L.Relations 2, G R →
    (∀ x : M, ¬ RelMap R ![x, x]) ∧ ∀ x y : M, RelMap R ![x, y] → RelMap R ![y, x]

/-- A finite `S`-structure (p. 47): a nonempty finite universe with an interpretation of every
symbol of `S`, graph predicate symbols interpreted by graphs.  `Fin(S)` is the type `FinStr S`. -/
structure FinStr (S : SimType) where
  /-- the universe `|𝔄|` -/
  carrier : Type
  [str : S.L.Structure carrier]
  [finite : Finite carrier]
  [nonempty : Nonempty carrier]
  /-- graph predicate symbols are interpreted by graphs -/
  graph : IsGraphInterp S.L S.isGraphSym carrier

attribute [instance] FinStr.str FinStr.finite FinStr.nonempty

/-- A class `A ⊆ Fin(S)` is closed under isomorphism. -/
def IsoClosed {S : SimType} (A : Set (FinStr S)) : Prop :=
  ∀ 𝔄 𝔅 : FinStr S, Nonempty (S.L.Equiv 𝔄.carrier 𝔅.carrier) → 𝔄 ∈ A → 𝔅 ∈ A

/-- Some expansion of the `S`-structure on `M` to `S ∪ T` (an interpretation of the new symbols
`T` on the same universe, graph symbols of `T` interpreted by graphs) is a model of the
`S ∪ T`-sentence `σ`; i.e. `M ⊨ ∃T σ`. -/
def ExistsExpansion (S T : SimType) (σ : (S.L.sum T.L).Sentence) (M : Type) [S.L.Structure M] :
    Prop :=
  ∃ inst : T.L.Structure M, @IsGraphInterp T.L T.isGraphSym M inst ∧
    @Sentence.Realize (S.L.sum T.L) M (@sumStructure S.L T.L M _ inst) σ

/-- `Mod_ω ∃Tσ` (p. 48): the class of finite `S`-structures with an expansion to `S ∪ T` that
satisfies the first-order `S ∪ T`-sentence `σ`. -/
def ModExists (S T : SimType) (σ : (S.L.sum T.L).Sentence) : Set (FinStr S) :=
  {𝔅 | ExistsExpansion S T σ 𝔅.carrier}

/-- `A ⊆ Fin(S)` is an `S`-spectrum (pp. 48–49): `A = Mod_ω ∃Tσ` for some finite similarity
type `T` disjoint from `S` (here: the second summand of `S.L.sum T.L`) and some first-order
`S ∪ T`-sentence `σ`. -/
def IsSSpectrum {S : SimType} (A : Set (FinStr S)) : Prop :=
  ∃ (T : SimType) (σ : (S.L.sum T.L).Sentence), A = ModExists S T σ

/-- The class of generalized spectra is closed under complement (complements in `Fin(S)`, for
every finite similarity type `S`). -/
def GenSpecClosedCompl : Prop :=
  ∀ (S : SimType) (A : Set (FinStr S)), IsSSpectrum A → IsSSpectrum Aᶜ

/-- The spectrum of a first-order `T`-sentence `σ` (p. 49): the set of positive integers `n` such
that `σ` has a model with `n` elements (graph symbols interpreted by graphs). -/
def spectrumOf (T : SimType) (σ : T.L.Sentence) : Set ℕ+ :=
  {n | ∃ inst : T.L.Structure (Fin n), @IsGraphInterp T.L T.isGraphSym (Fin n) inst ∧
    @Sentence.Realize T.L (Fin n) inst σ}

/-- A set of positive integers is a spectrum (an `∅`-spectrum, p. 49). -/
def IsSpectrum (X : Set ℕ+) : Prop :=
  ∃ (T : SimType) (σ : T.L.Sentence), X = spectrumOf T σ

/-- The class of spectra is closed under complement (complements in `ℤ⁺`). -/
def SpecClosedCompl : Prop :=
  ∀ X : Set ℕ+, IsSpectrum X → IsSpectrum Xᶜ

/-- A first-order sentence is categorical (p. 60) if it has at most one model (up to
isomorphism) of each finite cardinality. -/
def IsCategorical (T : SimType) (σ : T.L.Sentence) : Prop :=
  ∀ 𝔄 𝔅 : FinStr T, Nat.card 𝔄.carrier = Nat.card 𝔅.carrier →
    𝔄.carrier ⊨ σ → 𝔅.carrier ⊨ σ → Nonempty (T.L.Equiv 𝔄.carrier 𝔅.carrier)

/-- The one binary predicate symbol. -/
inductive BinSym : ℕ → Type
  | Q : BinSym 2

/-- The language with one binary predicate symbol and no function symbols. -/
def binLang : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, BinSym⟩

instance : IsEmpty (Σ n, binLang.Functions n) := ⟨fun x => x.2.elim⟩

theorem binLang_relations_finite : Finite (Σ n, binLang.Relations n) :=
  Finite.of_injective (fun _ => ()) (by
    rintro ⟨_, a⟩ ⟨_, b⟩ _
    cases a; cases b; rfl)

theorem binLang_no_nullary : IsEmpty (binLang.Relations 0) := ⟨fun x => nomatch x⟩

/-- The similarity type `{Q}` with `Q` an ordinary binary predicate symbol (Theorems 18, 19). -/
def qType : SimType where
  L := binLang
  finite_functions := inferInstance
  finite_relations := binLang_relations_finite
  no_nullary_relations := binLang_no_nullary
  isGraphSym := fun _ => False

/-- The similarity type consisting of one graph predicate symbol (the definition of BIN). -/
def graphType : SimType where
  L := binLang
  finite_functions := inferInstance
  finite_relations := binLang_relations_finite
  no_nullary_relations := binLang_no_nullary
  isGraphSym := fun _ => True

/-- The symbol `Q` of `{Q}` (or the graph symbol of `graphType`). -/
def Qsym : binLang.Relations 2 := BinSym.Q

end FaginSpectra


