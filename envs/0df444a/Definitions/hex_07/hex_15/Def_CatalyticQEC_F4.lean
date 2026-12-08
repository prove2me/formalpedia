-- Prove2me | Definitions.hex_07.hex_15.Def_CatalyticQEC_F4
-- name    : CatalyticQEC_F4
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:52:49.432603+00:00
-- url     : https://prove2.me/theorems/07156c98-c2bb-572c-926d-5886b56bdb2e
-- title:
--   The field F₄, ω, the trace, γ : F₄ → (Z₂)², wt₄, the Hermitian product, quaternary codes correcting an error set
-- statement:
--   - `F4` $=\mathbb F_4=\{0,1,\omega,\bar\omega\}$ (`GaloisField 2 2`); `omega` $=\omega$, a root of $x^2+x+1$, so $\bar\omega=\omega^2=\omega+1$ (multiplication table, p. 18).
--   - `trZ a` $=\mathrm{Tr}\,a=a+a^2\in\{0,1\}$ ($\mathrm{Tr}\,0=\mathrm{Tr}\,1=0$, $\mathrm{Tr}\,\omega=\mathrm{Tr}\,\bar\omega=1$, p. 18).
--   - `gamma a` $=\gamma(a)=(\mathrm{Tr}(\omega a)|\mathrm{Tr}(\bar\omega a))$, i.e. $\gamma(0)=00$, $\gamma(\bar\omega)=01$, $\gamma(1)=11$, $\gamma(\omega)=10$ (table on p. 17, read from the page image); `gammaVec` coordinatewise on $(\mathbb F_4)^n$ (p. 18).
--   - `wt4 a`: the number of nonzero coordinates; `herm a b` $=\langle a,b\rangle=\sum_ia_i^\dagger b_i$, $a^\dagger=a^2$ (p. 18).
--   - `ClassCorrects Cq S`: the $\mathbb F_4$-linear code corrects $S$: distinct elements of $S$ never differ by a codeword (p. 21).
--   - `IsMinDist4 Cq d`: the code has minimum distance exactly $d$ (every nonzero codeword has weight $\ge d$, some has weight $d$).
-- source:
--   arXiv:quant-ph/0608027v2, Sec. 3 (pp. 17-18), Sec. 5.1 (p. 21)

import Mathlib
import Definitions.hex_63.hex_02.Def_CatalyticQEC_Symplectic

/-!
# The quaternary field `F₄`, the map `γ`, Hermitian products and quaternary codes

Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2,
Sec. 3 (pp. 17-18), Sec. 5.1 (p. 21).

`F₄ = {0, 1, ω, ω̄}` is the field with four elements (`GaloisField 2 2`); `ω` is a root of
`x² + x + 1` and `ω̄ = ω² = ω + 1` (multiplication table, p. 18). The conjugate is `a† = a²`, the trace
`Tr a = a + a²` (`Tr 0 = Tr 1 = 0`, `Tr ω = Tr ω̄ = 1`, p. 18). The map `γ : F₄ → (Z₂)²` of p. 17,
`0 ↦ 00`, `ω̄ ↦ 01`, `1 ↦ 11`, `ω ↦ 10` (pairs `(z|x)`), is `γ(a) = (Tr(ω a) | Tr(ω̄ a))`.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace CatalyticQEC

/-- The quaternary field `F₄` (p. 17). -/
abbrev F4 := GaloisField 2 2

noncomputable instance : Fintype F4 := Fintype.ofFinite F4

noncomputable instance : DecidableEq F4 := Classical.decEq F4

/-- `ω ∈ F₄`, a root of `x² + x + 1` (so `ω² = ω̄ = ω + 1`, p. 18). -/
def omega : F4 := if h : ∃ a : F4, a ^ 2 + a + 1 = 0 then h.choose else 0

/-- The trace `Tr a = a + a² ∈ {0, 1}` (p. 18), as an element of `Z₂`. -/
def trZ (a : F4) : ZMod 2 := if a + a ^ 2 = 0 then 0 else 1

/-- The isomorphism `γ : F₄ → (Z₂)²` of p. 17: `γ(0) = (0|0)`, `γ(ω̄) = (0|1)`, `γ(1) = (1|1)`,
`γ(ω) = (1|0)`, i.e. `γ(a) = (Tr(ω a) | Tr(ω̄ a))`. -/
def gamma (a : F4) : ZMod 2 × ZMod 2 := (trZ (omega * a), trZ (omega ^ 2 * a))

/-- `γ : (F₄)ⁿ → (Z₂)^{2n}` coordinatewise, `γ(a) = (z|x)` with `(z_i|x_i) = γ(a_i)` (p. 18). -/
def gammaVec {n : ℕ} (a : Fin n → F4) : SympVec (Fin n) :=
  (fun i => (gamma (a i)).1, fun i => (gamma (a i)).2)

/-- The quaternary weight `wt₄(a)`, the number of nonzero coordinates (p. 18). -/
def wt4 {n : ℕ} (a : Fin n → F4) : ℕ := (Finset.univ.filter (fun i => a i ≠ 0)).card

/-- The Hermitian inner product `⟨a, b⟩ = Σ_i a_i† b_i`, `a† = a²` (p. 18). -/
def herm {n : ℕ} (a b : Fin n → F4) : F4 := ∑ i, a i ^ 2 * b i

/-- An `F₄`-linear code corrects the error set `S ⊆ (F₄)ⁿ` (p. 21): distinct errors never differ by a
codeword (equivalently, a decoder maps `x + c ↦ x` for every codeword `x` and every `c ∈ S`). -/
def ClassCorrects {n : ℕ} (Cq : Submodule F4 (Fin n → F4)) (S : Set (Fin n → F4)) : Prop :=
  ∀ c ∈ S, ∀ c' ∈ S, c - c' ∈ Cq → c = c'

/-- `Cq` has minimum distance exactly `d` (an `[n, k, d]₄` code, p. 18): every nonzero codeword has
weight `≥ d` and some nonzero codeword has weight `d`. -/
def IsMinDist4 {n : ℕ} (Cq : Submodule F4 (Fin n → F4)) (d : ℕ) : Prop :=
  (∀ a ∈ Cq, a ≠ 0 → d ≤ wt4 a) ∧ ∃ a ∈ Cq, a ≠ 0 ∧ wt4 a = d

end CatalyticQEC


