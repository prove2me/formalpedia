-- Prove2me | Definitions.hex_78.hex_c8.Def_CityLWEForms
-- name    : CityLWEForms
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-07T22:29:33.883747+00:00
-- url     : https://prove2.me/theorems/78c8626e-7770-5ff5-a786-6cf2d0053c46
-- title:
--   Equivalent forms of LWE: distributions, advantages and fixed reductions (definitions)
-- statement:
--   The model shared by every statement of the mission.
--
--   **Probability and distributions.** `prob E` is the probability of the event $E$ under the uniform distribution on a finite type ($0$ if the type is empty). A distribution `Dist α` on $\alpha$ is a function `draw` of uniform coins from a nonempty finite type $\Omega$; `Dist.unif` is the uniform distribution and `χ.pow n` is $n$ independent draws of $\chi$.
--
--   **Advantage.** For samplers $X_0,X_1$ with finite coins and a distinguisher $D$ with finite uniform coins $C$,
--   $$\mathrm{adv}(X_0,X_1,D)=\bigl|\Pr[D(c,X_0(\omega_0))=1]-\Pr[D(c,X_1(\omega_1))=1]\bigr|.$$
--   Distinguishers are arbitrary functions; there is no efficiency notion.
--
--   **Decision LWE.** An instance (`Inst q n m`) is a pair $(A,b)\in\mathbb Z_q^{m\times n}\times\mathbb Z_q^m$. `advLWE σ χ D` is the advantage of $D$ between $(A,As+e)$, with $A$ uniform, $s\leftarrow\sigma$, $e\leftarrow\chi^m$ (`lweReal`), and a uniform pair $(A,u)$.
--
--   **Fixed reductions.** Each maps a distinguisher to a distinguisher: `rerandRed` (run $D$ on $(A,b+As')$ for a fresh uniform $s'$ taken from the coins); `dropRed` (run $D$ on the first $m$ of $m+m'$ samples); `nfRed` (split $n+m$ samples into $(A_1,b_1)$, the first $n$, and $(A_2,b_2)$; if $\det A_1$ is a unit run $D$ on $(\bar A,b_2+\bar Ab_1)$ with $\bar A=-A_2A_1^{-1}$, otherwise output $0$); `hybRed σ χ j` (the $j$-th hybrid for $k$ secrets: right-hand sides $l<j$ uniform, the $j$-th the challenge, those with $l>j$ fresh LWE samples under the challenge matrix). `pInv q n` is the probability that a uniform $n\times n$ matrix over $\mathbb Z_q$ has unit determinant.
--
--   **Many secrets.** `advMLWE σ χ D`: $(A,(As_j+e_j)_{j<k})$ with independent $s_j\leftarrow\sigma$, $e_j\leftarrow\chi^m$, against uniform $(A,(u_j)_{j<k})$.
--
--   **Rounding.** `rnd p x` $=\lfloor \mathrm{val}(x)/(q/p)\rfloor\in\mathbb Z_p$, where $\mathrm{val}(x)\in[0,q)$; `advLWR σ p D` is the advantage between $(A,\lfloor As\rfloor_p)$ and $(A,\lfloor u\rfloor_p)$ for uniform $(A,u)$. `roundRed p D` rounds an LWE challenge and runs $D$. `border p B x` holds if $\lfloor x+d\rfloor_p\ne\lfloor x\rfloor_p$ for some $d\in\mathbb Z_q$ whose centred representative (`ZMod.valMinAbs`) has absolute value at most $B$; `borderRed p B` is the coin-free test accepting $(A,b)$ iff some coordinate of $b$ is a border point.
--
--   **Modulus switching.** `mswitch q p c` is $\lfloor pc/q\rfloor$ or $\lfloor pc/q\rfloor+1$, whichever has the parity of the integer $c$.
--
--   These definitions fix every reduction before any distribution or adversary is chosen, so each theorem of the mission is a concrete advantage (in)equality.
-- source:
--   O. Regev, On lattices, learning with errors, random linear codes, and cryptography, STOC 2005, https://doi.org/10.1145/1060590.1060603; B. Applebaum, D. Cash, C. Peikert, A. Sahai, Fast cryptographic primitives and circular-secure encryption based on hard learning problems, CRYPTO 2009, https://doi.org/10.1007/978-3-642-03356-8_35; C. Peikert, V. Vaikuntanathan, B. Waters, A framework for efficient and composable oblivious transfer, CRYPTO 2008, https://eprint.iacr.org/2007/348; A. Banerjee, C. Peikert, A. Rosen, Pseudorandom functions and lattices, EUROCRYPT 2012, https://eprint.iacr.org/2011/401; Z. Brakerski, C. Gentry, V. Vaikuntanathan, (Leveled) fully homomorphic encryption without bootstrapping, ITCS 2012, https://eprint.iacr.org/2011/277 (cited by content; internal numbering not checked)

import Mathlib

/-!
# Equivalent forms of LWE: secret re-randomisation, normal form, many secrets, rounding

Parameters: modulus `q` (`[NeZero q]`), secret dimension `n`, number of samples `m`.
An LWE instance is a pair `(A, b)` with `A ∈ Z_q^{m×n}` and `b ∈ Z_q^m` (`Inst q n m`).

* `prob`: probability of an event under the uniform distribution on a finite type.
* `Dist α`: a distribution on `α`, given as a function of uniform coins from a nonempty
  finite type. `Dist.unif` is the uniform distribution and `χ.pow n` is `n` independent draws.
* `adv X₀ X₁ D`: the distinguishing advantage of a distinguisher `D` with finite coins `C`
  between the samplers `X₀` and `X₁`.
* `advLWE σ χ D`: decision LWE with secret distribution `σ` and error distribution `χ`:
  `(A, A s + e)` against uniform `(A, u)`.
* Fixed black-box reductions (each maps a distinguisher to a distinguisher):
  `rerandRed` (secret re-randomisation), `dropRed` (ignore extra samples), `nfRed` (normal
  form, cf. ACPS09), `hybRed` (many secrets), `roundRed` and `borderRed` (learning with
  rounding, cf. BPR12).
* `advMLWE` (k secrets sharing one matrix), `advLWR` (learning with rounding, modulus `p`).
* `mswitch`: the BGV modulus-switching map on integers.

Distinguishers are arbitrary functions; there is no efficiency notion. Every security
statement is a concrete advantage (in)equality against a fixed, explicitly defined reduction.
-/

namespace CityLWEForms

open Matrix

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-- A distribution on `α`: the image of the uniform distribution on a nonempty finite coin
type `Ω` under `draw`. -/
structure Dist (α : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  draw : Ω → α

attribute [instance] Dist.fintypeΩ Dist.nonemptyΩ

/-- The uniform distribution on a nonempty finite type. -/
def Dist.unif (α : Type) [Fintype α] [Nonempty α] : Dist α := ⟨α, id⟩

/-- `n` independent draws. -/
def Dist.pow {α : Type} (χ : Dist α) (n : ℕ) : Dist (Fin n → α) :=
  ⟨Fin n → χ.Ω, fun ω i => χ.draw (ω i)⟩

/-- Distinguishing advantage of `D` (with uniform coins `C`) between the samplers `X₀`
(coins `Ω₀`) and `X₁` (coins `Ω₁`). -/
noncomputable def adv {Ω₀ Ω₁ α C : Type} [Fintype Ω₀] [Fintype Ω₁] [Fintype C]
    (X₀ : Ω₀ → α) (X₁ : Ω₁ → α) (D : C → α → Bool) : ℝ :=
  |prob (fun x : C × Ω₀ => D x.1 (X₀ x.2) = true) -
    prob (fun x : C × Ω₁ => D x.1 (X₁ x.2) = true)|

variable {q n m : ℕ} [NeZero q]

/-! ## Decision LWE -/

/-- LWE instances `(A, b)` with `m` samples in dimension `n`. -/
abbrev Inst (q n m : ℕ) := Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q)

/-- The LWE sampler: `(A, A s + e)` with `A` uniform, `s ← σ`, `e ← χ^m`. -/
def lweReal (σ : Dist (Fin n → ZMod q)) (χ : Dist (ZMod q)) (m : ℕ) :
    Matrix (Fin m) (Fin n) (ZMod q) × σ.Ω × (Fin m → χ.Ω) → Inst q n m :=
  fun x => (x.1, x.1 *ᵥ σ.draw x.2.1 + fun i => χ.draw (x.2.2 i))

/-- Decision-LWE advantage with secret distribution `σ` and error distribution `χ`:
`(A, A s + e)` against a uniform pair `(A, u)`. -/
noncomputable def advLWE {C : Type} [Fintype C] (σ : Dist (Fin n → ZMod q)) (χ : Dist (ZMod q))
    (D : C → Inst q n m → Bool) : ℝ :=
  adv (lweReal σ χ m) (id : Inst q n m → Inst q n m) D

/-! ## Fixed reductions between forms of LWE -/

/-- Secret re-randomisation: add `A s'` for a fresh uniform `s'` (part of the coins). -/
def rerandRed {C : Type} (D : C → Inst q n m → Bool) :
    C × (Fin n → ZMod q) → Inst q n m → Bool :=
  fun c x => D c.1 (x.1, x.2 + x.1 *ᵥ c.2)

/-- Ignore the last `m'` samples. -/
def dropRed {C : Type} (m' : ℕ) (D : C → Inst q n m → Bool) : C → Inst q n (m + m') → Bool :=
  fun c x => D c (x.1.submatrix (Fin.castAdd m') id, fun i => x.2 (Fin.castAdd m' i))

/-- Normal-form reduction (cf. ACPS09). Split `n + m` samples as `(A₁, b₁)` (first `n`)
and `(A₂, b₂)` (last `m`). If `A₁` is invertible, run `D` on `(Ā, b₂ + Ā b₁)` with
`Ā = -A₂ A₁⁻¹`; otherwise output `false`. Invertible means that `det A₁` is a unit of `Z_q`. -/
noncomputable def nfRed {C : Type} (D : C → Inst q n m → Bool) :
    C → Inst q n (n + m) → Bool := fun c x => by
  classical
  exact
    let A₁ : Matrix (Fin n) (Fin n) (ZMod q) := x.1.submatrix (Fin.castAdd m) id
    let A₂ : Matrix (Fin m) (Fin n) (ZMod q) := x.1.submatrix (Fin.natAdd n) id
    let A' : Matrix (Fin m) (Fin n) (ZMod q) := -(A₂ * A₁⁻¹)
    if IsUnit A₁.det then
      D c (A', (fun i => x.2 (Fin.natAdd n i)) + A' *ᵥ (fun i => x.2 (Fin.castAdd m i)))
    else false

/-- Probability that a uniform `n × n` matrix over `Z_q` is invertible. -/
noncomputable def pInv (q n : ℕ) [NeZero q] : ℝ :=
  prob (fun A : Matrix (Fin n) (Fin n) (ZMod q) => IsUnit A.det)

/-! ## Many secrets -/

/-- Instances with `k` right-hand sides sharing the matrix `A`. -/
abbrev MInst (q n m k : ℕ) := Matrix (Fin m) (Fin n) (ZMod q) × (Fin k → Fin m → ZMod q)

/-- `(A, (A sⱼ + eⱼ)_{j<k})` with independent `sⱼ ← σ`, `eⱼ ← χ^m`. -/
def mlweReal (σ : Dist (Fin n → ZMod q)) (χ : Dist (ZMod q)) (m k : ℕ) :
    Matrix (Fin m) (Fin n) (ZMod q) × (Fin k → σ.Ω) × (Fin k → Fin m → χ.Ω) → MInst q n m k :=
  fun x => (x.1, fun j => x.1 *ᵥ σ.draw (x.2.1 j) + fun i => χ.draw (x.2.2 j i))

/-- Advantage for `k` secrets: `(A, (A sⱼ + eⱼ)ⱼ)` against uniform `(A, (uⱼ)ⱼ)`. -/
noncomputable def advMLWE {C : Type} [Fintype C] {k : ℕ} (σ : Dist (Fin n → ZMod q))
    (χ : Dist (ZMod q)) (D : C → MInst q n m k → Bool) : ℝ :=
  adv (mlweReal σ χ m k) (id : MInst q n m k → MInst q n m k) D

/-- The `j`-th hybrid reduction: right-hand sides `l < j` are uniform, the `j`-th is the
challenge `b`, and those with `l > j` are fresh LWE samples `A s_l + e_l` (all from coins). -/
def hybRed {C : Type} {k : ℕ} (σ : Dist (Fin n → ZMod q)) (χ : Dist (ZMod q)) (j : ℕ)
    (D : C → MInst q n m k → Bool) :
    C × (Fin k → σ.Ω) × (Fin k → Fin m → χ.Ω) × (Fin k → Fin m → ZMod q) →
      Inst q n m → Bool :=
  fun c x => D c.1 (x.1, fun l =>
    if l.val < j then c.2.2.2 l
    else if l.val = j then x.2
    else x.1 *ᵥ σ.draw (c.2.1 l) + fun i => χ.draw (c.2.2.1 l i))

/-! ## Learning with rounding -/

/-- Rounding `Z_q → Z_p` for `p ∣ q`: `x ↦ ⌊x / (q/p)⌋`. -/
def rnd (p : ℕ) (x : ZMod q) : ZMod p := ((x.val / (q / p) : ℕ) : ZMod p)

/-- LWR instances. -/
abbrev LInst (q p n m : ℕ) := Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod p)

/-- Coordinatewise rounding of the right-hand side. -/
def rndInst (p : ℕ) (x : Inst q n m) : LInst q p n m := (x.1, fun i => rnd p (x.2 i))

/-- The LWR sampler `(A, ⌊A s⌋_p)`. -/
def lwrReal (σ : Dist (Fin n → ZMod q)) (p m : ℕ) :
    Matrix (Fin m) (Fin n) (ZMod q) × σ.Ω → LInst q p n m :=
  fun x => rndInst p (x.1, x.1 *ᵥ σ.draw x.2)

/-- LWR advantage: `(A, ⌊A s⌋_p)` against `(A, ⌊u⌋_p)` with `u` uniform over `Z_q^m`
(for `p ∣ q` the latter is uniform over `Z_p^m`, see `round_uniform`). -/
noncomputable def advLWR {C : Type} [Fintype C] (σ : Dist (Fin n → ZMod q)) (p : ℕ)
    (D : C → LInst q p n m → Bool) : ℝ :=
  adv (lwrReal σ p m) (rndInst p : Inst q n m → LInst q p n m) D

/-- Round the LWE challenge and run the LWR distinguisher. -/
def roundRed {C : Type} (p : ℕ) (D : C → LInst q p n m → Bool) : C → Inst q n m → Bool :=
  fun c x => D c (rndInst p x)

/-- `x` is within `B` of a rounding boundary: some shift of absolute value at most `B`
changes its rounding. -/
def border (p B : ℕ) (x : ZMod q) : Prop :=
  ∃ d : ZMod q, d.valMinAbs.natAbs ≤ B ∧ rnd p (x + d) ≠ rnd p x

/-- The border test: accept iff some coordinate of `b` is within `B` of a rounding boundary. -/
noncomputable def borderRed (p B : ℕ) : Unit → Inst q n m → Bool := fun _ x => by
  classical
  exact decide (∃ i, border p B (x.2 i))

/-! ## Modulus switching -/

/-- BGV modulus switching of one coefficient from `q` to `p`: an integer within `1` of
`(p/q) · c` with the same parity as `c`. -/
def mswitch (q p : ℕ) (c : ℤ) : ℤ :=
  if ((p : ℤ) * c / (q : ℤ)) % 2 = c % 2 then (p : ℤ) * c / (q : ℤ) else (p : ℤ) * c / (q : ℤ) + 1

end CityLWEForms


