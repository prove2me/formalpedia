-- Prove2me | Definitions.hex_b9.hex_42.Def_HeckeArtinLFunctions
-- name    : HeckeArtinLFunctions
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-14T21:58:37.876138+00:00
-- url     : https://prove2.me/theorems/b9425e26-1306-503d-851b-9df4897f7c46
-- title:
--   Euler products, finite-order Hecke characters and Artin Euler factors (OpenAI's Hecke and Artin challenge)
-- statement:
--   The definitions of OpenAI's comparator challenge `lean/ComparatorChallenges/HeckeArtin.lean` (openai/math, result family 384), copied unchanged except that `import Mathlib` is narrowed to the Mathlib modules they use (each definition elaborates to the same term). The paper states the corresponding result on p. 1 and does not define Hecke characters or Artin $L$-functions: “**Corollary 1.2.** *In the strip $0 < \Re s < 1$, all zeros of finite-order Hecke $L$-functions and all zeros and poles of Artin $L$-functions over any number field lie on $\Re s = 1/2$.*” Its proof (p. 142) says: “By class field theory a finite-order Hecke character over $k$ is realized by a character of a finite abelian extension $K/k$.” and “Omitting finitely many Euler factors can add zeros only on $\Re s = 0$.”
--
--   **Primes.** `FinitePrime K` is the type of nonzero prime ideals of the ring of integers of `K` (Mathlib's height-one spectrum of the ring of integers).
--
--   **`IsLFunction D S L`.** For Euler denominators `D : FinitePrime K → ℂ → ℂ`, a finite set `S` of primes and `L : ℂ → ℂ`, this says: `L` is in meromorphic normal form on all of $\mathbb{C}$ (`MeromorphicNFOn`); for every `s` with $\Re s > 1$ the family $v \mapsto 1$ (for $v \in S$) or $D_v(s)^{-1}$ (for $v \notin S$) has unconditional product `L s` (`HasProd`); and `L s ≠ 0` for $\Re s > 1$.
--
--   **`RegularOffCriticalLine L`.** For every `s` with $0 < \Re s < 1$ and $\Re s \ne 1/2$, `L` is analytic at `s` and `L s ≠ 0`.
--
--   **Hecke characters.** `Ideles K` is the unit group of the adèle ring of `K`. A `HeckeCharacter K` is a continuous homomorphism from `Ideles K` to $\mathbb{C}^\times$, trivial on the image of $K^\times$, and of finite order (some $n > 0$ with $\chi(x)^n = 1$ for all `x`). `ideleSingle v` includes the multiplicative group of the completion of `K` at `v` into the idèles (the idèle that is the given element at `v` and 1 at every other place, including the infinite places). `IsUnramifiedAt χ v` says `χ` is trivial on the image of the units of the completion with valuation 1. `HasHeckeEulerFactors χ D` requires, for every `v`, that a nonzero element of the completion at `v` of valuation $e^{-1}$ exists, and that for every such element `x` and every `s`, $D_v(s) = 1 - \chi(\mathrm{ideleSingle}_v(x))\,N(v)^{-s}$ if `χ` is unramified at `v` and $D_v(s) = 1$ otherwise.
--
--   **Artin Euler factors.** For a Galois extension `F/K` of number fields, a representation `ρ` of the Galois group of `F/K` on a complex vector space `V` and a prime `w` of `F`, `inertiaInvariants ρ w` is the subspace of vectors fixed by the image of the inertia group of `w`. `HasArtinEulerFactors ρ D` requires that every prime `v` of `K` has a prime `w` of `F` above it, that every `w` has an arithmetic Frobenius element in the Galois group of `F/K`, and that for every `v`, every `w` above `v` and every arithmetic Frobenius element `g` at `w`, the subspace `inertiaInvariants ρ w` is stable under `ρ g` and $D_v(s) = \det(1 - N(v)^{-s}\,\rho(g)|_{\text{inertiaInvariants}\,\rho\,w})$ for all `s`.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf, p. 1, Corollary 1.2 and its proof (finite-order Hecke and Artin L-functions); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/HeckeArtin.lean (result family 384), Apache License 2.0

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RingTheory.Frobenius

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField IsDedekindDomain
open scoped Classical

/-- Nonzero prime ideal of a number field. -/
abbrev FinitePrime (K : Type) [Field K] [NumberField K] :=
  HeightOneSpectrum (𝓞 K)

variable {K : Type} [Field K] [NumberField K]

/-- A meromorphic continuation of the Euler product with denominators `D` and
the factors in `S` omitted. -/
structure IsLFunction (D : FinitePrime K → ℂ → ℂ) (S : Finset (FinitePrime K))
    (L : ℂ → ℂ) : Prop where
  nf : MeromorphicNFOn L Set.univ
  euler (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun v => if v ∈ S then 1 else (D v s)⁻¹) (L s)
  ne (s : ℂ) (hs : 1 < s.re) : L s ≠ 0

/-- No zero or pole in the open strip off the critical line. -/
def RegularOffCriticalLine (L : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → s.re ≠ 1 / 2 → AnalyticAt ℂ L s ∧ L s ≠ 0

/-! ## Hecke -/

/-- The idèle group, units in the adèle ring. -/
abbrev Ideles (K : Type) [Field K] [NumberField K] := (AdeleRing (𝓞 K) K)ˣ

/-- A continuous finite-order character of the idèles, trivial on principal idèles. -/
structure HeckeCharacter (K : Type) [Field K] [NumberField K] where
  character : Ideles K →ₜ* ℂ
  principal (x : Kˣ) : character (Units.map
    (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom x) = 1
  finite_order : ∃ n : ℕ, 0 < n ∧ ∀ x, character x ^ n = 1

/-- Include the multiplicative group of the local field into the idèles. -/
def ideleSingle (v : FinitePrime K) : (v.adicCompletion K)ˣ →* Ideles K :=
  Units.map {
    toFun := fun x =>
      (1, RestrictedProduct.mulSingle (HeightOneSpectrum.adicCompletionIntegers K) v x)
    map_one' := Prod.ext rfl (RestrictedProduct.mulSingle_one _ v)
    map_mul' := fun _ _ => Prod.ext (one_mul _).symm (RestrictedProduct.mulSingle_mul _ v _ _) }

/-- Trivial on the local units. -/
def IsUnramifiedAt (χ : HeckeCharacter K) (v : FinitePrime K) : Prop :=
  ∀ x : (v.adicCompletion K)ˣ, Valued.v x.val = 1 → χ.character (ideleSingle v x) = 1

/-- The Euler denominator at each prime, for every choice of uniformizer. -/
structure HasHeckeEulerFactors (χ : HeckeCharacter K) (D : FinitePrime K → ℂ → ℂ) : Prop where
  exists_uniformizer (v : FinitePrime K) :
    ∃ x : (v.adicCompletion K)ˣ, Valued.v x.val = WithZero.exp (-1 : ℤ)
  formula (v : FinitePrime K) (x : (v.adicCompletion K)ˣ)
    (h : Valued.v x.val = WithZero.exp (-1 : ℤ)) (s : ℂ) :
    D v s = if IsUnramifiedAt χ v then
      1 - χ.character (ideleSingle v x) * (v.asIdeal.absNorm : ℂ) ^ (-s) else 1

/-! ## Artin -/

section

variable {F : Type} [Field F] [NumberField F] [Algebra K F]
variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Invariants of the inertia subgroup. -/
def inertiaInvariants (ρ : Representation ℂ Gal(F/K) V)
    (w : FinitePrime F) : Submodule ℂ V :=
  Representation.invariants (ρ.comp (w.asIdeal.inertia Gal(F/K)).subtype)

variable [IsGalois K F]

/-- Euler denominators on inertia invariants, for every choice of prime and
arithmetic Frobenius. -/
structure HasArtinEulerFactors (ρ : Representation ℂ Gal(F/K) V) (D : FinitePrime K → ℂ → ℂ) :
    Prop where
  exists_prime (v : FinitePrime K) : ∃ w : FinitePrime F, w.asIdeal.LiesOver v.asIdeal
  exists_frobenius (w : FinitePrime F) : ∃ g : Gal(F/K), IsArithFrobAt (𝓞 K) g w.asIdeal
  formula (v : FinitePrime K) (w : FinitePrime F) (hw : w.asIdeal.LiesOver v.asIdeal)
    (g : Gal(F/K)) (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) :
    ∃ h : ∀ x ∈ inertiaInvariants ρ w, ρ g x ∈ inertiaInvariants ρ w, ∀ s : ℂ,
      D v s = LinearMap.det
        (1 - ((v.asIdeal.absNorm : ℂ) ^ (-s)) • (ρ g).restrict h)

end

end OAI.NumberTheory.ExtendedRiemannHypothesis


