-- Prove2me | Definitions.hex_f2.hex_1e.Def_RPLib_FX_EtArtinVan_027
-- name    : RPLib_FX_EtArtinVan_027
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T06:59:43.982102+00:00
-- url     : https://prove2.me/theorems/f21e94e1-521b-5ff2-a347-b4478c3bedb3
-- title:
--   Artin vanishing for lisse étale sheaves on the affine line, library file 027
-- statement:
--   File 027 of the library for Artin vanishing of lisse étale sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArtinVan_DedA`: S4-EtArtinVan, DED-GLS (a): `H²(Spec B, Λ) = 0` for a Dedekind curve ring over `k = k̄`
--   * `S4.Def_RP_EtArtinVan_A1Ex`: S4-EtArtinVan, O3-LISSE (c): right exactness of `H²` on `A¹_k`
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^n(\mathbb{A}^1_k, G) = 0$ for $n \ge 2$ and $G$ a lisse étale sheaf of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`; $H^n = \operatorname{Ext}^n(\Lambda_X, G)$), $k$ an algebraic closure of a finite field and $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$: Galois covers and the sheaves $F_V$ attached to representations, cohomology of finite étale pushforwards, $H^2(\operatorname{Spec} B, \Lambda) = 0$ for Dedekind $B$ with $\ell$-divisible class group, and the $\ell$-divisibility of the class group of the integral closure of $k[X]$ in a finite separable extension of $k(X)$. It builds on the curve and Jacobian libraries (`RPLib_F2_*`, `RPLib_FX_GOSC_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, Arcata (cohomology of curves); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_c6.hex_c7.Def_RPLib_FX_EtArtinVan_026

/-!
# Artin vanishing for lisse étale sheaves on the affine line, library file 027

Declarations of the formalization of H^n(A^1_k, G) = 0 (n >= 2) for lisse étale sheaves G of Λ-modules
on the affine line over an algebraic closure k of a finite field (l^m Λ = 0, l invertible in k): Galois
covers and induced sheaves F_V, finite étale pushforward, H^2 of Dedekind schemes with l-divisible class
group, and the l-divisibility of class groups of integral closures of k[X], re-hosted declaration by
declaration from the library modules below, on top of the curve and Jacobian libraries RPLib_F2_* and
RPLib_FX_GOSC_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArtinVan_DedA`: S4-EtArtinVan, DED-GLS (a): `H²(Spec B, Λ) = 0` for a Dedekind curve ring over `k = k̄`
* `S4.Def_RP_EtArtinVan_A1Ex`: S4-EtArtinVan, O3-LISSE (c): right exactness of `H²` on `A¹_k`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArtinVan_DedA =====
section

/-!
# S4-EtArtinVan, DED-GLS (a): `H²(Spec B, Λ) = 0` for a Dedekind curve ring over `k = k̄`

`k` algebraically closed, `B` a Dedekind domain over `k` whose fraction field `L` is algebraic over `k(T)`,
`ℓ ≠ char k` prime, `ℓ^m = 0` in `Λ`.

* `pow_root`: `ℓ`-divisible groups are `ℓ^m`-divisible;
* `H_genPt_eq_zero_of_alg`: `H^(n+2)` of the generic point of `Spec B` vanishes (Tsen);
* **`H_two_eq_zero_of_alg`** (DED-GLS): if `ClassGroup B` is `ℓ`-divisible, `H²(Spec B, Λ) = 0`
  (`H_two_eq_zero_of_kumUnif` with `kumUnif_of_classGroup`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Ded

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.Tsen

variable (k : Type) [Field k] [IsAlgClosed k]

/-- **DED-GLS**: `H²(Spec B, Λ) = 0` for a Dedekind `B` over `k = k̄` with fraction field algebraic over `k(T)` and
`ℓ`-divisible class group, `ℓ ≠ char k`, `ℓ^m = 0` in `Λ`. -/
theorem H_two_eq_zero_of_alg (B : Type) [CommRing B] [IsDedekindDomain B] [Algebra k B]
    (L : Type) [Field L] [Algebra B L] [IsFractionRing B L] [Algebra (RatFunc k) L]
    [Algebra.IsAlgebraic (RatFunc k) L] {Λ : Type} [CommRing Λ] (l : ℕ) [Fact l.Prime]
    (hl : (l : k) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0) (hdiv : ∀ c : ClassGroup B, ∃ c', c' ^ l = c)
    (e : H Λ (unitSh Λ (Spec (CommRingCat.of B))) 2) : e = 0 := by
  have : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  have hlm : ((l ^ m : ℕ) : k) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero _ hl
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_ne k hlm
  have hdA : IsUnit ((l ^ m : ℕ) : B) := by
    rw [← map_natCast (algebraMap k B)]
    exact (isUnit_iff_ne_zero.2 hlm).map _
  exact H_two_eq_zero_of_kumUnif B (fun M e => H_genPt_eq_zero_of_alg k B L l hl m hΛ 0 M e) hdA
    (kumUnif_of_classGroup (pow_root hdiv m)) (hζ.map_of_injective (algebraMap k B).injective) hΛ e

end RamanujanPetersson.EtArtinVan.Ded

end

end

-- ===== S4.Def_RP_EtArtinVan_A1Ex =====
section

/-!
# S4-EtArtinVan, O3-LISSE (c): right exactness of `H²` on `A¹_k`

* `H_eq_zero_of_epi`: `H^n(X, G) = 0` for an epi `P ⟶ G` with `H^n(X, P) = 0` and `H^(n+1)(X, ker) = 0`;
* **`A1.H_add_three_eq_zero_all`**: `H^(n+3)(A¹_k, F) = 0` for every sheaf `F` (`k = k̄`, `ℓ ≠ char k`, `ℓ^m Λ = 0`);
* **`A1.H_two_eq_zero_of_epi`**: an epi `P ⟶ G` on `A¹_k` with `H²(A¹_k, P) = 0` gives `H²(A¹_k, G) = 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.CurveHn

universe u

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0)
  (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include hl hΛ

/-- **Right exactness of `H²` on `A¹_k`**: an epi `P ⟶ G` with `H²(A¹_k, P) = 0` gives `H²(A¹_k, G) = 0`. -/
theorem A1.H_two_eq_zero_of_epi {P G : EtSh Λ (Spec (CommRingCat.of k[X]))} (f : P ⟶ G) [Epi f]
    (hP : ∀ e : H Λ P 2, e = 0) (e : H Λ G 2) : e = 0 :=
  H_eq_zero_of_epi f 2 hP (fun e' => A1.H_add_three_eq_zero_all k l hl m hΛ (kernel f) 0 e') e

end RamanujanPetersson.EtArtinVan.Lisse

end

end


