-- Prove2me | Definitions.hex_f6.hex_93.Def_RPLib_FX_EtH2C_015
-- name    : RPLib_FX_EtH2C_015
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:09:29.148952+00:00
-- url     : https://prove2.me/theorems/f6939abe-e592-5ff3-82cd-53c5411123fd
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 015
-- statement:
--   File 015 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_Pt`: S4-EtCompact, part 14: cohomology of a separably closed point (O6d / O7 in dimension 0)
--   * `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
--   * `S4.Def_RP_EtH2C_HcLes`: S4-EtH2-C (S, part 1b): the long exact sequence of `H^n_c(X, -)` on sheaf maps
--   * `S4.Def_RP_EtLin_HLc`: S4-EtLin, HLc: `closedH` and the change of ambient, `Λ`-linearly
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_06.hex_a5.Def_RPLib_FX_EtH2C_011
import Definitions.hex_97.hex_98.Def_RPLib_FX_EtH2C_012

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 015

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_Pt`: S4-EtCompact, part 14: cohomology of a separably closed point (O6d / O7 in dimension 0)
* `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
* `S4.Def_RP_EtH2C_HcLes`: S4-EtH2-C (S, part 1b): the long exact sequence of `H^n_c(X, -)` on sheaf maps
* `S4.Def_RP_EtLin_HLc`: S4-EtLin, HLc: `closedH` and the change of ambient, `Λ`-linearly
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_Pt =====
section

/-!
# S4-EtCompact, part 14: cohomology of a separably closed point (O6d / O7 in dimension 0)

For a scheme `X` with a point `x0` such that `Spec κ(x0) ⟶ X` is an isomorphism (`X` "is" `Spec κ(x0)`) and
`Gal(κ(x0)^sep/κ(x0))` trivial (e.g. `κ(x0)` separably closed: `gal_subsingleton`), the unit sheaf `Λ_X` is
projective (`unitSh_projective`, via the S4-EtSheaves Galois description `specField_homEquiv`), hence
**`H^n(X, F) = 0` for `n ≥ 1`** (`H_eq_zero_of_point`, `H_subsingleton_of_point`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

variable {X : Scheme.{u}} (x0 : X) [IsIso (X.fromSpecResidueField x0)] (Λ : Type u) [CommRing Λ]

/-- **Cohomology of a separably closed point vanishes in positive degrees.** -/
theorem H_eq_zero_of_point [Subsingleton (Gal x0)] (F : EtSh Λ X) (n : ℕ) (e : H Λ F (n + 1)) : e = 0 := by
  have := unitSh_projective x0 Λ
  exact Abelian.Ext.eq_zero_of_projective e

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_P1Exc =====
section

/-!
# S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)

General facts:
* `Hmap_zero_injective`: `H^0(X, -)` sends monomorphisms to injections; so `extO` is injective in degree 0.
* `cutUnivIso : cut univ F ≅ F`; `cutRangeIso i F : cut (range i) F ≅ i_* i^* F` for a closed immersion `i`
  (from the EtSheaves cut sequence), hence `hcRangeEquiv : H^n_c(range i, F) ≃+ H^n(Z, i^* F)`.
* The point scheme `Spec κ(y)` of a point `y`: `Spec κ(y) ⟶ Spec κ(y)`'s residue map is an isomorphism and
  `κ(pt) ≅ κ(y)`; for `κ(y)` algebraically closed, `H^(n+1)(Spec κ(y), -) = 0` (`H_ptOf_eq_zero`), so
  `H^(n+1)_c({y}, F) = 0` for every closed point `y` with algebraically closed residue field (`hc_closedPt_eq_zero`).

On `P^1_K` (`K` algebraically closed), with `S = univ` and `O = A^1 = D₊(X₀)` (`S \ O = {∞}`), the excision sequence
gives: `extO : H^m_c(A^1 ⊆ P^1, F) → H^m(P^1, cut univ F)` is bijective for `m ≥ 2`, surjective for `m = 1` and
injective for `m = 0` (`P1.extO_bijective`, `P1.extO_one_surjective`, `extO_zero_injective`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

section General

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

section Closed

variable {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- `H^n_c(range i, F) ≃+ H^n(Z, i^* F)` for a closed immersion `i`. -/
def hcRangeEquiv (F : EtSh Λ X) (n : ℕ) : HcSet Λ (Set.range i) F n ≃+ H Λ ((pull i Λ).obj F) n :=
  (Hiso Λ (cutRangeIso i F) n).trans (closedH Λ i _ n)

end Closed

end General

section Point

end Point

section P1

end P1

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtH2C_HcLes =====
section

/-!
# S4-EtH2-C (S, part 1b): the long exact sequence of `H^n_c(X, -)` on sheaf maps

For `S` short exact: `hcMapU_exact₂` (`H^n_c(S.X₁) → H^n_c(S.X₂) → H^n_c(S.X₃)` is exact) and
`hcMapU_surjective` (`H^n_c(S.X₂) → H^n_c(S.X₃)` is onto when `H^{n+1}_c(S.X₁) = 0`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA

universe u

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

/-- **Exactness in the middle.** -/
theorem hcMapU_exact₂ {S : ShortComplex (EtSh Λ X)} (hS : S.ShortExact) (n : ℕ)
    (y : c.Hc Λ Set.univ S.X₂ n) (hy : hcMapU Λ c S.g n y = 0) :
    ∃ x : c.Hc Λ Set.univ S.X₁ n, hcMapU Λ c S.f n x = y :=
  Ext.covariant_sequence_exact₂ _ (cutSC_shortExact c hS) y hy

/-- **Right exactness**: `H^n_c(S.X₂) → H^n_c(S.X₃)` is onto when `H^{n+1}_c(S.X₁) = 0`. -/
theorem hcMapU_surjective {S : ShortComplex (EtSh Λ X)} (hS : S.ShortExact) (n : ℕ)
    (h : ∀ e : c.Hc Λ Set.univ S.X₁ (n + 1), e = 0) : Function.Surjective (hcMapU Λ c S.g n) := fun z =>
  Ext.covariant_sequence_exact₃ _ (cutSC_shortExact c hS) z rfl (h _)

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtLin_HLc =====
section

/-!
# S4-EtLin, HLc: `closedH` and the change of ambient, `Λ`-linearly

`closedHL` (`H^n(X, i_* G) ≃ₗ[Λ] H^n(Z, G)`), **`closedHcWVL`** (change of ambient through `pushCutWVIso`, then
`closedHL`); underlying maps S4-EtCompact's `closedH`, `closedHcWV` (`rfl`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLin

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable (Λ : Type u) [CommRing Λ]

section Cut

variable {X : Scheme.{u}}

/-- `closedH`, `Λ`-linearly: `H^n(X, i_* G) ≃ₗ[Λ] H^n(Z, G)` for a closed immersion `i`. -/
def closedHL {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (G : EtSh Λ Z) (n : ℕ) :
    H Λ ((push i Λ).obj G) n ≃ₗ[Λ] H Λ G n :=
  (closedH Λ i G n).toLinearEquiv (closedH_smul Λ i G n)

end Cut

end RamanujanPetersson.EtLin

end

end


