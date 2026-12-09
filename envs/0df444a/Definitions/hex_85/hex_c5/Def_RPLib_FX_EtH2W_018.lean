-- Prove2me | Definitions.hex_85.hex_c5.Def_RPLib_FX_EtH2W_018
-- name    : RPLib_FX_EtH2W_018
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T07:33:09.435627+00:00
-- url     : https://prove2.me/theorems/85c5d617-3c6d-5d62-bc1a-babc70524dda
-- title:
--   H^2_c vanishing on the affine line for sheaves wild at infinity, library file 018
-- statement:
--   File 018 of the library for the vanishing of $H^2_c$ on the affine line under wild ramification at infinity: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_Gm`: S4-EtCompact: the overlap of the two charts of `P^1` is `G_m` (O8c, file M3)
--   * `S4.Def_RP_EtCompact_P1Sky`: S4-EtCompact, E1b (O7b): `H¹` of point-supported sheaves on a union of two affines; `P¹`
--   * `S4.Def_RP_EtCompact_BdSeq`: S4-EtCompact, E6a (O9c-1): the boundary sequence `0 → j_! G → j_* G → Q → 0`
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^2_c(\mathbb{A}^1_k, G) = 0$ for a lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$, when the generic stalk of $G$ has no nonzero vector fixed by the absolute wild inertia at $\infty$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), specialization maps and Galois actions on stalks, the absolute wild inertia subgroup at a closed point, and the local vanishing at $\infty$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*` and `RPLib_FX_EtArtinVan_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves) and Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, Sommes trigonométriques; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 1 (breaks and Swan conductors)

import Mathlib
import Definitions.hex_c3.hex_ed.Def_RPLib_FX_EtH2W_016

/-!
# H^2_c on the affine line under wild ramification at infinity, library file 018

Declarations of the formalization of H^2_c(A^1_k, G) = 0 for lisse étale sheaves G of Λ-modules on the
affine line over an algebraically closed field k algebraic over a finite field (l^m Λ = 0, l invertible
in k) whose generic stalk has no nonzero vector fixed by the absolute wild inertia at infinity: compact
supports through the chart of P^1, specialization and Galois action on stalks, the absolute wild inertia
subgroup, and the local vanishing at infinity, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_* and RPLib_FX_EtArtinVan_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_Gm`: S4-EtCompact: the overlap of the two charts of `P^1` is `G_m` (O8c, file M3)
* `S4.Def_RP_EtCompact_P1Sky`: S4-EtCompact, E1b (O7b): `H¹` of point-supported sheaves on a union of two affines; `P¹`
* `S4.Def_RP_EtCompact_BdSeq`: S4-EtCompact, E6a (O9c-1): the boundary sequence `0 → j_! G → j_* G → Q → 0`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_Gm =====
section

/-!
# S4-EtCompact: the overlap of the two charts of `P^1` is `G_m` (O8c, file M3)

* `LX k = k[X]_X`: a domain, a principal ideal ring; `Algebra (LX k) k(X)` with `IsScalarTower` and
  `IsFractionRing`; **`LX.unit_eq`**: every unit of `k[X]_X` is `c X^m` in `k(X)`.
* `chartGm k : Spec k[X]_X ⟶ P^1_k` (open immersion), **`P1.opensRange_chartGm`**: its range is the overlap
  `range chartA1 ⊓ range chartA1'`.
* **`P1.h2EquivGm`**: `H^2(P^1, Λ) ≃ H^1(G_m, Λ)` when `H^1(A^1, Λ) = H^2(A^1, Λ) = 0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace Polynomial

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

section LX

end LX

section Chart

variable (k : Type u) [Field k]

/-- **The overlap of the two charts of `P^1` is `G_m`.** -/
theorem P1.opensRange_chartGm :
    (chartGm k).opensRange = (chartA1 k).opensRange ⊓ (chartA1' k).opensRange := by
  have e : (chartGm k).opensRange =
      (Spec.map (CommRingCat.ofHom (algebraMap k[X] (LX k))) ≫ chartA1 k).opensRange := rfl
  rw [e, Scheme.Hom.opensRange_comp, ← Scheme.Hom.image_preimage_eq_opensRange_inf,
    chartA1_preimage_range']
  congr 1
  exact Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of k[X]) X

end Chart

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_P1Sky =====
section

/-!
# S4-EtCompact, E1b (O7b): `H¹` of point-supported sheaves on a union of two affines; `P¹`

* **`sections_surj_cover`**: for a short exact `0 → X₁ → X₂ → X₃ → 0` with `X₁` supported on closed points (Galois-trivial
  there), global sections of `X₂ → X₃` are surjective on `Y = U ∪ V` with `U`, `V`, `U ∩ V` affine;
* **`H1_eq_zero_of_cover`**: then `H¹(Y, X₁) = 0` (Cartan's argument with `0 → F → god F → Q → 0`);
* `P1.isLocallyNoetherian`; **`P1.H1_closed`**: `H¹(P¹, Z) = 0` when `Z` has zero stalk at the generic point.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TopologicalSpace
open RamanujanPetersson.EtSheaves

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe u

end RamanujanPetersson.EtCompact.Cech

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtCompact Polynomial

variable (k : Type) [Field k]

/-- **`H¹(P¹, Z) = 0`** when `Z` has zero stalk at the generic point. -/
theorem P1.H1_closed [IsAlgClosed k] {Λ : Type} [CommRing Λ] (Z : EtSh Λ (P1 k))
    (hη : IsZero (Cech.Mx Z (P1.genPt k))) (e : H Λ Z 1) : e = 0 := by
  refine Cech.H1_eq_zero_of_cover Z (fun y hy => ?_) (P1.gal_closed k) (chartA1 k).opensRange
    (chartA1' k).opensRange (P1.cover k) (isAffineOpen_opensRange _) (isAffineOpen_opensRange _) ?_ e
  · have : y = P1.genPt k := by
      by_contra h
      exact hy (P1.isClosed_of_ne_genPt k y h)
    rw [this]
    exact hη
  · rw [← P1.opensRange_chartGm]
    exact isAffineOpen_opensRange _

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtCompact_BdSeq =====
section

/-!
# S4-EtCompact, E6a (O9c-1): the boundary sequence `0 → j_! G → j_* G → Q → 0`

For an open immersion `j : U ⟶ X` and `G` on `U`:
* `cnt j G : j_! j^* j_* G ⟶ j_* G` (the counit; mono), `bdQ j G` its cokernel, **`bd_shortExact`**;
* `lshIso j G : j_! G ≅ j_! j^* j_* G`; the long exact sequence maps `cmp` (`H^n(j_! G) → H^n(j_* G)`) and
  `toQ`; elementwise exactness **`bd_exact₂`**, `toQ_cmp`, **`cmp_exact`**.

The boundary map `bdδ` and the other exactness statements are in `Def_RP_EtCompact_BdLes`, the injectivity and
surjectivity of `cmp` and `H^0(X, j_* G) ≃ H^0(U, G)` in `Def_RP_EtCompact_BdCmp`, the `P¹` part in
`Def_RP_EtCompact_BdP1`. (Split for compile time: every declaration mentioning `H` costs the kernel ≥ 2 s.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.BdSeq

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

/-- The map `H^n(X, j_* G) → H^n(X, Q)`. -/
abbrev toQ (G : EtSh Λ U) (n : ℕ) : H Λ ((push j Λ).obj G) n →+ H Λ (bdQ j G) n := Hmap Λ (bdSC j G).g n

/-- **Exactness at `H^n(X, j_* G)`** (elementwise): `toQ y = 0 → y ∈ range f`. -/
theorem bd_exact₂ (G : EtSh Λ U) (n : ℕ) (y : H Λ ((push j Λ).obj G) n) (hy : toQ j G n y = 0) :
    ∃ x : H Λ (bdSC j G).X₁ n, Hmap Λ (bdSC j G).f n x = y :=
  Abelian.Ext.covariant_sequence_exact₂ _ (bd_shortExact j G) y hy

end RamanujanPetersson.EtCompact.BdSeq

end

end


