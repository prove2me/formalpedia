-- Prove2me | Definitions.hex_ad.hex_4e.Def_RPLib_FX_EtPBCC3_014
-- name    : RPLib_FX_EtPBCC3_014
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-27T08:15:01.473098+00:00
-- url     : https://prove2.me/theorems/ad4e492f-4f4e-4e50-b435-f79aebd58d51
-- title:
--   Compactly supported étale cohomology of affine space with Tate twists, library file 014
-- statement:
--   File 014 of the library for compactly supported étale cohomology of affine space with Tate twists: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtLin_ExtL`: S4-EtLin, ExtL: `Λ`-linear versions of the basic `Ext` / `H` maps
--   * `S4.Def_RP_EtPBC_C2_EFree`: S4-EtPBC-C2, part 12: `e_of_freeStalk` (row ADAPT)
--   * `S4.Def_RP_EtLin_HLc`: S4-EtLin, HLc: `closedH` and the change of ambient, `Λ`-linearly
--
--   **Formalization note.** One file of a library formalizing the étale cohomology with compact supports of affine space over an algebraically closed field $K$ with Tate-twisted coefficients: for $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $\Lambda(k)$ the constant sheaf $(\Lambda \otimes \mu_{\ell^m})^{\otimes k}$, $H^q_c(\mathbb{A}^{n+1}_K, \Lambda(k)) = 0$ for $q \ne 2n+2$ and $H^{2n+2}_c(\mathbb{A}^{n+1}_K, \Lambda(n+1)) \cong \Lambda$ $\Lambda$-linearly, via $R^q \mathrm{pr}_!$ of the relative affine line and induction on the dimension. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres) and Exposé XVIII, 2.9 (P. Deligne, morphisme trace), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_a2.hex_31.Def_RPLib_FX_EtPBCC3_046

/-!
# Compactly supported étale cohomology of affine space with Tate twists, library file 014

Declarations of the formalization of compactly supported étale cohomology of affine space over an
algebraically closed field with Tate-twisted coefficients: H^q_c(A^(n+1), Λ(k)) = 0 for q ≠ 2n+2 and
H^(2n+2)_c(A^(n+1), Λ(n+1)) ≃ Λ, Λ-linearly, re-hosted declaration by declaration from the library
modules below, on top of the proper base change libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB,
RPLib_FX_EtPBCC1 and RPLib_FX_EtPBCC2. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtLin_ExtL`: S4-EtLin, ExtL: `Λ`-linear versions of the basic `Ext` / `H` maps
* `S4.Def_RP_EtPBC_C2_EFree`: S4-EtPBC-C2, part 12: `e_of_freeStalk` (row ADAPT)
* `S4.Def_RP_EtLin_HLc`: S4-EtLin, HLc: `closedH` and the change of ambient, `Λ`-linearly
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtLin_ExtL =====
section

/-!
# S4-EtLin, ExtL: `Λ`-linear versions of the basic `Ext` / `H` maps

Generic (any `Λ`-linear abelian category, `HasExt` implicit): `extIsoLeftL`, `extIsoRightL`, `extAdjMap_smul`,
`extAdjEquivL` (for `L ⊣ R` with `R` linear). Étale: `HmapL`, `HisoL`. Each `…L` has `…L_apply` (`rfl`) to the
additive original.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLin

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe w v u v' u'

section Gen

end Gen

section Adj

end Adj

section Et

variable (Λ : Type u) [CommRing Λ] {X : AlgebraicGeometry.Scheme.{u}}

theorem HisoL_apply {F G : EtSh Λ X} (e : F ≅ G) (n : ℕ) (x : H Λ F n) : HisoL Λ e n x = Hiso Λ e n x :=
  rfl

end Et

end RamanujanPetersson.EtLin

end

end

-- ===== S4.Def_RP_EtPBC_C2_EFree =====
section

/-!
# S4-EtPBC-C2, part 12: `e_of_freeStalk` (row ADAPT)

For a geometric point `s` of `B` and an étale sheaf `K` on `B` whose stalk `K_s` is free of rank `r + 1`,
`s^*K ≅ Λ^{r+1}` on `Spec Ω` (**`e_of_freeStalk`**), so `S4-EtPBC-B`'s `proj_stalk` applies
(**`proj_stalk_free`**). No lisse hypothesis: on `Spec Ω` (`Ω` separably closed) the stalk functor at the
unique point is fully faithful (**`ffSpec`**, from `specField_homEquiv` with trivial Galois group), and the
stalk of `s^*K` there is `K_s` (**`stalkPullIso`**: `pullStalkIso` and the point isomorphism induced by the
isomorphism `Spec Ω̄ ≅ Spec Ω` of the geometric point at `⊥`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC.C2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC

universe u

variable (Λ : Type u) [CommRing Λ]

section Spec

variable (Ω : Type u) [Field Ω] [IsSepClosed Ω]

/-- The geometric point at `⊥ ∈ Spec Ω` is an isomorphism `Spec Ω̄ ≅ Spec Ω`. -/
instance isIso_geomPtAt_specPt : IsIso (geomPtAt (specPt Ω)).pt := by
  have h1 := isIso_algSep ((Spec (CommRingCat.of Ω)).residueField (specPt Ω))
  have h : (geomPtAt (specPt Ω)).pt = Spec.map (CommRingCat.ofHom (algebraMap
      ((Spec (CommRingCat.of Ω)).residueField (specPt Ω))
      (SeparableClosure ((Spec (CommRingCat.of Ω)).residueField (specPt Ω))))) ≫
      (Spec (CommRingCat.of Ω)).fromSpecResidueField (specPt Ω) := rfl
  rw [h]
  exact IsIso.comp_isIso' h1 inferInstance

end Spec

section Pt

end Pt

end RamanujanPetersson.EtPBC.C2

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


