-- Prove2me | Definitions.hex_53.hex_1c.Def_RPLib_FX_EtPBCC3_010
-- name    : RPLib_FX_EtPBCC3_010
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-27T07:39:04.738867+00:00
-- url     : https://prove2.me/theorems/531c8dd9-9ccf-5944-8e1e-a9afccff706b
-- title:
--   Compactly supported étale cohomology of affine space with Tate twists, library file 010
-- statement:
--   File 010 of the library for compactly supported étale cohomology of affine space with Tate twists: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_C1_CptTr`: S4-EtPBC-C1, part 22: transport of `R^q f_!` along isomorphisms of compactification data (REMEDY_v5 BC-MOR)
--
--   **Formalization note.** One file of a library formalizing the étale cohomology with compact supports of affine space over an algebraically closed field $K$ with Tate-twisted coefficients: for $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $\Lambda(k)$ the constant sheaf $(\Lambda \otimes \mu_{\ell^m})^{\otimes k}$, $H^q_c(\mathbb{A}^{n+1}_K, \Lambda(k)) = 0$ for $q \ne 2n+2$ and $H^{2n+2}_c(\mathbb{A}^{n+1}_K, \Lambda(n+1)) \cong \Lambda$ $\Lambda$-linearly, via $R^q \mathrm{pr}_!$ of the relative affine line and induction on the dimension. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres) and Exposé XVIII, 2.9 (P. Deligne, morphisme trace), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_60.hex_5c.Def_RPLib_FX_EtPBCC3_005

/-!
# Compactly supported étale cohomology of affine space with Tate twists, library file 010

Declarations of the formalization of compactly supported étale cohomology of affine space over an
algebraically closed field with Tate-twisted coefficients: H^q_c(A^(n+1), Λ(k)) = 0 for q ≠ 2n+2 and
H^(2n+2)_c(A^(n+1), Λ(n+1)) ≃ Λ, Λ-linearly, re-hosted declaration by declaration from the library
modules below, on top of the proper base change libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB,
RPLib_FX_EtPBCC1 and RPLib_FX_EtPBCC2. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPBC_C1_CptTr`: S4-EtPBC-C1, part 22: transport of `R^q f_!` along isomorphisms of compactification data (REMEDY_v5 BC-MOR)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPBC_C1_CptTr =====
section

/-!
# S4-EtPBC-C1, part 22: transport of `R^q f_!` along isomorphisms of compactification data (REMEDY_v5 BC-MOR)

For an isomorphism of schemes `e : W ≅ W'`: `pullIsoPushInv : e^* ≅ (e⁻¹)_*`, `pushEquiv`, `lshIsoPush : e_! ≅ e_*`.

`CptIso c₂ c₁` bundles isomorphisms `X₂ ≅ X₁`, `B₂ ≅ B₁`, `Z₂ ≅ Z₁`, `P₂ ≅ P₁` compatible with `j`, `i`, `fbar`
(the isomorphism of the bases need not be over any field). For such `d`:

* `extTr d : c₁.ext ⋙ eP^* ≅ eX^* ⋙ c₂.ext`;
* **`cptNatTr d q : R^q f₁_! ⋙ eB^* ⟶ eX^* ⋙ R^q f₂_!`** (the base change morphism `bcMorSq` of the square
  `(eP, eB, fbar₁, fbar₂)` on `ext`, then `extTr`), an isomorphism (**`cptTr d q`**), natural in `F` by construction.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

section IsoSch

end IsoSch

section CptTr

variable {X₂ B₂ X₁ B₁ : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
  (d : CptIso c₂ c₁)

variable (Λ : Type u) [CommRing Λ]

/-- `cptNatTr` unfolded: `bcMorSq` on `c₁.ext F`, then `R^q fbar₂_*` of `extTr`. -/
theorem cptNatTr_app (q : ℕ) (F : EtSh Λ X₁) :
    (cptNatTr d Λ q).app F = bcMorSq Λ d.eP.hom d.eB.hom c₁.fbar c₂.fbar d.hf q ((c₁.ext Λ).obj F) ≫
      ((push c₂.fbar Λ).rightDerived q).map ((extTr d Λ).hom.app F) := by
  simp only [cptNatTr]
  rfl

end CptTr

end RamanujanPetersson.EtPBC.C1

end

end


