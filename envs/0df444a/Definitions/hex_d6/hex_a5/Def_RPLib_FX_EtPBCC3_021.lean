-- Prove2me | Definitions.hex_d6.hex_a5.Def_RPLib_FX_EtPBCC3_021
-- name    : RPLib_FX_EtPBCC3_021
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-27T11:01:29.04286+00:00
-- url     : https://prove2.me/theorems/d6a5b070-bf86-55dc-9885-02f4f543e9ee
-- title:
--   Compactly supported étale cohomology of affine space with Tate twists, library file 021
-- statement:
--   File 021 of the library for compactly supported étale cohomology of affine space with Tate twists: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_C1_CptTr`: S4-EtPBC-C1, part 22: transport of `R^q f_!` along isomorphisms of compactification data (REMEDY_v5 BC-MOR)
--   * `S4.Def_RP_EtPBC_C3_An1`: S4-EtPBC-C3, part 10: `A^1` as `An K 1`
--   * `S4.Def_RP_EtPBC_C3_SpkL`: S4-EtPBC-C3, part 4b: stalks of `R^q f_!`, `Λ`-linearly
--
--   **Formalization note.** One file of a library formalizing the étale cohomology with compact supports of affine space over an algebraically closed field $K$ with Tate-twisted coefficients: for $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $\Lambda(k)$ the constant sheaf $(\Lambda \otimes \mu_{\ell^m})^{\otimes k}$, $H^q_c(\mathbb{A}^{n+1}_K, \Lambda(k)) = 0$ for $q \ne 2n+2$ and $H^{2n+2}_c(\mathbb{A}^{n+1}_K, \Lambda(n+1)) \cong \Lambda$ $\Lambda$-linearly, via $R^q \mathrm{pr}_!$ of the relative affine line and induction on the dimension. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres) and Exposé XVIII, 2.9 (P. Deligne, morphisme trace), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_53.hex_1c.Def_RPLib_FX_EtPBCC3_010
import Definitions.hex_73.hex_c6.Def_RPLib_FX_EtPBCC3_015

/-!
# Compactly supported étale cohomology of affine space with Tate twists, library file 021

Declarations of the formalization of compactly supported étale cohomology of affine space over an
algebraically closed field with Tate-twisted coefficients: H^q_c(A^(n+1), Λ(k)) = 0 for q ≠ 2n+2 and
H^(2n+2)_c(A^(n+1), Λ(n+1)) ≃ Λ, Λ-linearly, re-hosted declaration by declaration from the library
modules below, on top of the proper base change libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB,
RPLib_FX_EtPBCC1 and RPLib_FX_EtPBCC2. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPBC_C1_CptTr`: S4-EtPBC-C1, part 22: transport of `R^q f_!` along isomorphisms of compactification data (REMEDY_v5 BC-MOR)
* `S4.Def_RP_EtPBC_C3_An1`: S4-EtPBC-C3, part 10: `A^1` as `An K 1`
* `S4.Def_RP_EtPBC_C3_SpkL`: S4-EtPBC-C3, part 4b: stalks of `R^q f_!`, `Λ`-linearly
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

/-- **`cptNatTr` is an isomorphism.** -/
instance isIso_cptNatTr (q : ℕ) : IsIso (cptNatTr d Λ q) := by
  have h : ∀ F : EtSh Λ X₁, IsIso ((cptNatTr d Λ q).app F) := fun F => by
    have : IsIso (bcMorSq Λ d.eP.hom d.eB.hom c₁.fbar c₂.fbar d.hf q ((c₁.ext Λ).obj F)) :=
      isIso_bcMorSq_of_isIso Λ _ _ _ _ _ q _
    have h2 : IsIso (((push c₂.fbar Λ).rightDerived q).map ((extTr d Λ).hom.app F)) := inferInstance
    rw [cptNatTr_app]
    exact IsIso.comp_isIso' this h2
  exact NatIso.isIso_of_isIso_app _

/-- **Transport of `R^q f_!` along an isomorphism of compactification data** (the sheaf-level σ-transport):
`R^q f₁_! ⋙ eB^* ≅ eX^* ⋙ R^q f₂_!`. -/
def cptTr (q : ℕ) : c₁.Rshriek Λ q ⋙ pull d.eB.hom Λ ≅ pull d.eX.hom Λ ⋙ c₂.Rshriek Λ q :=
  asIso (cptNatTr d Λ q)

end CptTr

end RamanujanPetersson.EtPBC.C1

end

end

-- ===== S4.Def_RP_EtPBC_C3_An1 =====
section

/-!
# S4-EtPBC-C3, part 10: `A^1` as `An K 1`

`An.cpt K 1 = (A1.cpt K).prod (Cpt.ofProper (𝟙 _))` and `An.projCpt K 0 = (A1.cpt K).baseChange (𝟙 _)` are two
compactifications of `A^1_K ⟶ Spec K`:

* `prodIdIso c : CptIso (c.prod (Cpt.ofProper (𝟙 B))) (c.baseChange (𝟙 B))` (identities, `pullback.map` on the closures);
* **`an1Iso K : CptIso (An.cpt K 1) (An.projCpt K 0)`**;
* **`an1RIso`**: `R^q (An.cpt K 1)_! F ≅ R^q (An.projCpt K 0)_! F` (`cptTr`, `pullIdIso`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtLeray

universe u

section Gen

end Gen

variable (K : Type u) [Field K]

variable (Λ : Type u) [CommRing Λ]

/-- **`R^q (An.cpt K 1)_! F ≅ R^q (An.projCpt K 0)_! F`.** -/
def an1RIso (q : ℕ) (F : EtSh Λ (An K 1)) :
    ((An.cpt K 1).Rshriek Λ q).obj F ≅ ((An.projCpt K 0).Rshriek Λ q).obj F :=
  ((An.cpt K 1).Rshriek Λ q).mapIso ((pullIdIso Λ (An K 1)).app F).symm ≪≫
    ((cptTr (an1Iso K) Λ q).app F).symm ≪≫ (pullIdIso Λ (An K 0)).app _

end RamanujanPetersson.EtPBC.C3

end

end

-- ===== S4.Def_RP_EtPBC_C3_SpkL =====
section

/-!
# S4-EtPBC-C3, part 4b: stalks of `R^q f_!`, `Λ`-linearly

* **`nonempty_stalkFibL`**: `(R^q f_! F)_s ≃ₗ[Λ] H^q_c(X_s, F|X_s)` (given `PBCGood`; `pbcEquivL`, `extBC`).
One `Nonempty` theorem per file (kernel cost, `scratch/kb/kernel_tax_linear_chain_c3.md`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtLin

universe u

section Stalk

variable {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (s : GeomPt B) {Λ : Type u} [CommRing Λ]

/-- **`(R^q f_! F)_s ≃ₗ[Λ] H^q_c(X_s, F|X_s)`** (given `PBCGood`): `pbcEquivL`, then `extBC`. -/
theorem nonempty_stalkFibL (hg : PBCGood Λ c.fbar s) (F : EtSh Λ X) (q : ℕ) :
    Nonempty (ToType ((s.stalkF Λ).obj ((c.Rshriek Λ q).obj F)) ≃ₗ[Λ]
      (fibCpt c s).Hc Λ Set.univ ((pull (cptιX c s) Λ).obj F) q) :=
  ⟨(pbcEquivL Λ c.fbar s hg ((c.ext Λ).obj F) q).trans (HisoL Λ (extBC c s Λ F ≪≫
    ((fibCpt c s).ext Λ).mapIso (cutUnivIso (Λ := Λ) ((pull (cptιX c s) Λ).obj F)).symm) q)⟩

end Stalk

end RamanujanPetersson.EtPBC.C3

end

end


