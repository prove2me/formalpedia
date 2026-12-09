-- Prove2me | Definitions.hex_ce.hex_6b.Def_RPLib_FX_EtPD2A_008
-- name    : RPLib_FX_EtPD2A_008
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:41:49.525595+00:00
-- url     : https://prove2.me/theorems/ce6bf043-7e1a-5852-852b-6424c50fbeac
-- title:
--   Trace on compactly supported cohomology of open curves in the affine line, library file 008
-- statement:
--   File 008 of the library for the trace on compactly supported cohomology of open curves in the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPD2_A_OpCpt`: S4-EtPD2-A (trace, generic part): the compactification of an open and the forget map
--   * `S4.Def_RP_EtPD2_A_FrgIso`: S4-EtPD2-A (T'), part 3: extension by zero is an isomorphism followed by `F_W ⟶ F`
--
--   **Formalization note.** One file of a library formalizing the trace map on compactly supported étale cohomology of open subschemes of the affine line, for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; $\Lambda$ finite noetherian with $\ell^m \Lambda = 0$, $\ell$ invertible in the algebraically closed base field $K$). For an open immersion $U \to \mathbb{A}^1_S$ ($S$ noetherian of finite type over $K$): the compactification of $U \to S$ induced by that of $\mathbb{A}^1_S$ (`openCpt`), the forget map $R^q f_{U!} \to R^q f_!$ (`rForget`), the relative trace $R^2 f_{U!}\Lambda(1) \to \Lambda_S$ (`trOpen`), its stalks through proper base change (`pbcHcF`), and the absolute trace $H^2_c(U_s, \Lambda(1)) \to \Lambda$ of the fibre at a $K$-rational geometric point (`trAbs`, bijective when $U_s \neq \emptyset$). It builds on the étale sheaf, compact support and proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVIII, §2 (the trace morphism) and Exposé XVII, §5 (cohomology with proper support), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, [Cycle], §2 and [Arcata] (the trace of a curve); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8 and Chapter II, §1

import Mathlib
import Definitions.hex_cf.hex_b3.Def_RPLib_FX_EtPD2A_006

/-!
# The trace of compactly supported cohomology of open curves in the affine line, library file 008

Declarations of the formalization of the trace map on H^2_c of open subschemes of the affine line: the
compactification of an open U ⊆ A^1_S induced by that of A^1_S (openCpt), the forget map R^q f_! of U to
R^q f_! of A^1_S, the relative trace trOpen : R^2 f_! Λ(1) ⟶ Λ_S of U, its stalks through proper base
change, and the absolute trace trAbs : H^2_c(U_s, Λ(1)) ⟶ Λ of a fibre at a K-rational geometric point,
which is bijective when U_s is nonempty (trAbs_bijective), re-hosted declaration by declaration from the
library modules below, on top of the published étale sheaf, compact support and proper base change
libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPD2_A_OpCpt`: S4-EtPD2-A (trace, generic part): the compactification of an open and the forget map
* `S4.Def_RP_EtPD2_A_FrgIso`: S4-EtPD2-A (T'), part 3: extension by zero is an isomorphism followed by `F_W ⟶ F`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPD2_A_OpCpt =====
section

/-!
# S4-EtPD2-A (trace, generic part): the compactification of an open and the forget map

For `c₀ : Cpt f₀` and an open immersion `ι : U ⟶ X₀`, `openCpt c₀ ι : Cpt (ι ≫ f₀)` keeps `P`, `Z`, `i`, `fbar`
and uses `ι ≫ c₀.j`. The counit `ι_! ι^* ⟶ 𝟭` gives the natural map (extension by zero)
`extForget : ι^* ⋙ ext_U ⟶ ext` and `rForget q : ι^* ⋙ R^q (ι ≫ f₀)_! ⟶ R^q f₀_!`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2A

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

universe u

variable {U X₀ B : Scheme.{u}} {f₀ : X₀ ⟶ B} (c₀ : Cpt f₀) (ι : U ⟶ X₀) [IsOpenImmersion ι]

variable (Λ : Type u) [CommRing Λ]

theorem rForget_app (q : ℕ) (F : EtSh Λ X₀) : (rForget c₀ ι Λ q).app F =
    ((push c₀.fbar Λ).rightDerived q).map ((extForget c₀ ι Λ).app F) := rfl

end RamanujanPetersson.EtPD2A


end

-- ===== S4.Def_RP_EtPD2_A_FrgIso =====
section

/-!
# S4-EtPD2-A (T'), part 3: extension by zero is an isomorphism followed by `F_W ⟶ F`

For `c₀ : Cpt f₀` and an open immersion `ι : U ⟶ X₀` with image `W`, `extForget` factors as the isomorphism
`extOpenIso : i_* (ι ≫ j)_! ι^* F ≅ i_* j_! F_W` followed by `i_* j_!(F_W ⟶ F)` (`extForget_app_eq`), so
`rForget q = R^q fbar_*(extOpenIso) ≫ R^q f₀_!(F_W ⟶ F)` (`rForget_app_eq`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2A

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

universe u

variable {U X₀ B : Scheme.{u}} {f₀ : X₀ ⟶ B} (c₀ : Cpt f₀) (ι : U ⟶ X₀) [IsOpenImmersion ι] (Λ : Type u)
  [CommRing Λ]

/-- **`rForget q = R^q fbar_*(extOpenIso) ≫ R^q f₀_!(F_W ⟶ F)`.** -/
theorem rForget_app_eq (q : ℕ) (F : EtSh Λ X₀) : (rForget c₀ ι Λ q).app F =
    ((push c₀.fbar Λ).rightDerived q).map (extOpenIso c₀ ι Λ F).hom ≫
      (c₀.Rshriek Λ q).map (openCutι Λ ι.opensRange F) := by
  rw [rForget_app, extForget_app_eq, Functor.map_comp]
  rfl

end RamanujanPetersson.EtPD2A


end


