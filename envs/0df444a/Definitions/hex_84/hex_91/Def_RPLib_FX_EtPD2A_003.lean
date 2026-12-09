-- Prove2me | Definitions.hex_84.hex_91.Def_RPLib_FX_EtPD2A_003
-- name    : RPLib_FX_EtPD2A_003
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:34:15.215619+00:00
-- url     : https://prove2.me/theorems/8491f6b1-6c40-5e83-bcfd-0f2b3e82e276
-- title:
--   Trace on compactly supported cohomology of open curves in the affine line, library file 003
-- statement:
--   File 003 of the library for the trace on compactly supported cohomology of open curves in the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPD2_A_TrAbsA`: S4-EtPD2-A (T'), part 5a: plain-function forms of `Hmap`, `Hiso`, stalk maps and `pbcEquiv`
--
--   **Formalization note.** One file of a library formalizing the trace map on compactly supported étale cohomology of open subschemes of the affine line, for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; $\Lambda$ finite noetherian with $\ell^m \Lambda = 0$, $\ell$ invertible in the algebraically closed base field $K$). For an open immersion $U \to \mathbb{A}^1_S$ ($S$ noetherian of finite type over $K$): the compactification of $U \to S$ induced by that of $\mathbb{A}^1_S$ (`openCpt`), the forget map $R^q f_{U!} \to R^q f_!$ (`rForget`), the relative trace $R^2 f_{U!}\Lambda(1) \to \Lambda_S$ (`trOpen`), its stalks through proper base change (`pbcHcF`), and the absolute trace $H^2_c(U_s, \Lambda(1)) \to \Lambda$ of the fibre at a $K$-rational geometric point (`trAbs`, bijective when $U_s \neq \emptyset$). It builds on the étale sheaf, compact support and proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVIII, §2 (the trace morphism) and Exposé XVII, §5 (cohomology with proper support), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, [Cycle], §2 and [Arcata] (the trace of a curve); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8 and Chapter II, §1

import Mathlib
import Definitions.hex_71.hex_15.Def_RPLib_FX_EtPBCC1_004

/-!
# The trace of compactly supported cohomology of open curves in the affine line, library file 003

Declarations of the formalization of the trace map on H^2_c of open subschemes of the affine line: the
compactification of an open U ⊆ A^1_S induced by that of A^1_S (openCpt), the forget map R^q f_! of U to
R^q f_! of A^1_S, the relative trace trOpen : R^2 f_! Λ(1) ⟶ Λ_S of U, its stalks through proper base
change, and the absolute trace trAbs : H^2_c(U_s, Λ(1)) ⟶ Λ of a fibre at a K-rational geometric point,
which is bijective when U_s is nonempty (trAbs_bijective), re-hosted declaration by declaration from the
library modules below, on top of the published étale sheaf, compact support and proper base change
libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPD2_A_TrAbsA`: S4-EtPD2-A (T'), part 5a: plain-function forms of `Hmap`, `Hiso`, stalk maps and `pbcEquiv`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPD2_A_TrAbsA =====
section

/-!
# S4-EtPD2-A (T'), part 5a: plain-function forms of `Hmap`, `Hiso`, stalk maps and `pbcEquiv`

`HmapF`, `HisoF`, `stk`, `pbcF` are `Hmap`, `Hiso`, the stalk map at `s` and S4-EtPBC-C1's `pbcEquiv` as plain
functions; statements about them keep the additive-structure instances on `H Λ F n` (whose `Ext` instance terms the
kernel re-checks per declaration) out of later declarations. Naturality, composition and bijectivity lemmas.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2A

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1

variable {Λ : Type} [CommRing Λ] {B : Scheme.{0}} (s : GeomPt B)

/-- S4-EtPBC-C1's `pbcEquiv` as a plain function. -/
def pbcF {P : Scheme.{0}} (g : P ⟶ B) [UniversallyClosed g] (hg : PBCGood Λ g s) (F : EtSh Λ P) (q : ℕ)
    (y : (s.stalkF Λ).obj (((push g Λ).rightDerived q).obj F)) : H Λ ((pull (fibι g s) Λ).obj F) q :=
  pbcEquiv g s hg F q y

theorem pbcF_bijective {P : Scheme.{0}} (g : P ⟶ B) [UniversallyClosed g] (hg : PBCGood Λ g s) (F : EtSh Λ P)
    (q : ℕ) : Function.Bijective (pbcF s g hg F q) :=
  (pbcEquiv g s hg F q).bijective

end RamanujanPetersson.EtPD2A


end


