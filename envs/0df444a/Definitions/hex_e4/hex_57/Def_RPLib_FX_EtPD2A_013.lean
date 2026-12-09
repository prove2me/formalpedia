-- Prove2me | Definitions.hex_e4.hex_57.Def_RPLib_FX_EtPD2A_013
-- name    : RPLib_FX_EtPD2A_013
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:49:57.290472+00:00
-- url     : https://prove2.me/theorems/e4579187-066c-50fc-a354-a31751055474
-- title:
--   Trace on compactly supported cohomology of open curves in the affine line, library file 013
-- statement:
--   File 013 of the library for the trace on compactly supported cohomology of open curves in the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPD2_A_TrStk`: S4-EtPD2-A (T'), part 4b: the relative trace is an isomorphism on stalks with nonempty fibre
--
--   **Formalization note.** One file of a library formalizing the trace map on compactly supported étale cohomology of open subschemes of the affine line, for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; $\Lambda$ finite noetherian with $\ell^m \Lambda = 0$, $\ell$ invertible in the algebraically closed base field $K$). For an open immersion $U \to \mathbb{A}^1_S$ ($S$ noetherian of finite type over $K$): the compactification of $U \to S$ induced by that of $\mathbb{A}^1_S$ (`openCpt`), the forget map $R^q f_{U!} \to R^q f_!$ (`rForget`), the relative trace $R^2 f_{U!}\Lambda(1) \to \Lambda_S$ (`trOpen`), its stalks through proper base change (`pbcHcF`), and the absolute trace $H^2_c(U_s, \Lambda(1)) \to \Lambda$ of the fibre at a $K$-rational geometric point (`trAbs`, bijective when $U_s \neq \emptyset$). It builds on the étale sheaf, compact support and proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVIII, §2 (the trace morphism) and Exposé XVII, §5 (cohomology with proper support), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, [Cycle], §2 and [Arcata] (the trace of a curve); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8 and Chapter II, §1

import Mathlib
import Definitions.hex_8e.hex_98.Def_RPLib_FX_EtPD2A_011

/-!
# The trace of compactly supported cohomology of open curves in the affine line, library file 013

Declarations of the formalization of the trace map on H^2_c of open subschemes of the affine line: the
compactification of an open U ⊆ A^1_S induced by that of A^1_S (openCpt), the forget map R^q f_! of U to
R^q f_! of A^1_S, the relative trace trOpen : R^2 f_! Λ(1) ⟶ Λ_S of U, its stalks through proper base
change, and the absolute trace trAbs : H^2_c(U_s, Λ(1)) ⟶ Λ of a fibre at a K-rational geometric point,
which is bijective when U_s is nonempty (trAbs_bijective), re-hosted declaration by declaration from the
library modules below, on top of the published étale sheaf, compact support and proper base change
libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPD2_A_TrStk`: S4-EtPD2-A (T'), part 4b: the relative trace is an isomorphism on stalks with nonempty fibre
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPD2_A_TrStk =====
section

/-!
# S4-EtPD2-A (T'), part 4b: the relative trace is an isomorphism on stalks with nonempty fibre

For `U ⊆ A^1_S` open and a `K`-rational geometric point `s` of `S` with `U_s` nonempty, by fibre excision
(`H_fibQuot_eq_zero`, part 4a) `(rForget 2)_s` (`stalk_rForget_bijective`) and **`(trOpen)_s`** are bijective
(`trOpen_stalk_bijective`, `trOpenStalkEquiv`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2A

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.C3

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS] {U : Scheme.{0}} (ι : U ⟶ pullback (A1.toSpecK K) gS) [IsOpenImmersion ι]
  (s : GeomPt S) [IsIso (s.pt ≫ gS)] [Nonempty (cptXs (openCpt (A1.cptOver K gS) ι) s)]

include p hl hΛ in

/-- **(T') The relative trace is bijective on stalks** at `K`-rational `s` with `U_s ≠ ∅`. -/
theorem trOpen_stalk_bijective :
    Function.Bijective ((s.stalkF Λ).map (trOpen K Λ p l hl m hΛ gS ι)).hom := by
  have h1 : Function.Bijective ((s.stalkF Λ).map
      (((openCpt (A1.cptOver K gS) ι).Rshriek Λ 2).map (twPull K Λ (l ^ m) ι 1).inv)).hom :=
    bij_of_isIso ((s.stalkF Λ).map (((openCpt (A1.cptOver K gS) ι).Rshriek Λ 2).map (twPull K Λ (l ^ m) ι 1).inv))
  have h2 := stalk_rForget_bijective K Λ p l hl m hΛ gS ι s (tw K Λ (l ^ m) (pullback (A1.toSpecK K) gS) 1)
  have h3 : Function.Bijective ((s.stalkF Λ).map (A1.rTr K Λ p l hl m hΛ gS).hom).hom :=
    bij_of_isIso ((s.stalkF Λ).map (A1.rTr K Λ p l hl m hΛ gS).hom)
  have e : ((s.stalkF Λ).map (trOpen K Λ p l hl m hΛ gS ι)).hom =
      ((s.stalkF Λ).map (A1.rTr K Λ p l hl m hΛ gS).hom).hom ∘ₗ
        (((s.stalkF Λ).map ((rForget (A1.cptOver K gS) ι Λ 2).app
          (tw K Λ (l ^ m) (pullback (A1.toSpecK K) gS) 1))).hom ∘ₗ
        ((s.stalkF Λ).map (((openCpt (A1.cptOver K gS) ι).Rshriek Λ 2).map (twPull K Λ (l ^ m) ι 1).inv)).hom) := by
    rw [trOpen, Functor.map_comp, Functor.map_comp, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_assoc]
  rw [e]
  exact h3.comp (h2.comp h1)

end RamanujanPetersson.EtPD2A


end


