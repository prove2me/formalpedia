-- Prove2me | Definitions.hex_56.hex_c3.Def_RPLib_FX_EtPD2A_012
-- name    : RPLib_FX_EtPD2A_012
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:48:50.516683+00:00
-- url     : https://prove2.me/theorems/56c3dd9c-85e9-5d73-ab50-8c18e29f9413
-- title:
--   Trace on compactly supported cohomology of open curves in the affine line, library file 012
-- statement:
--   File 012 of the library for the trace on compactly supported cohomology of open curves in the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPD2_A_TrAbsB`: S4-EtPD2-A (T'), part 5b: the stalk of the relative trace is the absolute trace of the fibre
--
--   **Formalization note.** One file of a library formalizing the trace map on compactly supported étale cohomology of open subschemes of the affine line, for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; $\Lambda$ finite noetherian with $\ell^m \Lambda = 0$, $\ell$ invertible in the algebraically closed base field $K$). For an open immersion $U \to \mathbb{A}^1_S$ ($S$ noetherian of finite type over $K$): the compactification of $U \to S$ induced by that of $\mathbb{A}^1_S$ (`openCpt`), the forget map $R^q f_{U!} \to R^q f_!$ (`rForget`), the relative trace $R^2 f_{U!}\Lambda(1) \to \Lambda_S$ (`trOpen`), its stalks through proper base change (`pbcHcF`), and the absolute trace $H^2_c(U_s, \Lambda(1)) \to \Lambda$ of the fibre at a $K$-rational geometric point (`trAbs`, bijective when $U_s \neq \emptyset$). It builds on the étale sheaf, compact support and proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVIII, §2 (the trace morphism) and Exposé XVII, §5 (cohomology with proper support), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, [Cycle], §2 and [Arcata] (the trace of a curve); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8 and Chapter II, §1

import Mathlib
import Definitions.hex_fe.hex_8a.Def_RPLib_FX_EtPD2A_010
import Definitions.hex_8e.hex_98.Def_RPLib_FX_EtPD2A_011

/-!
# The trace of compactly supported cohomology of open curves in the affine line, library file 012

Declarations of the formalization of the trace map on H^2_c of open subschemes of the affine line: the
compactification of an open U ⊆ A^1_S induced by that of A^1_S (openCpt), the forget map R^q f_! of U to
R^q f_! of A^1_S, the relative trace trOpen : R^2 f_! Λ(1) ⟶ Λ_S of U, its stalks through proper base
change, and the absolute trace trAbs : H^2_c(U_s, Λ(1)) ⟶ Λ of a fibre at a K-rational geometric point,
which is bijective when U_s is nonempty (trAbs_bijective), re-hosted declaration by declaration from the
library modules below, on top of the published étale sheaf, compact support and proper base change
libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPD2_A_TrAbsB`: S4-EtPD2-A (T'), part 5b: the stalk of the relative trace is the absolute trace of the fibre
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPD2_A_TrAbsB =====
section

/-!
# S4-EtPD2-A (T'), part 5b: the stalk of the relative trace is the absolute trace of the fibre

At a `K`-rational geometric point `s` of `S`: `trFib s : H^2_c(A^1_s, Λ(1)) ⟶ Λ` is the trace of the fibre of `A^1_S`
(the stalk of S4-EtPBC-C3's `A1.rTr` through `pbcEquivHc`, then `(Λ_S)_s ≅ Λ`); the **absolute trace** of the fibre
`U_s` is `trAbs s := trFib s ∘ H^2(fibForget (twPull ι 1)⁻¹) : H^2_c(U_s, Λ(1)) ⟶ Λ` (extension by zero to `A^1_s`).
**`trOpen_stalk_eq`** (T'): `(trOpen)_s = trAbs s ∘ pbcHcF` (`pbcHcF` is `pbcEquivHc`: `pbcEquiv`, then `Hiso`s); with part 4 (`trOpen_stalk_bijective`), `trAbs s` is
bijective when `U_s ≠ ∅` (`trAbs_bijective`, `trAbsEquiv`).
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
  (s : GeomPt S)

variable [IsIso (s.pt ≫ gS)]

/-- **(T') The stalk of `trOpen` at a `K`-rational geometric point `s` is the absolute trace of `U_s`** through
`pbcEquivHc`. -/
theorem trOpen_stalk_eq (y : (s.stalkF Λ).obj (((openCpt (A1.cptOver K gS) ι).Rshriek Λ 2).obj
      (tw K Λ (l ^ m) U 1))) :
    unitStalkEquiv Λ s (((s.stalkF Λ).map (trOpen K Λ p l hl m hΛ gS ι)).hom y) =
      trAbs K Λ p l hl m hΛ gS ι s (pbcHcF (openCpt (A1.cptOver K gS) ι) s
        (IsTower.good K Λ p l hl m hΛ gS s (isTower_A1Over K gS)) _ 2 y) := by
  have e1 := stk_comp3 s (((openCpt (A1.cptOver K gS) ι).Rshriek Λ 2).map (twPull K Λ (l ^ m) ι 1).inv)
    ((rForget (A1.cptOver K gS) ι Λ 2).app (tw K Λ (l ^ m) (pullback (A1.toSpecK K) gS) 1))
    (A1.rTr K Λ p l hl m hΛ gS).hom y
  have e2 := pbcHcF_rForget (A1.cptOver K gS) ι s (IsTower.good K Λ p l hl m hΛ gS s (isTower_A1Over K gS))
    (twPull K Λ (l ^ m) ι 1).inv 2 y
  have e3 := pbcHcSymmF_pbcHcF (A1.cptOver K gS) s (IsTower.good K Λ p l hl m hΛ gS s (isTower_A1Over K gS))
    (tw K Λ (l ^ m) (pullback (A1.toSpecK K) gS) 1) 2
    (stk s (((openCpt (A1.cptOver K gS) ι).Rshriek Λ 2).map (twPull K Λ (l ^ m) ι 1).inv ≫
      (rForget (A1.cptOver K gS) ι Λ 2).app (tw K Λ (l ^ m) (pullback (A1.toSpecK K) gS) 1)) y)
  show unitStalkEquiv Λ s (stk s (trOpen K Λ p l hl m hΛ gS ι) y) =
    unitStalkEquiv Λ s (stk s (A1.rTr K Λ p l hl m hΛ gS).hom
      (pbcHcSymmF (A1.cptOver K gS) s (IsTower.good K Λ p l hl m hΛ gS s (isTower_A1Over K gS)) _ 2
        (HmapF (fibForget (A1.cptOver K gS) ι s (twPull K Λ (l ^ m) ι 1).inv) 2
          (pbcHcF (openCpt (A1.cptOver K gS) ι) s
            (IsTower.good K Λ p l hl m hΛ gS s (isTower_A1Over K gS)) _ 2 y))))
  rw [← e2, e3]
  exact congrArg (unitStalkEquiv Λ s) e1

end RamanujanPetersson.EtPD2A


end


