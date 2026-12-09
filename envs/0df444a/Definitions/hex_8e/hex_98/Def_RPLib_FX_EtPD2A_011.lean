-- Prove2me | Definitions.hex_8e.hex_98.Def_RPLib_FX_EtPD2A_011
-- name    : RPLib_FX_EtPD2A_011
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:46:31.371973+00:00
-- url     : https://prove2.me/theorems/8e986498-bb71-59e0-8057-8016325da7a5
-- title:
--   Trace on compactly supported cohomology of open curves in the affine line, library file 011
-- statement:
--   File 011 of the library for the trace on compactly supported cohomology of open curves in the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPD2_A_TrAbsG`: S4-EtPD2-A (T'), part 5c: the stalk of `R^q f_!(α) ≫ rForget q` on fibres
--   * `S4.Def_RP_EtPD2_A_TrStk`: S4-EtPD2-A (T'), part 4b: the relative trace is an isomorphism on stalks with nonempty fibre
--
--   **Formalization note.** One file of a library formalizing the trace map on compactly supported étale cohomology of open subschemes of the affine line, for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; $\Lambda$ finite noetherian with $\ell^m \Lambda = 0$, $\ell$ invertible in the algebraically closed base field $K$). For an open immersion $U \to \mathbb{A}^1_S$ ($S$ noetherian of finite type over $K$): the compactification of $U \to S$ induced by that of $\mathbb{A}^1_S$ (`openCpt`), the forget map $R^q f_{U!} \to R^q f_!$ (`rForget`), the relative trace $R^2 f_{U!}\Lambda(1) \to \Lambda_S$ (`trOpen`), its stalks through proper base change (`pbcHcF`), and the absolute trace $H^2_c(U_s, \Lambda(1)) \to \Lambda$ of the fibre at a $K$-rational geometric point (`trAbs`, bijective when $U_s \neq \emptyset$). It builds on the étale sheaf, compact support and proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVIII, §2 (the trace morphism) and Exposé XVII, §5 (cohomology with proper support), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, [Cycle], §2 and [Arcata] (the trace of a curve); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8 and Chapter II, §1

import Mathlib
import Definitions.hex_f3.hex_11.Def_RPLib_FX_EtPD2A_007
import Definitions.hex_ce.hex_6b.Def_RPLib_FX_EtPD2A_008
import Definitions.hex_bc.hex_08.Def_RPLib_FX_EtPD2A_009

/-!
# The trace of compactly supported cohomology of open curves in the affine line, library file 011

Declarations of the formalization of the trace map on H^2_c of open subschemes of the affine line: the
compactification of an open U ⊆ A^1_S induced by that of A^1_S (openCpt), the forget map R^q f_! of U to
R^q f_! of A^1_S, the relative trace trOpen : R^2 f_! Λ(1) ⟶ Λ_S of U, its stalks through proper base
change, and the absolute trace trAbs : H^2_c(U_s, Λ(1)) ⟶ Λ of a fibre at a K-rational geometric point,
which is bijective when U_s is nonempty (trAbs_bijective), re-hosted declaration by declaration from the
library modules below, on top of the published étale sheaf, compact support and proper base change
libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPD2_A_TrAbsG`: S4-EtPD2-A (T'), part 5c: the stalk of `R^q f_!(α) ≫ rForget q` on fibres
* `S4.Def_RP_EtPD2_A_TrStk`: S4-EtPD2-A (T'), part 4b: the relative trace is an isomorphism on stalks with nonempty fibre
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPD2_A_TrAbsG =====
section

/-!
# S4-EtPD2-A (T'), part 5c: the stalk of `R^q f_!(α) ≫ rForget q` on fibres

`pbcHcF` is bijective; `pbcHcEquiv` is the equivalence `(R^q f_! F)_s ≃ H^q_c(X_s, F|X_s)`, `pbcHcSymmF` its inverse.

Generic (any `c₀`, open `ι : U ⟶ X₀`, `α : G ⟶ ι^* F`, `PBCGood` point `s`): `fibForgetC F` is the fibre at `s` of
`extForget` (`extFib`); `fibForget α` is the map of `H_c`-defining sheaves on the fibre `P_s` (`cutUnivIso`);
**`pbcHcF_rForget`**: through `pbcHcF`, the stalk of `R^q f_!(α) ≫ rForget q` at `s` is `H^q(fibForget α)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2A

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1

section Shriek

end Shriek

section Gen

variable {U X₀ B : Scheme.{0}} {f₀ : X₀ ⟶ B} (c₀ : Cpt f₀) (ι : U ⟶ X₀) [IsOpenImmersion ι] (s : GeomPt B)
  {Λ : Type} [CommRing Λ]

/-- **(T'), generic: the stalk of `R^q f_!(α) ≫ rForget q` is `H^q(fibForget α)` through `pbcHcF`.** -/
theorem pbcHcF_rForget (hg : PBCGood Λ c₀.fbar s) {G : EtSh Λ U} {F : EtSh Λ X₀}
    (α : G ⟶ (pull ι Λ).obj F) (q : ℕ) (z : (s.stalkF Λ).obj (((openCpt c₀ ι).Rshriek Λ q).obj G)) :
    pbcHcF c₀ s hg F q (stk s (((openCpt c₀ ι).Rshriek Λ q).map α ≫ (rForget c₀ ι Λ q).app F) z) =
      HmapF (fibForget c₀ ι s α) q (pbcHcF (openCpt c₀ ι) s hg G q z) := by
  have e1 := congrArg (pbcHcF c₀ s hg F q)
    (stk_comp s (((openCpt c₀ ι).Rshriek Λ q).map α) ((rForget c₀ ι Λ q).app F) z)
  have e3 := congrArg
    (HisoF (((fibCpt c₀ s).ext Λ).mapIso (cutUnivIso ((pull (cptιX c₀ s) Λ).obj F)).symm) q)
    (pbcCF_rForget c₀ ι s hg F q (stk s (((openCpt c₀ ι).Rshriek Λ q).map α) z))
  have e4 := congrArg (fun x => HisoF (((fibCpt c₀ s).ext Λ).mapIso
    (cutUnivIso ((pull (cptιX c₀ s) Λ).obj F)).symm) q (HmapF (fibForgetC c₀ ι s F) q x))
    (pbcCF_natural (openCpt c₀ ι) s hg α q z)
  have e5 := congrArg
    (HisoF (((fibCpt c₀ s).ext Λ).mapIso (cutUnivIso ((pull (cptιX c₀ s) Λ).obj F)).symm) q)
    (HmapF_HmapF (((fibCpt (openCpt c₀ ι) s).ext Λ).map ((pull (cptιX (openCpt c₀ ι) s) Λ).map α))
      (fibForgetC c₀ ι s F) q (pbcCF (openCpt c₀ ι) s hg G q z))
  have w2 : (((fibCpt (openCpt c₀ ι) s).ext Λ).map ((pull (cptιX (openCpt c₀ ι) s) Λ).map α) ≫
      fibForgetC c₀ ι s F) ≫ (((fibCpt c₀ s).ext Λ).mapIso (cutUnivIso ((pull (cptιX c₀ s) Λ).obj F)).symm).hom =
      (((fibCpt (openCpt c₀ ι) s).ext Λ).mapIso
        (cutUnivIso ((pull (cptιX (openCpt c₀ ι) s) Λ).obj G)).symm).hom ≫ fibForget c₀ ι s α := by
    rw [fibForget, Iso.hom_inv_id_assoc]
  have e6 := HisoF_HmapF _ _ _ _ w2 q (pbcCF (openCpt c₀ ι) s hg G q z)
  exact e1.trans (e3.trans (e4.trans (e5.trans e6)))

end Gen

end RamanujanPetersson.EtPD2A


end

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
/-- **`(R^2 (ι ≫ pr)_! ι^* F)_s ⟶ (R^2 pr_! F)_s` is bijective** when `U_s ≠ ∅`. -/
theorem stalk_rForget_bijective (F : EtSh Λ (pullback (A1.toSpecK K) gS)) :
    Function.Bijective ((s.stalkF Λ).map ((rForget (A1.cptOver K gS) ι Λ 2).app F)).hom := by
  have h : ((s.stalkF Λ).map ((rForget (A1.cptOver K gS) ι Λ 2).app F)).hom =
      ((s.stalkF Λ).map (((A1.cptOver K gS).Rshriek Λ 2).map (openCutι Λ ι.opensRange F))).hom ∘ₗ
        ((s.stalkF Λ).map (((push (A1.cptOver K gS).fbar Λ).rightDerived 2).map
          (extOpenIso (A1.cptOver K gS) ι Λ F).hom)).hom := by
    rw [rForget_app_eq]
    exact congrArg ModuleCat.Hom.hom ((s.stalkF Λ).map_comp _ _)
  rw [h]
  exact (stalk_rshriek_openCutι_bijective (A1.cptOver K gS) s
    (IsTower.good K Λ p l hl m hΛ gS s (isTower_A1Over K gS)) ι.opensRange F 1
    (fun z => H_fibQuot_eq_zero K Λ gS ι s F 0 z) (fun z => H_fibQuot_eq_zero K Λ gS ι s F 1 z)).comp
    (bij_of_isIso _)

end RamanujanPetersson.EtPD2A


end


