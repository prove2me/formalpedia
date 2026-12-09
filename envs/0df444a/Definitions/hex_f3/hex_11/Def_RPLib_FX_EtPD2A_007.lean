-- Prove2me | Definitions.hex_f3.hex_11.Def_RPLib_FX_EtPD2A_007
-- name    : RPLib_FX_EtPD2A_007
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:45:03.112687+00:00
-- url     : https://prove2.me/theorems/f3115b11-c46f-52ac-9297-e3c235619bd7
-- title:
--   Trace on compactly supported cohomology of open curves in the affine line, library file 007
-- statement:
--   File 007 of the library for the trace on compactly supported cohomology of open curves in the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPD2_A_StkBij`: S4-EtPD2-A (T'), part 2: `R^(p+1) f_!` of `F_W ⟶ F` is bijective on stalks when the fibre of `F_Z` is acyclic
--   * `S4.Def_RP_EtPD2_A_TrAbsC`: S4-EtPD2-A (T'), part 5b: `pbcEquivC` and `pbcEquivHc` as plain functions
--
--   **Formalization note.** One file of a library formalizing the trace map on compactly supported étale cohomology of open subschemes of the affine line, for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; $\Lambda$ finite noetherian with $\ell^m \Lambda = 0$, $\ell$ invertible in the algebraically closed base field $K$). For an open immersion $U \to \mathbb{A}^1_S$ ($S$ noetherian of finite type over $K$): the compactification of $U \to S$ induced by that of $\mathbb{A}^1_S$ (`openCpt`), the forget map $R^q f_{U!} \to R^q f_!$ (`rForget`), the relative trace $R^2 f_{U!}\Lambda(1) \to \Lambda_S$ (`trOpen`), its stalks through proper base change (`pbcHcF`), and the absolute trace $H^2_c(U_s, \Lambda(1)) \to \Lambda$ of the fibre at a $K$-rational geometric point (`trAbs`, bijective when $U_s \neq \emptyset$). It builds on the étale sheaf, compact support and proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVIII, §2 (the trace morphism) and Exposé XVII, §5 (cohomology with proper support), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, [Cycle], §2 and [Arcata] (the trace of a curve); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8 and Chapter II, §1

import Mathlib
import Definitions.hex_ae.hex_08.Def_RPLib_FX_EtPD2A_004
import Definitions.hex_a7.hex_cc.Def_RPLib_FX_EtPD2A_005

/-!
# The trace of compactly supported cohomology of open curves in the affine line, library file 007

Declarations of the formalization of the trace map on H^2_c of open subschemes of the affine line: the
compactification of an open U ⊆ A^1_S induced by that of A^1_S (openCpt), the forget map R^q f_! of U to
R^q f_! of A^1_S, the relative trace trOpen : R^2 f_! Λ(1) ⟶ Λ_S of U, its stalks through proper base
change, and the absolute trace trAbs : H^2_c(U_s, Λ(1)) ⟶ Λ of a fibre at a K-rational geometric point,
which is bijective when U_s is nonempty (trAbs_bijective), re-hosted declaration by declaration from the
library modules below, on top of the published étale sheaf, compact support and proper base change
libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPD2_A_StkBij`: S4-EtPD2-A (T'), part 2: `R^(p+1) f_!` of `F_W ⟶ F` is bijective on stalks when the fibre of `F_Z` is acyclic
* `S4.Def_RP_EtPD2_A_TrAbsC`: S4-EtPD2-A (T'), part 5b: `pbcEquivC` and `pbcEquivHc` as plain functions
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPD2_A_StkBij =====
section

/-!
# S4-EtPD2-A (T'), part 2: `R^(p+1) f_!` of `F_W ⟶ F` is bijective on stalks when the fibre of `F_Z` is acyclic

For a compactification `c`, a `PBCGood` geometric point `s`, an open `W ⊆ X` and a sheaf `F`: if the fibre
`ext_s (F_Z|X_s)` of the closed part `F_Z = quotCut W F` has `H^p = H^(p+1) = 0`, then
`((R^(p+1) f_!)(F_W ⟶ F))_s` is bijective (`stalk_rshriek_openCutι_bijective`): through `pbcEquivC_natural` it is
`H^(p+1)` of the fibre of `0 ⟶ F_W ⟶ F ⟶ F_Z ⟶ 0` (`fibSC_shortExact`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2A

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1

universe u

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (s : GeomPt B)

/-- **`((R^(p+1) f_!)(F_W ⟶ F))_s` is bijective** when the fibre of `F_Z` has `H^p = H^(p+1) = 0`. -/
theorem stalk_rshriek_openCutι_bijective (hg : PBCGood Λ c.fbar s) (W : X.Opens) (F : EtSh Λ X) (p : ℕ)
    (h1 : ∀ z : H Λ (((fibCpt c s).ext Λ).obj ((pull (cptιX c s) Λ).obj (quotCut Λ W F))) p, z = 0)
    (h2 : ∀ z : H Λ (((fibCpt c s).ext Λ).obj ((pull (cptιX c s) Λ).obj (quotCut Λ W F))) (p + 1), z = 0) :
    Function.Bijective ((s.stalkF Λ).map ((c.Rshriek Λ (p + 1)).map (openCutι Λ W F))).hom := by
  have hF := fibSC_shortExact c s (cok_shortExact (openCutι Λ W F))
  refine ⟨injective_of_equivs _ _ (pbcEquivC c s hg _ (p + 1)) (pbcEquivC c s hg F (p + 1))
      (pbcEquivC_natural c s hg (openCutι Λ W F) (p + 1)) (hmap_injective _ _ _ hF p h1),
    surjective_of_equivs _ _ (pbcEquivC c s hg _ (p + 1)) (pbcEquivC c s hg F (p + 1))
      (pbcEquivC_natural c s hg (openCutι Λ W F) (p + 1)) fun x => ?_⟩
  obtain ⟨y, hy⟩ := ext_exact₂ _ _ _ _ hF (p + 1) x (by rw [← Hmap_apply]; exact h2 _)
  exact ⟨y, by rw [Hmap_apply]; exact hy⟩

end RamanujanPetersson.EtPD2A


end

-- ===== S4.Def_RP_EtPD2_A_TrAbsC =====
section

/-!
# S4-EtPD2-A (T'), part 5b: `pbcEquivC` and `pbcEquivHc` as plain functions

`pbcCF` and `pbcHcF` are S4-EtPBC-C1's `pbcEquivC` and `pbcEquivHc` (definitionally: `pbcEquiv`, then `Hiso` of
`extFib`, then `Hiso` of `cutUnivIso`) as plain functions; naturality `pbcCF_natural`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2A

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1

section Shriek

variable {Λ : Type} [CommRing Λ] {X B : Scheme.{0}} {f : X ⟶ B} (c : Cpt f) (s : GeomPt B)

theorem pbcCF_natural (hg : PBCGood Λ c.fbar s) {F F' : EtSh Λ X} (φ : F ⟶ F') (q : ℕ)
    (y : (s.stalkF Λ).obj ((c.Rshriek Λ q).obj F)) :
    pbcCF c s hg F' q (stk s ((c.Rshriek Λ q).map φ) y) =
      HmapF (((fibCpt c s).ext Λ).map ((pull (cptιX c s) Λ).map φ)) q (pbcCF c s hg F q y) := by
  have e1 := pbcF_natural s c.fbar hg ((c.ext Λ).map φ) q y
  have e2 := HisoF_HmapF _ _ (extFib c s F) (extFib c s F') (extFib_natural c s φ) q
    (pbcF s c.fbar hg ((c.ext Λ).obj F) q y)
  exact (congrArg (HisoF (extFib c s F') q) e1).trans e2

end Shriek

end RamanujanPetersson.EtPD2A


end


