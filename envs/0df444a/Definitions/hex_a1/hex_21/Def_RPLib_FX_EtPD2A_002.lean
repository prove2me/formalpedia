-- Prove2me | Definitions.hex_a1.hex_21.Def_RPLib_FX_EtPD2A_002
-- name    : RPLib_FX_EtPD2A_002
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:34:27.783519+00:00
-- url     : https://prove2.me/theorems/a121737b-3b04-571a-83fb-b2d20d41082c
-- title:
--   Trace on compactly supported cohomology of open curves in the affine line, library file 002
-- statement:
--   File 002 of the library for the trace on compactly supported cohomology of open curves in the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_C1_PbcCN`: S4-EtPBC-C1, part 20c: naturality of `pbcEquivC` and the `H_c` form `pbcEquivHc`
--   * `S4.Def_RP_EtPBC_C2_Tow`: S4-EtPBC-C2, part 2: tower maps (iterated `P^1`-bundles up to isomorphism)
--   * `S4.Def_RP_EtPD2_A_TrAbsA`: S4-EtPD2-A (T'), part 5a: plain-function forms of `Hmap`, `Hiso`, stalk maps and `pbcEquiv`
--
--   **Formalization note.** One file of a library formalizing the trace map on compactly supported étale cohomology of open subschemes of the affine line, for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; $\Lambda$ finite noetherian with $\ell^m \Lambda = 0$, $\ell$ invertible in the algebraically closed base field $K$). For an open immersion $U \to \mathbb{A}^1_S$ ($S$ noetherian of finite type over $K$): the compactification of $U \to S$ induced by that of $\mathbb{A}^1_S$ (`openCpt`), the forget map $R^q f_{U!} \to R^q f_!$ (`rForget`), the relative trace $R^2 f_{U!}\Lambda(1) \to \Lambda_S$ (`trOpen`), its stalks through proper base change (`pbcHcF`), and the absolute trace $H^2_c(U_s, \Lambda(1)) \to \Lambda$ of the fibre at a $K$-rational geometric point (`trAbs`, bijective when $U_s \neq \emptyset$). It builds on the étale sheaf, compact support and proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVIII, §2 (the trace morphism) and Exposé XVII, §5 (cohomology with proper support), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, [Cycle], §2 and [Arcata] (the trace of a curve); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8 and Chapter II, §1

import Mathlib
import Definitions.hex_29.hex_65.Def_RPLib_FX_EtPBCC3_012

/-!
# The trace of compactly supported cohomology of open curves in the affine line, library file 002

Declarations of the formalization of the trace map on H^2_c of open subschemes of the affine line: the
compactification of an open U ⊆ A^1_S induced by that of A^1_S (openCpt), the forget map R^q f_! of U to
R^q f_! of A^1_S, the relative trace trOpen : R^2 f_! Λ(1) ⟶ Λ_S of U, its stalks through proper base
change, and the absolute trace trAbs : H^2_c(U_s, Λ(1)) ⟶ Λ of a fibre at a K-rational geometric point,
which is bijective when U_s is nonempty (trAbs_bijective), re-hosted declaration by declaration from the
library modules below, on top of the published étale sheaf, compact support and proper base change
libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPBC_C1_PbcCN`: S4-EtPBC-C1, part 20c: naturality of `pbcEquivC` and the `H_c` form `pbcEquivHc`
* `S4.Def_RP_EtPBC_C2_Tow`: S4-EtPBC-C2, part 2: tower maps (iterated `P^1`-bundles up to isomorphism)
* `S4.Def_RP_EtPD2_A_TrAbsA`: S4-EtPD2-A (T'), part 5a: plain-function forms of `Hmap`, `Hiso`, stalk maps and `pbcEquiv`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPBC_C1_PbcCN =====
section

/-!
# S4-EtPBC-C1, part 20c: naturality of `pbcEquivC` and the `H_c` form `pbcEquivHc`

* **`pbcEquivC_natural`**: `pbcEquivC (stalk of R^q f_!(φ) y) = H^q(ext_s (φ|X_s)) (pbcEquivC y)`;
* **`pbcEquivHc c s hg F q : (R^q f_! F)_s ≃+ H^q_c(X_s, F|X_s)`**, the named form of `rshriek_stalk`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact

universe u

set_option backward.isDefEq.respectTransparency false

section Shriek

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (s : GeomPt B)

/-- **`pbcEquivHc : (R^q f_! F)_s ≃+ H^q_c(X_s, F|X_s)`**, the named form of `rshriek_stalk`. -/
def pbcEquivHc (hg : PBCGood Λ c.fbar s) (F : EtSh Λ X) (q : ℕ) :
    ToType ((s.stalkF Λ).obj ((c.Rshriek Λ q).obj F)) ≃+
      (fibCpt c s).Hc Λ Set.univ ((pull (cptιX c s) Λ).obj F) q :=
  (pbcEquivC c s hg F q).trans
    (Hiso Λ (((fibCpt c s).ext Λ).mapIso (cutUnivIso (Λ := Λ) ((pull (cptιX c s) Λ).obj F)).symm) q)

end Shriek

end RamanujanPetersson.EtPBC.C1


end

-- ===== S4.Def_RP_EtPBC_C2_Tow =====
section

/-! # S4-EtPBC-C2, part 2: tower maps (iterated `P^1`-bundles up to isomorphism)

`IsTower K gS h` for `h : Y ⟶ S`: generated by `qV K gS : P^1_S ⟶ S`, `qV K (h ≫ gS) ≫ h` and precomposition
with isomorphisms. Tower maps are proper, have Noetherian source over a Noetherian `S`, are `PBCGood` at every
`K`-rational geometric point (`IsTower.good`), are stable under base change (`IsTower.baseChange`) and under
composition of towers (`IsTower.comp`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.Z3

section Def

end Def

section Good

end Good

section BC

end BC

section Shapes
variable (K : Type) [Field K]

/-- `A1.cptOver K gS` (`A^1_S ⊆ P^1_S`) is a tower Cpt. -/
theorem isTower_A1Over {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K)) :
    IsTower K gS (A1.cptOver K gS).fbar := IsTower.base

end Shapes

end RamanujanPetersson.EtPBC.C2


end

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

/-- `Hiso` as a plain function. -/
def HisoF {X : Scheme.{0}} {F G : EtSh Λ X} (e : F ≅ G) (n : ℕ) (x : H Λ F n) : H Λ G n := Hiso Λ e n x

theorem HisoF_bijective {X : Scheme.{0}} {F G : EtSh Λ X} (e : F ≅ G) (n : ℕ) : Function.Bijective (HisoF e n) :=
  (Hiso Λ e n).bijective

end RamanujanPetersson.EtPD2A


end


