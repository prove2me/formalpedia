-- Prove2me | Definitions.hex_a7.hex_cc.Def_RPLib_FX_EtPD2A_005
-- name    : RPLib_FX_EtPD2A_005
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:38:20.907542+00:00
-- url     : https://prove2.me/theorems/a7cc7ffc-7a85-5525-9a95-3dab178904b0
-- title:
--   Trace on compactly supported cohomology of open curves in the affine line, library file 005
-- statement:
--   File 005 of the library for the trace on compactly supported cohomology of open curves in the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPD2_A_TrAbsA`: S4-EtPD2-A (T'), part 5a: plain-function forms of `Hmap`, `Hiso`, stalk maps and `pbcEquiv`
--   * `S4.Def_RP_EtPD2_A_TrAbsC`: S4-EtPD2-A (T'), part 5b: `pbcEquivC` and `pbcEquivHc` as plain functions
--   * `S4.Def_RP_EtPD2_A_TrAbsG`: S4-EtPD2-A (T'), part 5c: the stalk of `R^q f_!(α) ≫ rForget q` on fibres
--   * `S4.Def_RP_EtPD2_A_TrAbsB`: S4-EtPD2-A (T'), part 5b: the stalk of the relative trace is the absolute trace of the fibre
--
--   **Formalization note.** One file of a library formalizing the trace map on compactly supported étale cohomology of open subschemes of the affine line, for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; $\Lambda$ finite noetherian with $\ell^m \Lambda = 0$, $\ell$ invertible in the algebraically closed base field $K$). For an open immersion $U \to \mathbb{A}^1_S$ ($S$ noetherian of finite type over $K$): the compactification of $U \to S$ induced by that of $\mathbb{A}^1_S$ (`openCpt`), the forget map $R^q f_{U!} \to R^q f_!$ (`rForget`), the relative trace $R^2 f_{U!}\Lambda(1) \to \Lambda_S$ (`trOpen`), its stalks through proper base change (`pbcHcF`), and the absolute trace $H^2_c(U_s, \Lambda(1)) \to \Lambda$ of the fibre at a $K$-rational geometric point (`trAbs`, bijective when $U_s \neq \emptyset$). It builds on the étale sheaf, compact support and proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVIII, §2 (the trace morphism) and Exposé XVII, §5 (cohomology with proper support), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, [Cycle], §2 and [Arcata] (the trace of a curve); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8 and Chapter II, §1

import Mathlib
import Definitions.hex_d2.hex_98.Def_RPLib_FX_EtPBCC3_036
import Definitions.hex_d4.hex_f0.Def_RPLib_FX_EtPD2A_001
import Definitions.hex_a1.hex_21.Def_RPLib_FX_EtPD2A_002
import Definitions.hex_84.hex_91.Def_RPLib_FX_EtPD2A_003

/-!
# The trace of compactly supported cohomology of open curves in the affine line, library file 005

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
* `S4.Def_RP_EtPD2_A_TrAbsC`: S4-EtPD2-A (T'), part 5b: `pbcEquivC` and `pbcEquivHc` as plain functions
* `S4.Def_RP_EtPD2_A_TrAbsG`: S4-EtPD2-A (T'), part 5c: the stalk of `R^q f_!(α) ≫ rForget q` on fibres
* `S4.Def_RP_EtPD2_A_TrAbsB`: S4-EtPD2-A (T'), part 5b: the stalk of the relative trace is the absolute trace of the fibre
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

theorem pbcF_natural {P : Scheme.{0}} (g : P ⟶ B) [UniversallyClosed g] (hg : PBCGood Λ g s) {F F' : EtSh Λ P}
    (φ : F ⟶ F') (q : ℕ) (y : (s.stalkF Λ).obj (((push g Λ).rightDerived q).obj F)) :
    pbcF s g hg F' q (stk s (((push g Λ).rightDerived q).map φ) y) =
      HmapF ((pull (fibι g s) Λ).map φ) q (pbcF s g hg F q y) :=
  pbcEquiv_natural g s hg φ q y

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

/-- `pbcEquivC` as a plain function: `pbcEquiv`, then `Hiso` of `extFib`. -/
def pbcCF (hg : PBCGood Λ c.fbar s) (F : EtSh Λ X) (q : ℕ) (y : (s.stalkF Λ).obj ((c.Rshriek Λ q).obj F)) :
    H Λ (((fibCpt c s).ext Λ).obj ((pull (cptιX c s) Λ).obj F)) q :=
  HisoF (extFib c s F) q (pbcF s c.fbar hg ((c.ext Λ).obj F) q y)

/-- `pbcEquivHc` as a plain function: `pbcCF`, then `Hiso` of `cutUnivIso`. -/
def pbcHcF (hg : PBCGood Λ c.fbar s) (F : EtSh Λ X) (q : ℕ) (y : (s.stalkF Λ).obj ((c.Rshriek Λ q).obj F)) :
    (fibCpt c s).Hc Λ Set.univ ((pull (cptιX c s) Λ).obj F) q :=
  HisoF (((fibCpt c s).ext Λ).mapIso (cutUnivIso ((pull (cptιX c s) Λ).obj F)).symm) q (pbcCF c s hg F q y)

end Shriek

end RamanujanPetersson.EtPD2A


end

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

variable {Λ : Type} [CommRing Λ] {X B : Scheme.{0}} {f : X ⟶ B} (c : Cpt f) (s : GeomPt B)

theorem pbcHcF_bijective (hg : PBCGood Λ c.fbar s) (F : EtSh Λ X) (q : ℕ) :
    Function.Bijective (pbcHcF c s hg F q) :=
  (HisoF_bijective _ q).comp ((HisoF_bijective (extFib c s F) q).comp (pbcF_bijective s c.fbar hg _ q))

/-- **`pbcEquivHc` as an equivalence of types** `(R^q f_! F)_s ≃ H^q_c(X_s, F|X_s)`. -/
def pbcHcEquiv (hg : PBCGood Λ c.fbar s) (F : EtSh Λ X) (q : ℕ) :
    (s.stalkF Λ).obj ((c.Rshriek Λ q).obj F) ≃ (fibCpt c s).Hc Λ Set.univ ((pull (cptιX c s) Λ).obj F) q :=
  Equiv.ofBijective (pbcHcF c s hg F q) (pbcHcF_bijective c s hg F q)

/-- The inverse of `pbcHcF`. -/
def pbcHcSymmF (hg : PBCGood Λ c.fbar s) (F : EtSh Λ X) (q : ℕ)
    (x : (fibCpt c s).Hc Λ Set.univ ((pull (cptιX c s) Λ).obj F) q) : (s.stalkF Λ).obj ((c.Rshriek Λ q).obj F) :=
  (pbcHcEquiv c s hg F q).symm x

theorem pbcHcSymmF_pbcHcF (hg : PBCGood Λ c.fbar s) (F : EtSh Λ X) (q : ℕ)
    (y : (s.stalkF Λ).obj ((c.Rshriek Λ q).obj F)) : pbcHcSymmF c s hg F q (pbcHcF c s hg F q y) = y :=
  (pbcHcEquiv c s hg F q).symm_apply_apply y

theorem pbcHcF_pbcHcSymmF (hg : PBCGood Λ c.fbar s) (F : EtSh Λ X) (q : ℕ)
    (x : (fibCpt c s).Hc Λ Set.univ ((pull (cptιX c s) Λ).obj F) q) : pbcHcF c s hg F q (pbcHcSymmF c s hg F q x) = x :=
  (pbcHcEquiv c s hg F q).apply_symm_apply x

theorem pbcHcSymmF_bijective (hg : PBCGood Λ c.fbar s) (F : EtSh Λ X) (q : ℕ) :
    Function.Bijective (pbcHcSymmF c s hg F q) :=
  (pbcHcEquiv c s hg F q).symm.bijective

end Shriek

section Gen

end Gen

end RamanujanPetersson.EtPD2A


end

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

/-- **The trace of the fibre `A^1_s`**: `H^2_c(A^1_s, Λ(1)) ⟶ Λ`, the stalk of S4-EtPBC-C3's `A1.rTr` through
`pbcHcF`, then `(Λ_S)_s ≅ Λ`. -/
def trFib (x : (fibCpt (A1.cptOver K gS) s).Hc Λ Set.univ
    ((pull (cptιX (A1.cptOver K gS) s) Λ).obj (tw K Λ (l ^ m) (pullback (A1.toSpecK K) gS) 1)) 2) : Λ :=
  unitStalkEquiv Λ s (stk s (A1.rTr K Λ p l hl m hΛ gS).hom
    (pbcHcSymmF (A1.cptOver K gS) s (IsTower.good K Λ p l hl m hΛ gS s (isTower_A1Over K gS)) _ 2 x))

end RamanujanPetersson.EtPD2A


end


