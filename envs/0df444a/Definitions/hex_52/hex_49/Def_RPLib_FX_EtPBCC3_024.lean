-- Prove2me | Definitions.hex_52.hex_49.Def_RPLib_FX_EtPBCC3_024
-- name    : RPLib_FX_EtPBCC3_024
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-27T11:37:02.007941+00:00
-- url     : https://prove2.me/theorems/5249ef86-9a23-5977-b5d8-6a0769adc5c1
-- title:
--   Compactly supported étale cohomology of affine space with Tate twists, library file 024
-- statement:
--   File 024 of the library for compactly supported étale cohomology of affine space with Tate twists: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_Pres`: S4-EtCompact, part 8: presentations and the set-indexed `H^*_c`
--   * `S4.Def_RP_EtPBC_C3_BcA`: S4-EtPBC-C3, part 6: proper base change for `Cpt.baseChange` (tower compactifications)
--
--   **Formalization note.** One file of a library formalizing the étale cohomology with compact supports of affine space over an algebraically closed field $K$ with Tate-twisted coefficients: for $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $\Lambda(k)$ the constant sheaf $(\Lambda \otimes \mu_{\ell^m})^{\otimes k}$, $H^q_c(\mathbb{A}^{n+1}_K, \Lambda(k)) = 0$ for $q \ne 2n+2$ and $H^{2n+2}_c(\mathbb{A}^{n+1}_K, \Lambda(n+1)) \cong \Lambda$ $\Lambda$-linearly, via $R^q \mathrm{pr}_!$ of the relative affine line and induction on the dimension. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres) and Exposé XVIII, 2.9 (P. Deligne, morphisme trace), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_a1.hex_dc.Def_RPLib_FX_EtPBCC2_004
import Definitions.hex_ac.hex_8f.Def_RPLib_FX_EtPBCC3_007
import Definitions.hex_74.hex_52.Def_RPLib_FX_EtPBCC3_020
import Definitions.hex_d6.hex_a5.Def_RPLib_FX_EtPBCC3_021

/-!
# Compactly supported étale cohomology of affine space with Tate twists, library file 024

Declarations of the formalization of compactly supported étale cohomology of affine space over an
algebraically closed field with Tate-twisted coefficients: H^q_c(A^(n+1), Λ(k)) = 0 for q ≠ 2n+2 and
H^(2n+2)_c(A^(n+1), Λ(n+1)) ≃ Λ, Λ-linearly, re-hosted declaration by declaration from the library
modules below, on top of the proper base change libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB,
RPLib_FX_EtPBCC1 and RPLib_FX_EtPBCC2. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_Pres`: S4-EtCompact, part 8: presentations and the set-indexed `H^*_c`
* `S4.Def_RP_EtPBC_C3_BcA`: S4-EtPBC-C3, part 6: proper base change for `Cpt.baseChange` (tower compactifications)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_Pres =====
section

/-!
# S4-EtCompact, part 8: presentations and the set-indexed `H^*_c`

`cutWV W V F` only depends on the locally closed set `W ∩ Vᶜ` (up to a canonical chain of stalkwise
isomorphisms). So `HcSet S F n := H^n(X, cut S F)` (`cut` from `Def_RP_EtSheaves_CutSet`, which is
`cutWV (cutOpen S) (cutCompl S)`) is computed by any presentation `S = W ∩ Vᶜ`, and the excision
long exact sequence holds for every locally closed `S` and open `O`:
`… → H^n_c(S ∩ O) → H^n_c(S) → H^n_c(S \ O) → H^(n+1)_c(S ∩ O) → …` (E0Probe P2 in subset form).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

section Pres

end Pres

section HcSet

end HcSet

section SetExc

variable (F : EtSh Λ X) {S : Set X} (hS : IsLocallyClosed S) (O : X.Opens)

/-- **Excision (sets), exactness at `H^n_c(S \ O)`.** -/
theorem resC_bdSet_exact (n : ℕ) : Function.Exact (resC F hS O n) (bdSet F hS O n) :=
  exact_conj (hcSetEquiv F (wvSet_cut hS) n) (hcSetEquiv F (wvSet_Z hS O) n)
    (hcSetEquiv F (wvSet_U hS O) (n + 1)) (exc_exact₃ (cutOpen S) le_sup_left F n)

end SetExc

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtPBC_C3_BcA =====
section

/-!
# S4-EtPBC-C3, part 6: proper base change for `Cpt.baseChange` (tower compactifications)

* `isPb_bcX`, **`bcItIso c g : CptIso (c.baseChange g) (itCpt c g)`**: the two base changes of a compactification
  (`Def_RP_EtCompact_BC` and the iterated one of `Def_RP_EtPBC_C1_Mor`) agree;
* **`bcIsoBC`**: `g^* R^q f_! F ≅ R^q (f')_! (g'^* F)` for `c.baseChange g` (tower `c`; `bcMorIso` then `cptTr`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtLeray

universe u

section BcIt

end BcIt

section Bc

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S S' : Scheme.{0}} [IsNoetherian S] [IsNoetherian S']
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] (g : S' ⟶ S) [LocallyOfFiniteType (g ≫ gS)]

/-- **Proper base change for `c.baseChange g`** (tower `c`): `g^* R^q f_! F ≅ R^q f'_! (g'^* F)`. -/
def bcIsoBC {X : Scheme.{0}} {f : X ⟶ S} (c : Cpt f) (hc : IsTower K gS c.fbar) (q : ℕ) (F : EtSh Λ X) :
    (pull g Λ).obj ((c.Rshriek Λ q).obj F) ≅ ((c.baseChange g).Rshriek Λ q).obj ((pull (pullback.fst f g) Λ).obj F) :=
  bcMorIso K Λ p l hl m hΛ gS g c hc q F ≪≫ ((pullIdIso Λ S').app _).symm ≪≫
    (cptTr (bcItIso c g) Λ q).app ((pull (itgX c g) Λ).obj F) ≪≫
    ((c.baseChange g).Rshriek Λ q).mapIso (((pullCompIso Λ (bcItIso c g).eX.hom (itgX c g)).app F).symm ≪≫
      (pullCongr Λ (bcItIso_eX_comp c g)).app F)

end Bc

end RamanujanPetersson.EtPBC.C3

end

end


