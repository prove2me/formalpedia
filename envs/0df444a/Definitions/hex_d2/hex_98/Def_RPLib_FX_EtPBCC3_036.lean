-- Prove2me | Definitions.hex_d2.hex_98.Def_RPLib_FX_EtPBCC3_036
-- name    : RPLib_FX_EtPBCC3_036
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-27T16:01:30.646654+00:00
-- url     : https://prove2.me/theorems/d298d2bc-1d23-5916-8979-8017d2c1f0e1
-- title:
--   Compactly supported étale cohomology of affine space with Tate twists, library file 036
-- statement:
--   File 036 of the library for compactly supported étale cohomology of affine space with Tate twists: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_P1H1`: S4-EtCompact, part 35: `H^1(P^1, Λ) = 0` and `H^1_c(A^1, Λ) = 0` (O8b, file 5)
--   * `S4.Def_RP_EtPBC_C3_A1O`: S4-EtPBC-C3, part 9: `R^2 pr_! Λ(1) ≅ Λ_S` for `pr : A^1_S ⟶ S`
--
--   **Formalization note.** One file of a library formalizing the étale cohomology with compact supports of affine space over an algebraically closed field $K$ with Tate-twisted coefficients: for $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $\Lambda(k)$ the constant sheaf $(\Lambda \otimes \mu_{\ell^m})^{\otimes k}$, $H^q_c(\mathbb{A}^{n+1}_K, \Lambda(k)) = 0$ for $q \ne 2n+2$ and $H^{2n+2}_c(\mathbb{A}^{n+1}_K, \Lambda(n+1)) \cong \Lambda$ $\Lambda$-linearly, via $R^q \mathrm{pr}_!$ of the relative affine line and induction on the dimension. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres) and Exposé XVIII, 2.9 (P. Deligne, morphisme trace), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_76.hex_64.Def_RPLib_FX_EtPBCC3_034
import Definitions.hex_3b.hex_e1.Def_RPLib_FX_EtPBCC3_035

/-!
# Compactly supported étale cohomology of affine space with Tate twists, library file 036

Declarations of the formalization of compactly supported étale cohomology of affine space over an
algebraically closed field with Tate-twisted coefficients: H^q_c(A^(n+1), Λ(k)) = 0 for q ≠ 2n+2 and
H^(2n+2)_c(A^(n+1), Λ(n+1)) ≃ Λ, Λ-linearly, re-hosted declaration by declaration from the library
modules below, on top of the proper base change libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB,
RPLib_FX_EtPBCC1 and RPLib_FX_EtPBCC2. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_P1H1`: S4-EtCompact, part 35: `H^1(P^1, Λ) = 0` and `H^1_c(A^1, Λ) = 0` (O8b, file 5)
* `S4.Def_RP_EtPBC_C3_A1O`: S4-EtPBC-C3, part 9: `R^2 pr_! Λ(1) ≅ Λ_S` for `pr : A^1_S ⟶ S`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_P1H1 =====
section

/-!
# S4-EtCompact, part 35: `H^1(P^1, Λ) = 0` and `H^1_c(A^1, Λ) = 0` (O8b, file 5)

`K` algebraically closed, `N • Λ = 0`, `N` invertible in `K`:

* **`P1.h1_subsingleton`**: `H^1(P^1_K, Λ) = 0` (two charts, `H^1(A^1_K, Λ) = 0` by Kummer theory);
* **`A1.hc_one_subsingleton`**, `A1.hc_one_eq_zero`: `H^1_c(A^1_K, Λ) = 0` (`A1.hcEquivP1One`).
-/

set_option autoImplicit false

open AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

variable (K : Type) [Field K] [IsAlgClosed K] {Λ : Type} [CommRing Λ] {N : ℕ}

/-- **`H^1_c(A^1_K, Λ) = 0`.** -/
theorem A1.hc_one_subsingleton (hN : (N : K) ≠ 0) (hΛ : (N : Λ) = 0) :
    Subsingleton ((A1.cpt K).Hc Λ Set.univ (unitSh Λ (A1 K)) 1) :=
  haveI := P1.h1_subsingleton K hN hΛ
  (A1.hcEquivP1One K Λ).toEquiv.subsingleton

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtPBC_C3_A1O =====
section

/-!
# S4-EtPBC-C3, part 9: `R^2 pr_! Λ(1) ≅ Λ_S` for `pr : A^1_S ⟶ S`

**`A1.rTr K Λ p l hl m hΛ gS`**: proper base change (`bcIsoBC` along `gS : S ⟶ Spec K`, the tower `isTower_A1`)
of the named isomorphism `A1.rTrK` on `Spec K`, with `twPull` and `pullUnit`; `A1.rUnit`: the same for `Λ`
(through `twTrivL`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtLin

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS]

/-- **`R^2 pr_! Λ(1) ≅ Λ_S`** for `pr : A^1_S ⟶ S` (`S` noetherian, locally of finite type over `K`). -/
def A1.rTr : ((A1.cptOver K gS).Rshriek Λ 2).obj (tw K Λ (l ^ m) (pullback (A1.toSpecK K) gS) 1) ≅
    unitSh Λ S :=
  haveI : LocallyOfFiniteType (gS ≫ 𝟙 (Spec (CommRingCat.of K))) := by
    rw [Category.comp_id]
    infer_instance
  ((A1.cptOver K gS).Rshriek Λ 2).mapIso (twPull K Λ (l ^ m) (pullback.fst (A1.toSpecK K) gS) 1).symm ≪≫
    (bcIsoBC K Λ p l hl m hΛ (𝟙 _) gS (A1.cpt K) (isTower_A1 K) 2 (tw K Λ (l ^ m) (A1 K) 1)).symm ≪≫
    (pull gS Λ).mapIso (A1.rTrK K Λ p l hl m hΛ) ≪≫ (pullUnit Λ gS).symm

end RamanujanPetersson.EtPBC.C3

end

end


