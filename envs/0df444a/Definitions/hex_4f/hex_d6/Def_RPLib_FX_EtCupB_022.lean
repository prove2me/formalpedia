-- Prove2me | Definitions.hex_4f.hex_d6.Def_RPLib_FX_EtCupB_022
-- name    : RPLib_FX_EtCupB_022
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T10:36:08.429257+00:00
-- url     : https://prove2.me/theorems/4fd6018e-0ec1-5b01-a514-3fb87ac80a38
-- title:
--   Duality for the cup pairing on the affine line, library file 022
-- statement:
--   File 022 of the library for the duality of the cup product pairing on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2C_HcCo`: S4-EtH2-C (S, part 3c): `H^n_c` with `H^{n+1}_c = 0` is a `CohFun`; `H²_c(A¹, -)` on constant sheaves
--   * `S4.Def_RP_EtH2C_IsoA`: S4-EtH2-C (S, part 5a): `H³_c(A¹) = 0`, `hc2Equiv`, the trace `trA1 : H²_c(A¹, Λ) ≃ₗ Λ`
--   * `S4.Def_RP_EtH2C_IsoN2`: S4-EtH2-C (S, part 6b): **`c_G` and `H2cCoinv` are natural in `G`**
--
--   **Formalization note.** One file of a library formalizing the duality of compactly supported cohomology on the affine line for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), where $K$ is an algebraic closure of a finite field of characteristic $p$ and $\Lambda$ is a finite self-injective local ring killed by a power of a prime $\ell \ne p$. The result is that for a lisse sheaf $M$ of projective $\Lambda$-modules on $\mathbb A^1_K$ that has no invariants under the wild inertia at infinity (`EtH2W.WInf`) and whose groups $H^1_c(M)$ and $H^1_c(M^\vee)$ are finite free, the cup product pairing $H^1_c(\mathbb A^1, M) \otimes H^1_c(\mathbb A^1, M^\vee) \to \Lambda(-1)$ (`cupAbs`) is perfect (`bijective_cPair_cupAbs`). It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure and relative cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_1d.hex_c9.Def_RPLib_FX_EtCupB_016
import Definitions.hex_23.hex_0e.Def_RPLib_FX_EtCupB_019

/-!
# Duality for the cup pairing on the affine line, library file 022

Declarations of the formalization of the perfectness of the cup product pairing
H^1_c(A^1, M) tensor H^1_c(A^1, M^dual) -> Lambda(-1) for a lisse sheaf M on the affine line that is totally
wild at infinity (bijective_cPair_cupAbs), and of its relative form on A^1 x S (a4map, isIso_a4map): extension
by zero and retraction arguments, the diagonal restriction, Kuenneth and Leray comparisons and the trace,
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Kuenneth, Frobenius structure and cup pairing libraries RPLib_FX_EtPBC*,
RPLib_FX_EtArith*, RPLib_FX_Lisse2D_*, RPLib_FX_FourB_* and RPLib_FX_EtCupA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtH2C_HcCo`: S4-EtH2-C (S, part 3c): `H^n_c` with `H^{n+1}_c = 0` is a `CohFun`; `H²_c(A¹, -)` on constant sheaves
* `S4.Def_RP_EtH2C_IsoA`: S4-EtH2-C (S, part 5a): `H³_c(A¹) = 0`, `hc2Equiv`, the trace `trA1 : H²_c(A¹, Λ) ≃ₗ Λ`
* `S4.Def_RP_EtH2C_IsoN2`: S4-EtH2-C (S, part 6b): **`c_G` and `H2cCoinv` are natural in `G`**
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtH2C_HcCo =====
section

/-!
# S4-EtH2-C (S, part 3c): `H^n_c` with `H^{n+1}_c = 0` is a `CohFun`; `H²_c(A¹, -)` on constant sheaves

`H^n_c(X, -)` is a `CohFun` (`hcCoh`, `Def_RP_EtH2C_HcCh`) when `H^{n+1}_c = 0`, and
**`hc2Fun k h3 : HcFun Λ`**, `M ↦ H²_c(A¹, M)`, is `hcCoh ∘ cS`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA
  RamanujanPetersson.EtLin

universe u

section A1

variable (k : Type) [Field k] {Λ : Type} [CommRing Λ]

/-- **`H²_c(A¹, -)` on constant sheaves** as an `HcFun` (`h3`: `H³_c(A¹, -) = 0`). -/
def hc2Fun (h3 : ∀ (F : EtSh Λ (A1 k)) (e : (A1.cpt k).Hc Λ Set.univ F 3), e = 0) : HcFun Λ :=
  (hcCoh (A1.cpt k) 2 h3).toHcFun (cS k Λ)

theorem hc2Fun_map (h3 : ∀ (F : EtSh Λ (A1 k)) (e : (A1.cpt k).Hc Λ Set.univ F 3), e = 0)
    {M N : ModuleCat.{0} Λ} (g : M ⟶ N) (x : (hc2Fun k h3).obj M) :
    (hc2Fun k h3).map g x = hcMapU Λ (A1.cpt k) ((cS k Λ).map g) 2 x := rfl

end A1

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_IsoA =====
section

/-!
# S4-EtH2-C (S, part 5a): `H³_c(A¹) = 0`, `hc2Equiv`, the trace `trA1 : H²_c(A¹, Λ) ≃ₗ Λ`
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA

section Geo

variable (k : Type) [Field k] [IsAlgClosed k] (FK : Type) [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK] {Λ : Type} [CommRing Λ]

/-- `(hc2Fun k h3).obj M` is `H²_c(A¹, cS M)` (definitionally), as a named equivalence: later steps use it
instead of unfolding `hc2Fun` in the kernel. -/
def hc2Equiv (h3 : ∀ (F : EtSh Λ (A1 k)) (e : (A1.cpt k).Hc Λ Set.univ F 3), e = 0) (M : ModuleCat.{0} Λ) :
    (hc2Fun k h3).obj M ≃ₗ[Λ] (A1.cpt k).Hc Λ Set.univ ((cS k Λ).obj M) 2 :=
  LinearEquiv.refl Λ _

end Geo

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_IsoN2 =====
section

/-!
# S4-EtH2-C (S, part 6b): **`c_G` and `H2cCoinv` are natural in `G`**

For `φ : G ⟶ G'` between lisse sheaves on `A¹_k`: `c_{G'} ∘ H²_c(φ) = φ_* ∘ c_G` (`cG_natural`), from
`qG_natural`, functoriality of `H²_c` (`hcMapU_comp`), `hc2Equiv_map` and the naturality of the Eilenberg-Watts
map (`HcFun.iota_natural`); hence the same for `H2cCoinv` (`H2cCoinv_natural`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtPi1Geo RamanujanPetersson.PerfectCx CurveCoh RamanujanPetersson.Places
  RamanujanPetersson.EtArithA

section Geo

variable (k : Type) [Field k] [IsAlgClosed k] (FK : Type) [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK] {Λ : Type} [CommRing Λ]

/-- `hc2Equiv` carries `hc2Fun.map g` to `H²_c(A¹, g_X)`. -/
theorem hc2Equiv_map (h3 : ∀ (F : EtSh Λ (A1 k)) (e : (A1.cpt k).Hc Λ Set.univ F 3), e = 0)
    {M N : ModuleCat.{0} Λ} (g : M ⟶ N) (z : (hc2Fun k h3).obj M) :
    hc2Equiv k h3 N ((hc2Fun k h3).map g z) = hcMapU Λ (A1.cpt k) ((cS k Λ).map g) 2 (hc2Equiv k h3 M z) :=
  hc2Fun_map k h3 g z

end Geo

section Arith

end Arith

end RamanujanPetersson.EtH2C

end

end


