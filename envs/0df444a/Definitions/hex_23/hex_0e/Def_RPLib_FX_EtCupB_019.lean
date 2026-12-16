-- Prove2me | Definitions.hex_23.hex_0e.Def_RPLib_FX_EtCupB_019
-- name    : RPLib_FX_EtCupB_019
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T09:21:05.573522+00:00
-- url     : https://prove2.me/theorems/230e8a5a-3532-58cb-80f4-444ab51e870d
-- title:
--   Duality for the cup pairing on the affine line, library file 019
-- statement:
--   File 019 of the library for the duality of the cup product pairing on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2C_HcCh`: S4-EtH2-C (S, part 3c-i): `H^n_c` with `H^{n+1}_c = 0` is a `CohFun`
--
--   **Formalization note.** One file of a library formalizing the duality of compactly supported cohomology on the affine line for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), where $K$ is an algebraic closure of a finite field of characteristic $p$ and $\Lambda$ is a finite self-injective local ring killed by a power of a prime $\ell \ne p$. The result is that for a lisse sheaf $M$ of projective $\Lambda$-modules on $\mathbb A^1_K$ that has no invariants under the wild inertia at infinity (`EtH2W.WInf`) and whose groups $H^1_c(M)$ and $H^1_c(M^\vee)$ are finite free, the cup product pairing $H^1_c(\mathbb A^1, M) \otimes H^1_c(\mathbb A^1, M^\vee) \to \Lambda(-1)$ (`cupAbs`) is perfect (`bijective_cPair_cupAbs`). It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure and relative cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_51.hex_8a.Def_RPLib_FX_EtCupB_003
import Definitions.hex_85.hex_be.Def_RPLib_FX_EtCupB_005
import Definitions.hex_b0.hex_b6.Def_RPLib_FX_EtCupB_006
import Definitions.hex_b2.hex_98.Def_RPLib_FX_EtCupB_009
import Definitions.hex_8d.hex_2a.Def_RPLib_FX_EtCupB_012

/-!
# Duality for the cup pairing on the affine line, library file 019

Declarations of the formalization of the perfectness of the cup product pairing
H^1_c(A^1, M) tensor H^1_c(A^1, M^dual) -> Lambda(-1) for a lisse sheaf M on the affine line that is totally
wild at infinity (bijective_cPair_cupAbs), and of its relative form on A^1 x S (a4map, isIso_a4map): extension
by zero and retraction arguments, the diagonal restriction, Kuenneth and Leray comparisons and the trace,
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Kuenneth, Frobenius structure and cup pairing libraries RPLib_FX_EtPBC*,
RPLib_FX_EtArith*, RPLib_FX_Lisse2D_*, RPLib_FX_FourB_* and RPLib_FX_EtCupA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtH2C_HcCh`: S4-EtH2-C (S, part 3c-i): `H^n_c` with `H^{n+1}_c = 0` is a `CohFun`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtH2C_HcCh =====
section

/-!
# S4-EtH2-C (S, part 3c-i): `H^n_c` with `H^{n+1}_c = 0` is a `CohFun`

With `H^{n+1}_c = 0` the long exact sequence (`Def_RP_EtH2C_HcLes`) makes `H^n_c(X, -)` a `CohFun` (`hcCoh`).
Split from `Def_RP_EtH2C_HcCo` (file-size rule): `hcCoh` alone type-checks in about 30 s.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA
  RamanujanPetersson.EtLin

universe u

section Coh

variable {Λ : Type} [CommRing Λ] {X B : Scheme.{0}} {f : X ⟶ B} (c : Cpt f)

/-- **`H^n_c(X, -)` is a `CohFun`** when `H^{n+1}_c(X, -) = 0`. -/
def hcCoh (n : ℕ) (h : ∀ (F : EtSh Λ X) (e : c.Hc Λ Set.univ F (n + 1)), e = 0) : CohFun Λ (EtSh Λ X) where
  obj F := c.Hc Λ Set.univ F n
  map a := hcMapUL c a n
  map_id F x := hcMapU_id c F n x
  map_comp a b x := hcMapU_comp c a b n x
  map_add a b x := hcMapU_add c a b n x
  map_smul r a x := hcMapU_smul' c a r n x
  surj hS := hcMapU_surjective c hS n (h _)
  exact hS y hy := hcMapU_exact₂ c hS n y hy

end Coh

end RamanujanPetersson.EtH2C

end

end


