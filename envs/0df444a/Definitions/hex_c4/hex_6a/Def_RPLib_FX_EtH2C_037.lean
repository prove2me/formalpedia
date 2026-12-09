-- Prove2me | Definitions.hex_c4.hex_6a.Def_RPLib_FX_EtH2C_037
-- name    : RPLib_FX_EtH2C_037
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:31:12.706817+00:00
-- url     : https://prove2.me/theorems/c46a4c18-29c9-5b41-81e6-12f3e48d8c39
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 037
-- statement:
--   File 037 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2C_HcCh`: S4-EtH2-C (S, part 3c-i): `H^n_c` with `H^{n+1}_c = 0` is a `CohFun`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_f6.hex_93.Def_RPLib_FX_EtH2C_015
import Definitions.hex_69.hex_2e.Def_RPLib_FX_EtH2C_016
import Definitions.hex_78.hex_5e.Def_RPLib_FX_EtH2C_030

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 037

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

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


