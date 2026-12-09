-- Prove2me | Definitions.hex_92.hex_cf.Def_RPLib_FX_EtPD2B_005
-- name    : RPLib_FX_EtPD2B_005
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T08:52:24.78933+00:00
-- url     : https://prove2.me/theorems/92cfb019-8188-547e-8552-f3565904126e
-- title:
--   H^4_c of the affine plane onto the coinvariants of the generic stalk, library file 005
-- statement:
--   File 005 of the library for the natural surjection from $H^4_c$ of the affine plane onto the coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2C_HcL`: S4-EtH2-C (S, part 3b): `hcMapU` is `Λ`-linear
--
--   **Formalization note.** One file of a library formalizing a natural surjection $c_G\colon H^4_c(\mathbb{A}^2_K, G) \twoheadrightarrow (G_{\bar\eta})_{\pi_1}$ for lisse étale sheaves $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on $\operatorname{Spec} K[x, y]$, $K$ algebraically closed, $\Lambda$ finite with $\ell^m \Lambda = 0$ and $\ell$ invertible in $K$: compact supports through $\mathbb{A}^2_K \subset (\mathbb{P}^1_K)^2$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{(\mathbb{P}^1)^2}, j_! G)$), the vanishing of $H^5_c(\mathbb{A}^2_K, -)$ through the Leray sequence of the projection to $\mathbb{A}^1_K$, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^4_c(\mathbb{A}^2_K, M) \cong M$. It builds on the published libraries `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1*`, `RPLib_FX_EtLerayHcL_*`, `RPLib_FX_EtArithA_*` and `RPLib_FX_EtPD2A_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension), Exposé XVII (cohomology with proper supports) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_c9.hex_14.Def_RPLib_FX_EtPD2B_002

/-!
# H^4_c of the affine plane onto the coinvariants of the generic stalk, library file 005

Declarations of the formalization of the natural surjection c_G : H^4_c(A^2_K, G) ->> (G_η̄)_{π₁} for lisse
étale sheaves G of Λ-modules on Spec K[x, y], K algebraically closed, Λ finite with l^m Λ = 0 and l
invertible in K: the isomorphism A^2 = A^1 ×_K (A^1 ×_K K) ≅ Spec K[x, y], the vanishing of H^5_c(A^2, -)
through the Leray sequence of the projection to A^1, the canonical quotient of G onto the constant sheaf
on the coinvariants, and the trace H^4_c(A^2, M) ≅ M, re-hosted declaration by declaration from the
library modules below, on top of the published étale sheaf, compact support, proper base change and
trace libraries RPLib_FX_EtPBC*, RPLib_FX_EtP1*, RPLib_FX_EtPBCC1..C4, RPLib_FX_EtLerayHcL_*,
RPLib_FX_EtArithA_* and RPLib_FX_EtPD2A_*. Each module contributes the declarations assigned to this
file, copied verbatim with the module's own `namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtH2C_HcL`: S4-EtH2-C (S, part 3b): `hcMapU` is `Λ`-linear
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtH2C_HcL =====
section

/-!
# S4-EtH2-C (S, part 3b): `hcMapU` is `Λ`-linear

`hcMapU_smul'` and the bundled `hcMapUL c a n : H^n_c(X, F) →ₗ[Λ] H^n_c(X, G)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA
  RamanujanPetersson.EtLin

universe u

section Smul

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

/-- `hcMapU` as a `Λ`-linear map. -/
def hcMapUL {F G : EtSh Λ X} (a : F ⟶ G) (n : ℕ) : c.Hc Λ Set.univ F n →ₗ[Λ] c.Hc Λ Set.univ G n where
  toFun := hcMapU Λ c a n
  map_add' := map_add _
  map_smul' r x := by
    rw [hcMapU_apply, hcMapU_apply]
    exact Ext.smul_comp x _ (add_zero n) r

theorem hcMapUL_apply {F G : EtSh Λ X} (a : F ⟶ G) (n : ℕ) (x : c.Hc Λ Set.univ F n) :
    hcMapUL c a n x = hcMapU Λ c a n x := rfl

end Smul

end RamanujanPetersson.EtH2C

end

end


