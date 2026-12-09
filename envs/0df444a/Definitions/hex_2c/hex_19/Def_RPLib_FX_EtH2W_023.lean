-- Prove2me | Definitions.hex_2c.hex_19.Def_RPLib_FX_EtH2W_023
-- name    : RPLib_FX_EtH2W_023
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:03:16.146227+00:00
-- url     : https://prove2.me/theorems/2c198a27-6f8c-5148-bb62-eae80e485745
-- title:
--   H^2_c vanishing on the affine line for sheaves wild at infinity, library file 023
-- statement:
--   File 023 of the library for the vanishing of $H^2_c$ on the affine line under wild ramification at infinity: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2W_Hc2`: S4-EtH2-W (e): `H²_c(A¹, G) = 0` from `R¹j_* G = 0`
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^2_c(\mathbb{A}^1_k, G) = 0$ for a lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$, when the generic stalk of $G$ has no nonzero vector fixed by the absolute wild inertia at $\infty$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), specialization maps and Galois actions on stalks, the absolute wild inertia subgroup at a closed point, and the local vanishing at $\infty$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*` and `RPLib_FX_EtArtinVan_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves) and Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, Sommes trigonométriques; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 1 (breaks and Swan conductors)

import Mathlib
import Definitions.hex_4f.hex_46.Def_RPLib_FX_EtArtinVan_028
import Definitions.hex_bb.hex_44.Def_RPLib_FX_EtH2W_022

/-!
# H^2_c on the affine line under wild ramification at infinity, library file 023

Declarations of the formalization of H^2_c(A^1_k, G) = 0 for lisse étale sheaves G of Λ-modules on the
affine line over an algebraically closed field k algebraic over a finite field (l^m Λ = 0, l invertible
in k) whose generic stalk has no nonzero vector fixed by the absolute wild inertia at infinity: compact
supports through the chart of P^1, specialization and Galois action on stalks, the absolute wild inertia
subgroup, and the local vanishing at infinity, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_* and RPLib_FX_EtArtinVan_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtH2W_Hc2`: S4-EtH2-W (e): `H²_c(A¹, G) = 0` from `R¹j_* G = 0`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtH2W_Hc2 =====
section

/-!
# S4-EtH2-W (e): `H²_c(A¹, G) = 0` from `R¹j_* G = 0`

`k` an algebraic closure of a finite field, `l^m Λ = 0` with `l` invertible in `k`, `j = chartA1 k : A¹ ⟶ P¹`,
`G` lisse on `A¹`.
* **`hc2_eq_zero_of_epi`**: if `j_* I ⟶ j_* (I/G)` is an epimorphism (`I = Injective.under G`, i.e. `R¹j_* G = 0`)
  then `H²_c(A¹, G) = 0`: `H²_c(A¹, G) ≃ H²(P¹, j_* G)` (`P1.hcPushEquiv`), and `H²(P¹, j_* G) = 0` by the Leray step
  `H_push_two_eq_zero_of_epi` with `H²(A¹, G) = 0` (S4-EtArtinVan O3-LISSE).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (Fp : Type) [Field Fp] [Fintype Fp] (k : Type) [Field k] [IsAlgClosed k] [Algebra Fp k]
  [Algebra.IsAlgebraic Fp k] {Λ : Type} [CommRing Λ] (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0) (m : ℕ)
  (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include Fp hl hΛ in
/-- **`H²_c(A¹, G) = 0`** for `G` lisse when `R¹j_* G = 0` (`j_* I ⟶ j_* (I/G)` epi). -/
theorem hc2_eq_zero_of_epi (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G)
    (hepi : Epi (LerayG.pushπ (push (chartA1 k) Λ) G)) (e : (A1.cpt k).Hc Λ Set.univ G 2) : e = 0 := by
  let h := CurveHn.P1.hcPushEquiv (chartA1 k) (CurveHn.P1.genPt_mem_range (j := chartA1 k)) G 0
  let e' : (CurveHn.P1.cptOf (chartA1 k)).Hc Λ Set.univ G (0 + 2) := e
  have : e' = 0 := by
    apply h.injective
    rw [map_zero]
    exact H_push_two_eq_zero_of_epi G (EtArtinVan.Lisse.H_two_eq_zero_of_lisse Fp k l hl m hΛ G hG) hepi _
  exact this

end RamanujanPetersson.EtH2W

end

end


