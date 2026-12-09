-- Prove2me | Definitions.hex_b3.hex_a8.Def_RPLib_FX_EtH2W_024
-- name    : RPLib_FX_EtH2W_024
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:06:01.021871+00:00
-- url     : https://prove2.me/theorems/b3a83f7a-7039-55dd-a385-9e92b92e9c05
-- title:
--   H^2_c vanishing on the affine line for sheaves wild at infinity, library file 024
-- statement:
--   File 024 of the library for the vanishing of $H^2_c$ on the affine line under wild ramification at infinity: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2W_Bdry`: S4-EtH2-W (d)+(e): `H²_c(A¹, G) = 0` from the local condition at `∞` on the chart
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^2_c(\mathbb{A}^1_k, G) = 0$ for a lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$, when the generic stalk of $G$ has no nonzero vector fixed by the absolute wild inertia at $\infty$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), specialization maps and Galois actions on stalks, the absolute wild inertia subgroup at a closed point, and the local vanishing at $\infty$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*` and `RPLib_FX_EtArtinVan_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves) and Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, Sommes trigonométriques; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 1 (breaks and Swan conductors)

import Mathlib
import Definitions.hex_2c.hex_19.Def_RPLib_FX_EtH2W_023

/-!
# H^2_c on the affine line under wild ramification at infinity, library file 024

Declarations of the formalization of H^2_c(A^1_k, G) = 0 for lisse étale sheaves G of Λ-modules on the
affine line over an algebraically closed field k algebraic over a finite field (l^m Λ = 0, l invertible
in k) whose generic stalk has no nonzero vector fixed by the absolute wild inertia at infinity: compact
supports through the chart of P^1, specialization and Galois action on stalks, the absolute wild inertia
subgroup, and the local vanishing at infinity, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_* and RPLib_FX_EtArtinVan_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtH2W_Bdry`: S4-EtH2-W (d)+(e): `H²_c(A¹, G) = 0` from the local condition at `∞` on the chart
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtH2W_Bdry =====
section

/-!
# S4-EtH2-W (d)+(e): `H²_c(A¹, G) = 0` from the local condition at `∞` on the chart

`k` an algebraic closure of a finite field, `l^m Λ = 0` with `l` invertible in `k`, `j = chartA1 k`, `G` lisse on
`A¹`. Write `c∞ = p1Chart k ∞ : A¹ ⟶ P¹` (the chart at infinity), `t∞ = p1Pt k ∞` (its origin),
`j' = fst : A¹ ×_{P¹} A¹ ⟶ A¹` and `i = snd` (the punctured chart).
* **`hc2_eq_zero_of_chart`**: if the stalk map at `t∞` of `j'_* i^*(I ⟶ I/G)` is epi then `H²_c(A¹, G) = 0`
  (`epi_pushπ_of_bdry`: the boundary of `j` is `{∞}` (`P1.mem_range_chartA1_iff`); `epi_stalk_push_of_chart`;
  `hc2_eq_zero_of_epi`).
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
/-- **`H²_c(A¹, G) = 0`** for `G` lisse under the local condition at `∞`. -/
theorem hc2_eq_zero_of_locInf (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) (hloc : LocInf k G)
    (e : (A1.cpt k).Hc Λ Set.univ G 2) : e = 0 :=
  hc2_eq_zero_of_epi Fp k l hl m hΛ G hG (epi_pushπ_of_locInf k G hloc) e

end RamanujanPetersson.EtH2W

end

end


