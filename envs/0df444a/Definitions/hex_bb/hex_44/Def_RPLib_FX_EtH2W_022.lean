-- Prove2me | Definitions.hex_bb.hex_44.Def_RPLib_FX_EtH2W_022
-- name    : RPLib_FX_EtH2W_022
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:01:01.596439+00:00
-- url     : https://prove2.me/theorems/bb447e5a-4e48-5519-bbe3-5019cba6e018
-- title:
--   H^2_c vanishing on the affine line for sheaves wild at infinity, library file 022
-- statement:
--   File 022 of the library for the vanishing of $H^2_c$ on the affine line under wild ramification at infinity: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_BdHc`: S4-EtCompact, E6d (O9c-1/2): compact supports on opens of `P¹` and the boundary stalks
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^2_c(\mathbb{A}^1_k, G) = 0$ for a lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$, when the generic stalk of $G$ has no nonzero vector fixed by the absolute wild inertia at $\infty$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), specialization maps and Galois actions on stalks, the absolute wild inertia subgroup at a closed point, and the local vanishing at $\infty$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*` and `RPLib_FX_EtArtinVan_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves) and Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, Sommes trigonométriques; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 1 (breaks and Swan conductors)

import Mathlib
import Definitions.hex_fb.hex_e1.Def_RPLib_FX_EtH2W_021

/-!
# H^2_c on the affine line under wild ramification at infinity, library file 022

Declarations of the formalization of H^2_c(A^1_k, G) = 0 for lisse étale sheaves G of Λ-modules on the
affine line over an algebraically closed field k algebraic over a finite field (l^m Λ = 0, l invertible
in k) whose generic stalk has no nonzero vector fixed by the absolute wild inertia at infinity: compact
supports through the chart of P^1, specialization and Galois action on stalks, the absolute wild inertia
subgroup, and the local vanishing at infinity, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_* and RPLib_FX_EtArtinVan_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_BdHc`: S4-EtCompact, E6d (O9c-1/2): compact supports on opens of `P¹` and the boundary stalks
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_BdHc =====
section

/-!
# S4-EtCompact, E6d (O9c-1/2): compact supports on opens of `P¹` and the boundary stalks

* `bdStkIso j G x hx`: for `x ∉ U` the boundary sheaf has the stalk of `j_* G`: `Q_x̄ ≅ (j_* G)_x̄`;
* for a nonempty open `j : U ⟶ P¹` (`k = k̄`): **`P1.hcPushEquiv`**: `H^(n+2)_c(U, G) ≃ H^(n+2)(P¹, j_* G)`,
  **`P1.hc_one_surjective`** onto `H^1(P¹, j_* G)`, and **`P1.h0BdPushEquiv`**: `H^0(P¹, Q) ≃ ∏_{s ∉ U} (j_* G)_s̄`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.BdSeq

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

end RamanujanPetersson.EtCompact.BdSeq

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact BdSeq PtSec

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

variable {U : Scheme.{0}} (j : U ⟶ P1 k) [IsOpenImmersion j]

/-- **`H^(n+2)_c(U, G) ≃ H^(n+2)(P¹, j_* G)`** for a nonempty open `U ⊆ P¹`. -/
def P1.hcPushEquiv (hη : P1.genPt k ∈ Set.range j) (G : EtSh Λ U) (n : ℕ) :
    (P1.cptOf j).Hc Λ Set.univ G (n + 2) ≃+ H Λ ((push j Λ).obj G) (n + 2) :=
  (P1.hcLshEquiv j G (n + 2)).trans (cmpEquiv (P1.bdQ_acyclic j hη G) n)

end RamanujanPetersson.EtCompact.CurveHn

end

end


