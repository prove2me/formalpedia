-- Prove2me | Definitions.hex_fb.hex_e1.Def_RPLib_FX_EtH2W_021
-- name    : RPLib_FX_EtH2W_021
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:59:33.237493+00:00
-- url     : https://prove2.me/theorems/fbe10592-362b-5f26-bd3c-71653a9c0e02
-- title:
--   H^2_c vanishing on the affine line for sheaves wild at infinity, library file 021
-- statement:
--   File 021 of the library for the vanishing of $H^2_c$ on the affine line under wild ramification at infinity: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_BdCmp`: S4-EtCompact, E6b (O9c-1): injectivity and surjectivity in degrees >= 1 of `H^n(X, j_! G) → H^n(X, j_* G)`
--   * `S4.Def_RP_EtCompact_BdP1`: S4-EtCompact, E6c (O9c-1): the boundary sheaf on `P¹` and the compactification `P1.cptOf j`
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^2_c(\mathbb{A}^1_k, G) = 0$ for a lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$, when the generic stalk of $G$ has no nonzero vector fixed by the absolute wild inertia at $\infty$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), specialization maps and Galois actions on stalks, the absolute wild inertia subgroup at a closed point, and the local vanishing at $\infty$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*` and `RPLib_FX_EtArtinVan_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves) and Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, Sommes trigonométriques; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 1 (breaks and Swan conductors)

import Mathlib
import Definitions.hex_92.hex_e0.Def_RPLib_FX_EtH2W_019
import Definitions.hex_16.hex_bd.Def_RPLib_FX_EtH2W_020

/-!
# H^2_c on the affine line under wild ramification at infinity, library file 021

Declarations of the formalization of H^2_c(A^1_k, G) = 0 for lisse étale sheaves G of Λ-modules on the
affine line over an algebraically closed field k algebraic over a finite field (l^m Λ = 0, l invertible
in k) whose generic stalk has no nonzero vector fixed by the absolute wild inertia at infinity: compact
supports through the chart of P^1, specialization and Galois action on stalks, the absolute wild inertia
subgroup, and the local vanishing at infinity, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_* and RPLib_FX_EtArtinVan_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_BdCmp`: S4-EtCompact, E6b (O9c-1): injectivity and surjectivity in degrees >= 1 of `H^n(X, j_! G) → H^n(X, j_* G)`
* `S4.Def_RP_EtCompact_BdP1`: S4-EtCompact, E6c (O9c-1): the boundary sheaf on `P¹` and the compactification `P1.cptOf j`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_BdCmp =====
section

/-!
# S4-EtCompact, E6b (O9c-1): injectivity and surjectivity in degrees >= 1 of `H^n(X, j_! G) → H^n(X, j_* G)`

* when `H^(m+1)(X, Q) = 0` for all `m`: **`cmp_surjective`** (degree `n + 1`), `cmp_injective` and **`cmpEquiv`**
  (degree `n + 2`).

(`cmp_injective_zero` and `h0Push` moved to `Def_RP_EtCompact_BdH0` in s36 to keep this file under the 150 user-s limit.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.BdSeq

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

section Acyclic

variable {j} {G : EtSh Λ U} (hQ : ∀ (m : ℕ) (e : H Λ (bdQ j G) (m + 1)), e = 0)

include hQ

/-- **`H^(n+2)(X, j_! G) ≃ H^(n+2)(X, j_* G)`** when `Q` is acyclic. -/
def cmpEquiv (n : ℕ) : H Λ ((lsh j Λ).obj G) (n + 2) ≃+ H Λ ((push j Λ).obj G) (n + 2) :=
  AddEquiv.ofBijective (cmp j G (n + 2)) ⟨cmp_injective hQ n, cmp_surjective hQ (n + 1)⟩

end Acyclic

end RamanujanPetersson.EtCompact.BdSeq

end

end

-- ===== S4.Def_RP_EtCompact_BdP1 =====
section

/-!
# S4-EtCompact, E6c (O9c-1): the boundary sheaf on `P¹` and the compactification `P1.cptOf j`

For a nonempty open `j : U ⟶ P¹` (`k = k̄`): `P1.genPt_mem_range`, `P1.isZero_bdQ` (the boundary sheaf
`Q = coker (j_! G → j_* G)` has zero generic stalk), **`P1.bdQ_acyclic`** (`H^(m+1)(P¹, Q) = 0`), the
compactification **`P1.cptOf j`** (`Z = P = P¹`) and **`P1.hcLshEquiv`**: `H^n_c(U, G) ≃ H^n(P¹, j_! G)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact BdSeq

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

variable {k} {U : Scheme.{0}} (j : U ⟶ P1 k) [IsOpenImmersion j]

/-- **`H^(m+1)(P¹, Q) = 0`**. -/
theorem P1.bdQ_acyclic (hη : P1.genPt k ∈ Set.range j) (G : EtSh Λ U) :
    ∀ (m : ℕ) (e : H Λ (bdQ j G) (m + 1)), e = 0 :=
  P1.H_closed k _ (P1.isZero_bdQ j hη G)

end RamanujanPetersson.EtCompact.CurveHn

end

end


