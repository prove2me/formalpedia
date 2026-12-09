-- Prove2me | Definitions.hex_fb.hex_f1.Def_RPLib_FX_EtArtinVan_018
-- name    : RPLib_FX_EtArtinVan_018
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T06:21:31.127773+00:00
-- url     : https://prove2.me/theorems/fbf189cf-1e45-5d33-bd5d-0ed28bd03ef6
-- title:
--   Artin vanishing for lisse étale sheaves on the affine line, library file 018
-- statement:
--   File 018 of the library for Artin vanishing of lisse étale sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArtinVan_FinH2`: S4-EtArtinVan, O3-LISSE (b3'): cohomology along a finite etale Galois cover
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^n(\mathbb{A}^1_k, G) = 0$ for $n \ge 2$ and $G$ a lisse étale sheaf of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`; $H^n = \operatorname{Ext}^n(\Lambda_X, G)$), $k$ an algebraic closure of a finite field and $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$: Galois covers and the sheaves $F_V$ attached to representations, cohomology of finite étale pushforwards, $H^2(\operatorname{Spec} B, \Lambda) = 0$ for Dedekind $B$ with $\ell$-divisible class group, and the $\ell$-divisibility of the class group of the integral closure of $k[X]$ in a finite separable extension of $k(X)$. It builds on the curve and Jacobian libraries (`RPLib_F2_*`, `RPLib_FX_GOSC_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, Arcata (cohomology of curves); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_8a.hex_3c.Def_RPLib_FX_EtArtinVan_031

/-!
# Artin vanishing for lisse étale sheaves on the affine line, library file 018

Declarations of the formalization of H^n(A^1_k, G) = 0 (n >= 2) for lisse étale sheaves G of Λ-modules
on the affine line over an algebraic closure k of a finite field (l^m Λ = 0, l invertible in k): Galois
covers and induced sheaves F_V, finite étale pushforward, H^2 of Dedekind schemes with l-divisible class
group, and the l-divisibility of class groups of integral closures of k[X], re-hosted declaration by
declaration from the library modules below, on top of the curve and Jacobian libraries RPLib_F2_* and
RPLib_FX_GOSC_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArtinVan_FinH2`: S4-EtArtinVan, O3-LISSE (b3'): cohomology along a finite etale Galois cover
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArtinVan_FinH2 =====
section

/-!
# S4-EtArtinVan, O3-LISSE (b3'): cohomology along a finite etale Galois cover

**`finH`**: `H^n(X, π_* G) ≃ H^n(Y, G)` for a Galois cover `π : Y → X` (`π_*` exact, `π^* ⊣ π_*`, `π^* Λ_X = Λ_Y`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.EtShap

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)

variable (Λ : Type) [CommRing Λ]

/-- **Finite etale pushforward**: `H^n(X, π_* G) ≃ H^n(Y, G)`. -/
def finH (G : EtSh Λ (SY C)) (n : ℕ) : H Λ ((push (pr C) Λ).obj G) n ≃+ H Λ G n :=
  haveI := push_pr_preservesFiniteColimits C Λ
  (extAdjEquiv (pullAdj (pr C) Λ) (unitSh Λ (SX A)) G n).symm.trans
    (extIsoLeft (pullConst Λ (pr C) (ModuleCat.of Λ Λ)).symm G n)

end RamanujanPetersson.EtArtinVan.Lisse

end

end


