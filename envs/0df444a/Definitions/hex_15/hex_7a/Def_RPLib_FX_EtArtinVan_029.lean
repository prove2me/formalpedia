-- Prove2me | Definitions.hex_15.hex_7a.Def_RPLib_FX_EtArtinVan_029
-- name    : RPLib_FX_EtArtinVan_029
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T07:03:38.721078+00:00
-- url     : https://prove2.me/theorems/157a1b08-407d-5ee5-8002-875f7b903294
-- title:
--   Artin vanishing for lisse étale sheaves on the affine line, library file 029
-- statement:
--   File 029 of the library for Artin vanishing of lisse étale sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArtinVan_Lisse2`: S4-EtArtinVan, **O3-LISSE**: `H^n(A¹_k, G) = 0` for `n ≥ 2`, `G` lisse
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^n(\mathbb{A}^1_k, G) = 0$ for $n \ge 2$ and $G$ a lisse étale sheaf of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`; $H^n = \operatorname{Ext}^n(\Lambda_X, G)$), $k$ an algebraic closure of a finite field and $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$: Galois covers and the sheaves $F_V$ attached to representations, cohomology of finite étale pushforwards, $H^2(\operatorname{Spec} B, \Lambda) = 0$ for Dedekind $B$ with $\ell$-divisible class group, and the $\ell$-divisibility of the class group of the integral closure of $k[X]$ in a finite separable extension of $k(X)$. It builds on the curve and Jacobian libraries (`RPLib_F2_*`, `RPLib_FX_GOSC_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, Arcata (cohomology of curves); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_4f.hex_46.Def_RPLib_FX_EtArtinVan_028

/-!
# Artin vanishing for lisse étale sheaves on the affine line, library file 029

Declarations of the formalization of H^n(A^1_k, G) = 0 (n >= 2) for lisse étale sheaves G of Λ-modules
on the affine line over an algebraic closure k of a finite field (l^m Λ = 0, l invertible in k): Galois
covers and induced sheaves F_V, finite étale pushforward, H^2 of Dedekind schemes with l-divisible class
group, and the l-divisibility of class groups of integral closures of k[X], re-hosted declaration by
declaration from the library modules below, on top of the curve and Jacobian libraries RPLib_F2_* and
RPLib_FX_GOSC_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArtinVan_Lisse2`: S4-EtArtinVan, **O3-LISSE**: `H^n(A¹_k, G) = 0` for `n ≥ 2`, `G` lisse
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArtinVan_Lisse2 =====
section

/-!
# S4-EtArtinVan, **O3-LISSE**: `H^n(A¹_k, G) = 0` for `n ≥ 2`, `G` lisse

`k` algebraically closed and algebraic over a finite field `Fp`, `l` a prime with `l ≠ 0` in `k`, `l^m Λ = 0`.

* `H_two_eq_zero_cover` (file `CovH2`): `H²(Spec B, Λ) = 0` for `B = integralClosure k[X] L`, `L/k(X)` finite
  Galois (DED-GLS `Ded.H_two_eq_zero_of_alg` with the class-group divisibility `Desc.classGroup_div`);
* **`H_two_eq_zero_of_lisse`**: `H²(A¹_k, G) = 0` (`G ≅ F_V` for a cover trivialising `G`, the trace epimorphism
  `F_{Ind Λ^r} ↠ F_{Ind V} ↠ F_V` and right exactness of `H²` on `A¹_k`);
* **`H_eq_zero_of_lisse`** (O3-LISSE): `H^n(A¹_k, G) = 0` for all `n ≥ 2`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtCompact

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fp : Type) [Field Fp] [Fintype Fp] (k : Type) [Field k] [IsAlgClosed k] [Algebra Fp k]
  [Algebra.IsAlgebraic Fp k] {Λ : Type} [CommRing Λ] (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0) (m : ℕ)
  (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include Fp hl hΛ

/-- **O3-LISSE**: `H^n(A¹_k, G) = 0` for `n ≥ 2` and `G` lisse, `k` an algebraic closure of a finite field
(`k` algebraic over `Fp`), `l^m Λ = 0` with `l` invertible in `k`. -/
theorem H_eq_zero_of_lisse (G : EtSh Λ (Spec (CommRingCat.of k[X]))) (hG : IsLisse Λ G) (n : ℕ)
    (hn : 2 ≤ n) (e : H Λ G n) : e = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  cases j with
  | zero => exact H_two_eq_zero_of_lisse Fp k l hl m hΛ G hG e
  | succ j => exact A1.H_add_three_eq_zero_all k l hl m hΛ G j e

end RamanujanPetersson.EtArtinVan.Lisse

end

end


