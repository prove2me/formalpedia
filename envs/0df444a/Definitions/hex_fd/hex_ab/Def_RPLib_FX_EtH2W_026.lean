-- Prove2me | Definitions.hex_fd.hex_ab.Def_RPLib_FX_EtH2W_026
-- name    : RPLib_FX_EtH2W_026
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:12:29.461332+00:00
-- url     : https://prove2.me/theorems/fdab4445-6ec7-5853-8337-14fe38122270
-- title:
--   H^2_c vanishing on the affine line for sheaves wild at infinity, library file 026
-- statement:
--   File 026 of the library for the vanishing of $H^2_c$ on the affine line under wild ramification at infinity: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2W_IThm`: S4-EtH2-W (b) INERT-ET, part 7: wild inertia at the base point gives `WildAt` on every étale chart
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^2_c(\mathbb{A}^1_k, G) = 0$ for a lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$, when the generic stalk of $G$ has no nonzero vector fixed by the absolute wild inertia at $\infty$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), specialization maps and Galois actions on stalks, the absolute wild inertia subgroup at a closed point, and the local vanishing at $\infty$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*` and `RPLib_FX_EtArtinVan_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves) and Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, Sommes trigonométriques; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 1 (breaks and Swan conductors)

import Mathlib
import Definitions.hex_3b.hex_ef.Def_RPLib_FX_EtH2W_025

/-!
# H^2_c on the affine line under wild ramification at infinity, library file 026

Declarations of the formalization of H^2_c(A^1_k, G) = 0 for lisse étale sheaves G of Λ-modules on the
affine line over an algebraically closed field k algebraic over a finite field (l^m Λ = 0, l invertible
in k) whose generic stalk has no nonzero vector fixed by the absolute wild inertia at infinity: compact
supports through the chart of P^1, specialization and Galois action on stalks, the absolute wild inertia
subgroup, and the local vanishing at infinity, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_* and RPLib_FX_EtArtinVan_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtH2W_IThm`: S4-EtH2-W (b) INERT-ET, part 7: wild inertia at the base point gives `WildAt` on every étale chart
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtH2W_IThm =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 7: wild inertia at the base point gives `WildAt` on every étale chart

`WildBase t jI G'`: for every prime `Q` of `integralClosure A Ω_A` over `t` there is a subgroup `Pw` of
`Gal(genPt A)` inside the stabilizer of `Q`, normalised by that stabilizer, with `ProUnit Λ Pw`, and with no
nonzero `Pw`-fixed vector in the generic stalk of `(push jI) G'`. This is the absolute wild inertia at `t`
(the stabilizer of `Q` is the inertia group at `t`, the residue field being algebraically closed).

* `chart_wild`: on an étale chart `(B, v)` over `t` with trivial residue extension, `Pw.comap phi` works:
  normalised by `II B v` (`IStab.phi_mem_stab`), pro-unit (`IPro.proUnit_comap_phi`, as `Pw ⊆ range phi` by
  `IStab.exists_phi_of_stab`), no fixed vectors (`IStk.exists_stalkTr`).
* **`wildAt_of_wildBase`** (`A = k[X]`, `t` closed), and **`hc2_eq_zero_of_wildBase`**: H2W under `WildBase`
  at `∞`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.SpecLift
  RamanujanPetersson.EtH2W.IPl

section Base

end Base

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

variable (Fp : Type) [Field Fp] [Fintype Fp] [Algebra Fp k] [Algebra.IsAlgebraic Fp k] (l : ℕ) [Fact l.Prime]
  (hl : (l : k) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include Fp hl hΛ in
/-- **H2W**: `H²_c(A¹, G) = 0` for `G` lisse on `A¹` with absolute wild inertia at `∞` (`WildBase`). -/
theorem hc2_eq_zero_of_wildBase (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G)
    (hW : WildBase (PushBC.p1Pt k (P1.infPt k)) (pullback.fst (PushBC.p1Chart k (P1.infPt k)) (chartA1 k))
      ((res (pullback.snd (PushBC.p1Chart k (P1.infPt k)) (chartA1 k)) Λ).obj G))
    (e : (A1.cpt k).Hc Λ Set.univ G 2) : e = 0 :=
  hc2_eq_zero_of_wildAt (Fp := Fp) (k := k) (l := l) (hl := hl) (m := m) (hΛ := hΛ) G hG
    (wildAt_of_wildBase k _ (PushBC.isClosed_p1Pt k _ (P1.isClosed_infPt k)) _ _ hW) e

end RamanujanPetersson.EtH2W

end

end


