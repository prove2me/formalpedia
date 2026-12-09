-- Prove2me | Definitions.hex_16.hex_bd.Def_RPLib_FX_EtH2W_020
-- name    : RPLib_FX_EtH2W_020
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T07:35:25.377413+00:00
-- url     : https://prove2.me/theorems/16bd6056-76c5-5e5f-ac2b-49885177c9c1
-- title:
--   H^2_c vanishing on the affine line for sheaves wild at infinity, library file 020
-- statement:
--   File 020 of the library for the vanishing of $H^2_c$ on the affine line under wild ramification at infinity: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_P1Clo`: S4-EtCompact, E3 (O7b): sheaves on `P¹` with zero generic stalk are acyclic
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^2_c(\mathbb{A}^1_k, G) = 0$ for a lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$, when the generic stalk of $G$ has no nonzero vector fixed by the absolute wild inertia at $\infty$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), specialization maps and Galois actions on stalks, the absolute wild inertia subgroup at a closed point, and the local vanishing at $\infty$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*` and `RPLib_FX_EtArtinVan_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves) and Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, Sommes trigonométriques; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 1 (breaks and Swan conductors)

import Mathlib
import Definitions.hex_8e.hex_67.Def_RPLib_FX_EtH2W_014
import Definitions.hex_ce.hex_d8.Def_RPLib_FX_EtH2W_015
import Definitions.hex_85.hex_c5.Def_RPLib_FX_EtH2W_018

/-!
# H^2_c on the affine line under wild ramification at infinity, library file 020

Declarations of the formalization of H^2_c(A^1_k, G) = 0 for lisse étale sheaves G of Λ-modules on the
affine line over an algebraically closed field k algebraic over a finite field (l^m Λ = 0, l invertible
in k) whose generic stalk has no nonzero vector fixed by the absolute wild inertia at infinity: compact
supports through the chart of P^1, specialization and Galois action on stalks, the absolute wild inertia
subgroup, and the local vanishing at infinity, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_* and RPLib_FX_EtArtinVan_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_P1Clo`: S4-EtCompact, E3 (O7b): sheaves on `P¹` with zero generic stalk are acyclic
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_P1Clo =====
section

/-!
# S4-EtCompact, E3 (O7b): sheaves on `P¹` with zero generic stalk are acyclic

* `chart_hF`, **`chart_H`**: for an affine chart `f : Spec A ⟶ P¹` (`A` of finite type over `k = k̄`, dimension `≤ 1`),
  `H^(n+1)(Spec A, f^* Z) = 0` when `Z_η̄ = 0` (`Cech.H_eq_zero_of_closed` + `StkTr.isZero_res`);
* **`P1.H_closed`**: `H^(m+1)(P¹, Z) = 0` when `Z` has zero stalk at the generic point (`m = 0`: `P1.H1_closed`;
  `m ≥ 1`: Mayer-Vietoris over the two `A¹` charts and `G_m`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

/-- **`H^(m+1)(P¹, Z) = 0`** when `Z` has zero stalk at the generic point. -/
theorem P1.H_closed (Z : EtSh Λ (P1 k)) (hη : IsZero (Cech.Mx Z (P1.genPt k))) :
    ∀ (m : ℕ) (e : H Λ Z (m + 1)), e = 0
  | 0, e => P1.H1_closed k Z hη e
  | n + 1, e => by
    have hS := mvS_shortExact (F := unitSh Λ (P1 k)) (P1.cover k)
    have h2 : Subsingleton (Abelian.Ext (mvS (unitSh Λ (P1 k)) (chartA1 k).opensRange (chartA1' k).opensRange).X₂
        Z (n + 1 + 1)) := by
      refine subsingleton_ext_biprod ?_ ?_
      · refine ⟨fun a b => (cutExt (chartA1 k) Z (n + 1 + 1)).injective ?_⟩
        rw [chart_H k k[X] (chartA1 k) Z hη (n + 1) (cutExt (chartA1 k) Z (n + 1 + 1) a),
          chart_H k k[X] (chartA1 k) Z hη (n + 1) (cutExt (chartA1 k) Z (n + 1 + 1) b)]
      · refine ⟨fun a b => (cutExt (chartA1' k) Z (n + 1 + 1)).injective ?_⟩
        rw [chart_H k k[X] (chartA1' k) Z hη (n + 1) (cutExt (chartA1' k) Z (n + 1 + 1) a),
          chart_H k k[X] (chartA1' k) Z hη (n + 1) (cutExt (chartA1' k) Z (n + 1 + 1) b)]
    obtain ⟨x₁, hx₁⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS Z e (Subsingleton.elim _ _)
      (show 1 + (n + 1) = n + 1 + 1 by omega)
    have hx : x₁ = 0 := by
      refine ((extIsoLeft (eqToIso (congrArg (fun O => openCut Λ O (unitSh Λ (P1 k))) (P1.opensRange_chartGm k)))
        Z (n + 1)).trans (cutExt (chartGm k) Z (n + 1))).injective ?_
      rw [map_zero]
      exact chart_H k (LX k) (chartGm k) Z hη n _
    rw [← hx₁, hx, Abelian.Ext.comp_zero]

end RamanujanPetersson.EtCompact.CurveHn

end

end


