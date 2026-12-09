-- Prove2me | Definitions.hex_dd.hex_19.Def_RPLib_FX_EtH2C_071
-- name    : RPLib_FX_EtH2C_071
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:28:47.385832+00:00
-- url     : https://prove2.me/theorems/dd19721a-b770-5fc0-9327-c76ef76bac00
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 071
-- statement:
--   File 071 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2C_HcF`: S4-EtH2-C: `H²_c(A¹, G)` is finite for `G` lisse
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_fe.hex_82.Def_RPLib_FX_EtH2C_070

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 071

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtH2C_HcF`: S4-EtH2-C: `H²_c(A¹, G)` is finite for `G` lisse
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtH2C_HcF =====
section

/-!
# S4-EtH2-C: `H²_c(A¹, G)` is finite for `G` lisse

`Γ(P¹, R¹ j_* G)` is finite (`card_R1_le` + `exists_inj_K`), `δ : Γ(P¹, R¹ j_* G) ↠ H²(P¹, j_* G)` is onto
(`delta2_surjective`, `H²(A¹, G) = 0`), and `H²_c(A¹, G) ≃ H²(P¹, j_* G)` (`P1.hcPushEquiv`). **`finite_hc2`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtH2W RamanujanPetersson.CurveCoh RamanujanPetersson.PerfectCx

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK] {Λ : Type} [CommRing Λ] [Finite Λ]

include p Fq FK in
/-- **`H²_c(A¹, G)` is finite** for `G` lisse. -/
theorem finite_hc2 (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G)
    {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p) (hΛ : ((l ^ m : ℕ) : Λ) = 0) :
    Finite ((A1.cpt k).Hc Λ Set.univ G 2) := by
  have : CharP k p := charP_of_injective_algebraMap (algebraMap Fq k).injective p
  have : Fact l.Prime := ⟨hl⟩
  have hl' := cast_l_ne_zero p Fq k hl hlp
  have : Module.Finite Λ (stalk Λ G (GenBr.genPt k[X])) := hG.finite_stalkF _
  have : Finite (stalk Λ G (GenBr.genPt k[X])) := Module.finite_of_finite Λ
  have hρ := EssSurj.isOpen_ker_fibRep k[X] FK G hG
  have hfin := finite_H1K_A1 k FK p (EssSurj.fibRep k[X] FK G hG) hρ hl hlp hΛ
  obtain ⟨hfinR, -⟩ := card_R1_le k G hG
    (T := H1K (EssSurj.fibRep k[X] FK G hG) ⊤
      (fun b : {b : P1 k // b ∉ Set.range (chartA1 k)} => inertP1 FK (chartA1 k) b.1) hρ)
    (fun Q _ hQ => exists_inj_K k FK p Fq G hG hρ Q hQ hl hlp hΛ)
  have h2 := EtArtinVan.Lisse.H_two_eq_zero_of_lisse Fq k l hl' m hΛ G hG
  have := LerayG.pzm (pullAdj (chartA1 k) Λ)
  have hs := LerayG.delta2_surjective (pullAdj (chartA1 k) Λ) (pullConst Λ (chartA1 k) (ModuleCat.of Λ Λ)) G h2
  have : Finite (H Λ ((push (chartA1 k) Λ).obj G) 2) := Finite.of_surjective _ hs
  exact Finite.of_equiv _
    (CurveHn.P1.hcPushEquiv (chartA1 k) (CurveHn.P1.genPt_mem_range (j := chartA1 k)) G 0).toEquiv.symm

end RamanujanPetersson.EtH2C

end

end


