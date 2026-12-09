-- Prove2me | Definitions.hex_fe.hex_82.Def_RPLib_FX_EtH2C_070
-- name    : RPLib_FX_EtH2C_070
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:27:42.407021+00:00
-- url     : https://prove2.me/theorems/fe827f2e-85b9-502f-a0fb-d1a2c32d9fd6
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 070
-- statement:
--   File 070 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2C_TrK`: S4-EtH2-C FL (e), base part: `H¹(stab Q, (j∞* G|U∞)_η̄) ↪ H1K` for a prime `Q` over `t∞`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_85.hex_54.Def_RPLib_FX_EtH2C_069

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 070

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtH2C_TrK`: S4-EtH2-C FL (e), base part: `H¹(stab Q, (j∞* G|U∞)_η̄) ↪ H1K` for a prime `Q` over `t∞`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtH2C_TrK =====
section

/-!
# S4-EtH2-C FL (e), base part: `H¹(stab Q, (j∞* G|U∞)_η̄) ↪ H1K` for a prime `Q` over `t∞`

* `repEquiv ρ g`: `ρ g` as a linear equivalence;
* `PP_tInf_comap`: `PP(t∞)` lies over `t∞`;
* `exists_inj_conj`: `H¹(stab Q) ↪ H¹(II(t∞))` (conjugation by `g` with `g Q = PP`);
* `exists_inj_gen`: `H¹(II, (j∞* G|U∞)_η̄) ↪ H¹(II, ρ_G ∘ ψ∞)` (`GenTr.genIso`);
* `exists_inj_inf`: `H¹(II, ρ ∘ ψ∞) ↪ H¹(I∞, ρ)` (`inf_desc`);
* `exists_inj_bd`: `H¹(I∞, ρ) ↪ H1K ρ ⊤ I` (one boundary point);
* **`exists_inj_K`**: the composite.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtH2W RamanujanPetersson.CurveCoh

section Gen

end Gen

variable (k : Type) [Field k] [IsAlgClosed k]

variable (FK : Type) [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]

variable (p : ℕ) [Fact p.Prime] (Fq : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Algebra Fq k] [Algebra.IsAlgebraic Fq k]

include p Fq in
/-- **FL (e), base part**: for `Q` over `t∞`, `H¹(stab Q, (j∞* G|U∞)_η̄) ↪ H1K(ρ_G)`. -/
theorem exists_inj_K {Λ : Type} [CommRing Λ] (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G)
    (hρ : IsOpen ((EssSurj.fibRep k[X] FK G hG).ker : Set (Pi1 k[X] FK)))
    (Q : Ideal (integralClosure k[X] (GenPt.genS k[X]).Ω)) [Q.IsPrime] (hQt : OverInf k Q)
    {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p) (hΛ : ((l ^ m : ℕ) : Λ) = 0) :
    ∃ F : H1 (galRep Λ ((push (jInf k) Λ).obj ((res (sInf k) Λ).obj G)) (GenBr.genPt k[X])) (stabQ k[X] Q) →
      H1K (EssSurj.fibRep k[X] FK G hG) ⊤
        (fun b : {b : P1 k // b ∉ Set.range (chartA1 k)} => inertP1 FK (chartA1 k) b.1) hρ,
      Function.Injective F := by
  obtain ⟨F1, h1⟩ := exists_inj_conj k Q hQt
    (galRep Λ ((push (jInf k) Λ).obj ((res (sInf k) Λ).obj G)) (GenBr.genPt k[X]))
  obtain ⟨F2, h2⟩ := exists_inj_gen k FK G hG
  obtain ⟨F3, h3⟩ := exists_inj_inf k FK p Fq (EssSurj.fibRep k[X] FK G hG) hρ hl hlp hΛ
  obtain ⟨F4, h4⟩ := exists_inj_bd k FK (EssSurj.fibRep k[X] FK G hG) hρ
  exact ⟨F4 ∘ F3 ∘ F2 ∘ F1, h4.comp (h3.comp (h2.comp h1))⟩

end RamanujanPetersson.EtH2C

end

end


