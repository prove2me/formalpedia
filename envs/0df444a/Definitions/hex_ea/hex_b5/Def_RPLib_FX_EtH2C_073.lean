-- Prove2me | Definitions.hex_ea.hex_b5.Def_RPLib_FX_EtH2C_073
-- name    : RPLib_FX_EtH2C_073
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:36:52.583059+00:00
-- url     : https://prove2.me/theorems/eab5c4da-2a56-5c8c-92f5-a5a08e5aac11
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 073
-- statement:
--   File 073 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2C_Bd`: S4-EtH2-C count: `|Γ(P¹, R¹ j_* G) / im| ≤ |H2K|`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_f5.hex_ee.Def_RPLib_FX_EtH2C_072

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 073

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtH2C_Bd`: S4-EtH2-C count: `|Γ(P¹, R¹ j_* G) / im| ≤ |H2K|`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtH2C_Bd =====
section

/-!
# S4-EtH2-C count: `|Γ(P¹, R¹ j_* G) / im| ≤ |H2K|`

`j = chartA1 k`, `G` lisse on `A¹` with finite `Λ` (killed by `l ^ m`, `l ≠ p`), `ρ_G = fibRep G` with open kernel.
**`card_V_le`**: the sandwich `|Γ(R1)| = |V|·|im|`, `|im| = |H¹/H¹_par|` (`card_im_eq`, `card_H1_quot`),
`|H1K| = |H2K|·|H¹/H¹_par|` (`card_H1K`), `|Γ(R1)| ≤ |H1K|` (`card_R1_le` + `exists_inj_K`), `H1K` finite.
**`card_hc2_le_H2K`** (with E2 `card_hc2_le_V`): `|H²_c(A¹, G)| ≤ |H2K(ρ_G)|`.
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

include p Fq in
/-- **E2 + count**: `|H²_c(A¹, G)| ≤ |H2K(ρ_G)|` for `G` lisse on `A¹`. -/
theorem card_hc2_le_H2K (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G)
    (hρ : IsOpen ((EssSurj.fibRep k[X] FK G hG).ker : Set (Pi1 k[X] FK)))
    {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p) (hΛ : ((l ^ m : ℕ) : Λ) = 0) :
    Nat.card ((A1.cpt k).Hc Λ Set.univ G 2) ≤
      Nat.card (H2K (EssSurj.fibRep k[X] FK G hG) ⊤
        (fun b : {b : P1 k // b ∉ Set.range (chartA1 k)} => inertP1 FK (chartA1 k) b.1) hρ) := by
  have : CharP k p := charP_of_injective_algebraMap (algebraMap Fq k).injective p
  have : Fact l.Prime := ⟨hl⟩
  have hl' : (l : k) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k p] at h
    exact hlp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hl).1 h).symm
  obtain ⟨hfin, hle⟩ := card_V_le p Fq k FK G hG hρ hl hlp hΛ
  exact (card_hc2_le_V Fq k l hl' m hΛ G hG).trans hle

end RamanujanPetersson.EtH2C

end

end


