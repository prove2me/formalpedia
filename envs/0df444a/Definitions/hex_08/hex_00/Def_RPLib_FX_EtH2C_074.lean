-- Prove2me | Definitions.hex_08.hex_00.Def_RPLib_FX_EtH2C_074
-- name    : RPLib_FX_EtH2C_074
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:42:32.60681+00:00
-- url     : https://prove2.me/theorems/080041fa-4c7f-5f61-8010-943276b737b5
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 074
-- statement:
--   File 074 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2C_Up`: S4-EtH2-C (I): `|H²_c(A¹, G)| ≤ |(G_η̄)_π₁|` for arithmetic lisse `G`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_ea.hex_b5.Def_RPLib_FX_EtH2C_073

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 074

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtH2C_Up`: S4-EtH2-C (I): `|H²_c(A¹, G)| ≤ |(G_η̄)_π₁|` for arithmetic lisse `G`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtH2C_Up =====
section

/-!
# S4-EtH2-C (I): `|H²_c(A¹, G)| ≤ |(G_η̄)_π₁|` for arithmetic lisse `G`

`G` lisse on `A¹_k` (`k` algebraically closed over `𝔽_q`) with `fibRep G = ρ ∘ φ` for a representation `ρ` of
`π₁(R_fin, 𝔽_q(T))` on the stalk with open kernel. **`card_hc2_le_coinv`**: `|H²_c(A¹, G)| ≤ |Coinvariants ρ_G|`.
Chain: `card_hc2_le_H2K` (E2 + count), `card_H2K_congr`, `card_h2K_A1_le` (K3), `card_coinv_top`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.EtPi1Geo RamanujanPetersson.PerfectCx CurveCoh
  RamanujanPetersson.Places

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK] {Λ : Type} [CommRing Λ] [Finite Λ]

/-- **(I)** `|H²_c(A¹, G)| ≤ |(G_η̄)_π₁|` for `G` lisse on `A¹` with `ρ_G = ρ ∘ φ`. -/
theorem card_hc2_le_coinv (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G)
    (ρ : Representation Λ (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) (stalk Λ G (GenBr.genPt k[X])))
    (hρ : IsOpen (ρ.ker : Set (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq))))
    (hρG : EssSurj.fibRep k[X] FK G hG = ρ.comp (phiG p Fq k FK))
    {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p) (hΛ : ((l ^ m : ℕ) : Λ) = 0) :
    Nat.card ((A1.cpt k).Hc Λ Set.univ G 2) ≤
      Nat.card (Representation.Coinvariants (EssSurj.fibRep k[X] FK G hG)) := by
  have : Fact l.Prime := ⟨hl⟩
  have : Module.Finite Λ (stalk Λ G (GenBr.genPt k[X])) := hG.finite_stalkF _
  have : Finite (stalk Λ G (GenBr.genPt k[X])) := Module.finite_of_finite Λ
  have hρ' : IsOpen ((ρ.comp (phiG p Fq k FK)).ker : Set (Pi1 k[X] FK)) := by
    have h := hρ.preimage (continuous_rA1 p Fq k FK)
    convert h using 1
    ext σ
    simp [MonoidHom.mem_ker, phiG_apply]
  have hρF : IsOpen ((EssSurj.fibRep k[X] FK G hG).ker : Set (Pi1 k[X] FK)) := by
    rw [hρG]
    exact hρ'
  have hlq : ¬ l ∣ Fintype.card Fq := by
    obtain ⟨e, -, hq⟩ := FiniteField.card Fq p
    rw [hq]
    intro hd
    exact hlp ((Nat.prime_dvd_prime_iff_eq hl (Fact.out : p.Prime)).1 (hl.dvd_of_dvd_pow hd))
  have h1 := card_hc2_le_H2K p Fq k FK G hG hρF hl hlp hΛ
  rw [card_H2K_congr hρG _ _ hρF hρ'] at h1
  have h2 := card_h2K_A1_le p Fq k FK ρ hρ hρ' l hlq m hΛ
  have h3 := card_coinv_top (ρ.comp (phiG p Fq k FK))
  rw [hρG]
  exact h1.trans (h2.trans h3.le)

end RamanujanPetersson.EtH2C

end

end


