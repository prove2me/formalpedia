-- Prove2me | Definitions.hex_38.hex_6e.Def_RPLib_FX_EtH2C_076
-- name    : RPLib_FX_EtH2C_076
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:49:20.49193+00:00
-- url     : https://prove2.me/theorems/386e375f-34bd-5377-b006-594feb019da5
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 076
-- statement:
--   File 076 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2C_IsoC`: S4-EtH2-C (S, part 5c): **`H2cCoinv : H²_c(A¹, G) ≃ₗ (G_η̄)_{π₁}`** for arithmetic lisse `G`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_e9.hex_fb.Def_RPLib_FX_EtH2C_075

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 076

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtH2C_IsoC`: S4-EtH2-C (S, part 5c): **`H2cCoinv : H²_c(A¹, G) ≃ₗ (G_η̄)_{π₁}`** for arithmetic lisse `G`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtH2C_IsoC =====
section

/-!
# S4-EtH2-C (S, part 5c): **`H2cCoinv : H²_c(A¹, G) ≃ₗ (G_η̄)_{π₁}`** for arithmetic lisse `G`

`cG` is onto (`cG_surjective`) and `|H²_c(A¹, G)| ≤ |(G_η̄)_{π₁}|` (`card_hc2_le_coinv`), both finite
(`finite_hc2`): `cG_bijective`, and `H2cCoinv := LinearEquiv.ofBijective cG _`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtPi1Geo RamanujanPetersson.PerfectCx CurveCoh RamanujanPetersson.Places
  RamanujanPetersson.EtArithA

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK] {Λ : Type} [CommRing Λ] [Finite Λ]

/-- **(S) `H²_c(A¹, G) ≅ (G_η̄)_{π₁}`** for `G` lisse on `A¹_k` with `ρ_G = ρ ∘ φ` (arithmetic), `Λ` finite
killed by `l^m`, `l ≠ p` prime, `0 < m` (the twist `(-1)` is trivialised by the chosen trace `trA1`). -/
def H2cCoinv (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G)
    (ρ : Representation Λ (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) (stalk Λ G (GenBr.genPt k[X])))
    (hρ : IsOpen (ρ.ker : Set (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq))))
    (hρG : EssSurj.fibRep k[X] FK G hG = ρ.comp (phiG p Fq k FK))
    {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p) (hm : 0 < m) (hΛ : ((l ^ m : ℕ) : Λ) = 0) :
    (A1.cpt k).Hc Λ Set.univ G 2 ≃ₗ[Λ] Representation.Coinvariants (EssSurj.fibRep k[X] FK G hG) :=
  haveI : Fact l.Prime := ⟨hl⟩
  LinearEquiv.ofBijective (cG k FK G hG (cast_l_ne_zero p Fq k hl hlp) hm hΛ)
    (cG_bijective p Fq k FK G hG ρ hρ hρG hl hlp hm hΛ)

end RamanujanPetersson.EtH2C

end

end


