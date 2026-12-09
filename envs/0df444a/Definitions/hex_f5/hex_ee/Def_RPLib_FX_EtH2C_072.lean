-- Prove2me | Definitions.hex_f5.hex_ee.Def_RPLib_FX_EtH2C_072
-- name    : RPLib_FX_EtH2C_072
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:28:48.989843+00:00
-- url     : https://prove2.me/theorems/f5eeac0f-8a5e-5818-8182-d83a5cf16951
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 072
-- statement:
--   File 072 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2C_Bd`: S4-EtH2-C count: `|Γ(P¹, R¹ j_* G) / im| ≤ |H2K|`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_fe.hex_82.Def_RPLib_FX_EtH2C_070

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 072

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
/-- **Count**: `Γ(P¹, R¹ j_* G) / im` is finite with `|Γ(P¹, R¹ j_* G) / im| ≤ |H2K(ρ_G)|`. -/
theorem card_V_le (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G)
    (hρ : IsOpen ((EssSurj.fibRep k[X] FK G hG).ker : Set (Pi1 k[X] FK)))
    {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p) (hΛ : ((l ^ m : ℕ) : Λ) = 0) :
    Finite ((unitSh Λ (P1 k) ⟶ LerayG.R1 (push (chartA1 k) Λ) G) ⧸
      (Preadditive.rightComp (unitSh Λ (P1 k)) (cokernel.π (LerayG.pushπ (push (chartA1 k) Λ) G))).range) ∧
    Nat.card ((unitSh Λ (P1 k) ⟶ LerayG.R1 (push (chartA1 k) Λ) G) ⧸
      (Preadditive.rightComp (unitSh Λ (P1 k)) (cokernel.π (LerayG.pushπ (push (chartA1 k) Λ) G))).range) ≤
    Nat.card (H2K (EssSurj.fibRep k[X] FK G hG) ⊤
      (fun b : {b : P1 k // b ∉ Set.range (chartA1 k)} => inertP1 FK (chartA1 k) b.1) hρ) := by
  have : CharP k p := charP_of_injective_algebraMap (algebraMap Fq k).injective p
  have : Module.Finite Λ (stalk Λ G (GenBr.genPt k[X])) := hG.finite_stalkF _
  have : Finite (stalk Λ G (GenBr.genPt k[X])) := Module.finite_of_finite Λ
  have hfin := finite_H1K_A1 k FK p (EssSurj.fibRep k[X] FK G hG) hρ hl hlp hΛ
  obtain ⟨hfinR, hFL⟩ := card_R1_le k G hG
    (T := H1K (EssSurj.fibRep k[X] FK G hG) ⊤
      (fun b : {b : P1 k // b ∉ Set.range (chartA1 k)} => inertP1 FK (chartA1 k) b.1) hρ)
    (fun Q _ hQ => exists_inj_K k FK p Fq G hG hρ Q hQ hl hlp hΛ)
  have h0 : 0 < Nat.card (H1K (EssSurj.fibRep k[X] FK G hG) ⊤
      (fun b : {b : P1 k // b ∉ Set.range (chartA1 k)} => inertP1 FK (chartA1 k) b.1) hρ) := Nat.card_pos
  rw [card_H1K] at hFL h0
  have hpos : 0 < Nat.card (H1 (EssSurj.fibRep k[X] FK G hG) ⊤ ⧸ H1par (EssSurj.fibRep k[X] FK G hG) ⊤
      (fun b : {b : P1 k // b ∉ Set.range (chartA1 k)} => inertP1 FK (chartA1 k) b.1)) :=
    Nat.pos_of_ne_zero fun h => by
      rw [h, mul_zero] at h0
      exact lt_irrefl 0 h0
  have hcross : Nat.card (Abelian.Ext (unitSh Λ (A1 k)) G 1 ⧸ (rP (chartA1 k) G).range) =
      Nat.card (H Λ G 1 ⧸ (ParInj.resPush (chartA1 k) G).range) := rfl
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    (Preadditive.rightComp (unitSh Λ (P1 k)) (cokernel.π (LerayG.pushπ (push (chartA1 k) Λ) G))).range,
    card_im_eq (chartA1 k) G, hcross, card_H1_quot (chartA1 k) FK hG] at hFL
  exact ⟨inferInstance, Nat.le_of_mul_le_mul_right hFL hpos⟩

end RamanujanPetersson.EtH2C

end

end


