-- Prove2me | Definitions.hex_a7.hex_11.Def_WeilConjectures_TraceFormula_CorollaryPNCdMainHeavy3
-- name    : WeilConjectures_TraceFormula_CorollaryPNCdMainHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:49:33.111345+00:00
-- url     : https://prove2.me/theorems/a7118988-7e6f-5897-a01f-b7ddb7f31616
-- title:
--   Induction step for the cohomological dimension of projective space
-- statement:
--   Assume `RqConstrHyp ℓ`, `RqVanishHyp ℓ`, `PNHcCompareHyp ℓ` and the bound $H^i(\mathbb P^n,G)=0$ for $i>2n$. Then $H^i(\mathbb P^{n+1}_\Omega,G)=0$ for $i>2(n+1)$ for every constructible torsion $G$ killed by $\ell$ (`pnCd_succ`).
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. I, Theorem 8.8, p. 94 (PDF p. 110): $R^\nu f_*\mathcal F=0$ for $\nu>2\dim X/S$. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_e7.hex_99.Thm_FiniteFields_Etale_isConstructibleTorsion_pullback
import Theorems.hex_ea.hex_c7.Thm_WeilConjectures_Etale_excision_shortExact
import Definitions.hex_8e.hex_40.Def_WeilConjectures_TraceFormula_CorollaryPNCdMainHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Induction step for the cohomological dimension of projective space -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.ModEll.PNCd

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Finiteness WeilConjectures.TraceFormula.ModEll

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (ℓ : ℕ)

section Induction

variable {ℓ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] (hℓ : (ℓ : Ω) ≠ 0)

include hℓ in

theorem pnCd_succ (hc : RqConstrHyp ℓ) (hv : RqVanishHyp ℓ) (hcmp : PNHcCompareHyp ℓ) (n : ℕ)
    (ih : ∀ G : SmallEtaleAbelianSheaf (PS Ω n), IsConstructibleTorsion G → ℓ • 𝟙 G = 0 →
      ∀ i : ℕ, 2 * n < i → Subsingleton (G.H i))
    (G : SmallEtaleAbelianSheaf (PS Ω (n + 1))) (hG : IsConstructibleTorsion G)
    (hℓG : ℓ • 𝟙 G = 0) (i : ℕ) (hi : 2 * (n + 1) < i) : Subsingleton (G.H i) := by
  obtain ⟨ι, hι, u, hu, hcmp⟩ := hcmp Ω hℓ n
  obtain ⟨hF, he⟩ := hcmp G hG hℓG
  have hS := WeilConjectures.Etale.excision_shortExact ι G

  have h₃ : Subsingleton ((excisionComplex ι G).X₃.H i) := by
    have := ih ((smallEtalePullback ι).obj G) (FiniteFields.Etale.isConstructibleTorsion_pullback ι hG)
      (nsmul_id_map (smallEtalePullback ι) hℓG) i (by omega)
    exact (HClosedEquiv ι ((smallEtalePullback ι).obj G) i).toEquiv.subsingleton

  have h₁ : Subsingleton ((excisionComplex ι G).X₁.H i) := by
    have hℓF : ℓ • 𝟙 ((shriek u).obj ((restr (jCompl ι)).obj G)) = 0 :=
      nsmul_id_map (shriek u) (nsmul_id_map (restr (jCompl ι)) hℓG)
    have := subsingleton_H_SP hℓ hc hv n ih _ hF hℓF i (by omega)
    obtain ⟨e⟩ := he i
    exact e.subsingleton
  exact subsingleton_H_middle hS i

end Induction

end WeilConjectures.TraceFormula.ModEll.PNCd


