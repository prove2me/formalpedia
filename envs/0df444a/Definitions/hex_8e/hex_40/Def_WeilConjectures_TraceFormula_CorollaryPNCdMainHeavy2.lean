-- Prove2me | Definitions.hex_8e.hex_40.Def_WeilConjectures_TraceFormula_CorollaryPNCdMainHeavy2
-- name    : WeilConjectures_TraceFormula_CorollaryPNCdMainHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:46:22.801072+00:00
-- url     : https://prove2.me/theorems/8e4016f2-73da-5918-8a7e-5e3b66b02df0
-- title:
--   Cohomological dimension of a product with the projective line
-- statement:
--   Assume `RqConstrHyp ℓ` and `RqVanishHyp ℓ`, and that $H^i(\mathbb P^n,G)=0$ for $i>2n$ for every constructible torsion $G$ killed by $\ell$. Then for every such $F$ on $\mathbb P^n_\Omega\times\mathbb P^1_\Omega$, $H^i(F)=0$ for $i>2n+2$ (`subsingleton_H_SP`).
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. I, Theorem 8.8, p. 94 (PDF p. 110): $R^\nu f_*\mathcal F=0$ for $\nu>2\dim X/S$. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_44.hex_49.Thm_WeilConjectures_TraceFormula_ModEll_PNCd_subsingleton_H_of_push
import Definitions.hex_1b.hex_73.Def_WeilConjectures_TraceFormula_CorollaryPNCdMain

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cohomological dimension of a product with the projective line -/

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

theorem subsingleton_H_SP (hc : RqConstrHyp ℓ) (hv : RqVanishHyp ℓ) (n : ℕ)
    (ih : ∀ G : SmallEtaleAbelianSheaf (PS Ω n), IsConstructibleTorsion G → ℓ • 𝟙 G = 0 →
      ∀ i : ℕ, 2 * n < i → Subsingleton (G.H i))
    (F : SmallEtaleAbelianSheaf (SP Ω n)) (hF : IsConstructibleTorsion F) (hℓF : ℓ • 𝟙 F = 0)
    (i : ℕ) (hi : 2 * n + 2 < i) : Subsingleton (F.H i) := by
  refine WeilConjectures.TraceFormula.ModEll.PNCd.subsingleton_H_of_push (p₁ Ω n) F 2 (fun b hb ↦ hv Ω hℓ n F hF hℓF b hb) (2 * n + 2)
    (fun b a hab ↦ ?_) i hi
  rcases le_or_gt b 2 with hb | hb
  · exact ih _ (hc Ω hℓ n F hF hℓF b) (nsmul_id_map (higherDirectImage (p₁ Ω n) b) hℓF) a
      (by omega)
  · exact subsingleton_H_of_isZero (hv Ω hℓ n F hF hℓF b hb) a

end Induction

end WeilConjectures.TraceFormula.ModEll.PNCd


