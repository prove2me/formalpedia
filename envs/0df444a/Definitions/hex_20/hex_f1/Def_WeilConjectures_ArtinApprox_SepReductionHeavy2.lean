-- Prove2me | Definitions.hex_20.hex_f1.Def_WeilConjectures_ArtinApprox_SepReductionHeavy2
-- name    : WeilConjectures_ArtinApprox_SepReductionHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:19:41.491191+00:00
-- url     : https://prove2.me/theorems/20f1fcb2-c9eb-5961-99a8-e1027363e59b
-- title:
--   The approximation hypothesis with separable residue fields holds
-- statement:
--   The file proves `ArtinApproxHypSep K` for every field $K$.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.ArtinApprox.exists_localization_surjective` (imported as a statement).
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Theorem 1.10, p. 26 (Numdam PDF p. 5). M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Section 6, the case of a ground field, p. 51 (Numdam PDF p. 30). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_21.hex_d2.Thm_WeilConjectures_ArtinApprox_exists_localization_surjective
import Definitions.hex_27.hex_1b.Def_WeilConjectures_ArtinApprox_MainAlgPSHeavy
import Definitions.hex_79.hex_a5.Def_WeilConjectures_ArtinApprox_ReductionMainHeavy
import Definitions.hex_10.hex_a0.Def_WeilConjectures_ArtinApprox_SepReduction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The approximation hypothesis with separable residue fields holds -/

noncomputable section

set_option linter.style.haveILetI false

open IsLocalRing MvPolynomial
open WeilConjectures.Etale.Henselization

namespace WeilConjectures.ArtinApprox.Sep

universe u

section SepCase

variable {K : Type u} [Field K]

theorem artinApproxHyp_sep (K : Type u) [Field K] : ArtinApproxHypSep K := by
  intro B _ _ _ _ hB hsep
  rw [apIdeal_pairHenselization_iff]
  obtain ⟨n, 𝔪, h𝔪, hfin, hsep₁, π, hπ⟩ := WeilConjectures.ArtinApprox.exists_localization_surjective (K := K) B hB
  have := hsep₁ hsep
  let : Field (MvPolynomial (Fin n) K ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have : Algebra.Etale K (MvPolynomial (Fin n) K ⧸ 𝔪) := etale_of_isSeparable _
  exact AP.pairHenselization_of_presentation 𝔪 (Ideal.Quotient.mkₐ K 𝔪)
    (Ideal.Quotient.mkₐ_ker K 𝔪) (Ideal.Quotient.mkₐ_surjective K 𝔪) π hπ
    (ap_algPS (MvPolynomial (Fin n) K ⧸ 𝔪) n)

end SepCase

end WeilConjectures.ArtinApprox.Sep


