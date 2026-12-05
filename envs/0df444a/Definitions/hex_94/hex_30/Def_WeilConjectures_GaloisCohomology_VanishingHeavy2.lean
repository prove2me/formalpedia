-- Prove2me | Definitions.hex_94.hex_30.Def_WeilConjectures_GaloisCohomology_VanishingHeavy2
-- name    : WeilConjectures_GaloisCohomology_VanishingHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:48:55.647157+00:00
-- url     : https://prove2.me/theorems/94304757-3e11-510c-8bdd-784d58be4352
-- title:
--   For a norm class, Galois cohomology of units vanishes in positive degrees
-- statement:
--   Let $C$ be a norm class. Then `VanishingAt C d` holds for all $d$ (`vanishingAt`), and for every finite Galois extension $E/F$ with $C(F)$ and every $n$, $H^{n+1}(\operatorname{Gal}(E/F),E^\times)=0$ (`isZero_groupCohomology_units`).
--
--   **Formalization Note.** Companion file of `WeilConjectures_GaloisCohomology_Vanishing`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   J. S. Milne, Lectures on Étale Cohomology (v2.21, 2013), Proposition 13.6, proof of (b), p. 87. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_36.hex_ba.Thm_WeilConjectures_GaloisCohomology_isZero_of_sylow
import Definitions.hex_1f.hex_17.Def_WeilConjectures_GaloisCohomology_VanishingHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # For a norm class, Galois cohomology of units vanishes in positive degrees -/

noncomputable section

open CategoryTheory Limits

namespace WeilConjectures.GaloisCohomology

variable {C : ∀ (K : Type) [Field K], Prop}

theorem vanishingAt (hC : NormClass C) (d : ℕ) : VanishingAt C d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro F E _ _ _ _ _ hd hF n
  refine isZero_of_sylow _ _ fun p _ P ↦ ?_
  let M := IntermediateField.fixedField P.1
  have hfix : M.fixingSubgroup = P.1 := IntermediateField.fixingSubgroup_fixedField P.1
  rw [← isZero_res_congr _ hfix, isZero_fixingSubgroup_iff]
  have hP : IsPGroup p Gal(E/M) := P.2.of_equiv ((MulEquiv.subgroupCongr hfix).symm.trans
    (IntermediateField.fixingSubgroupEquiv M))
  have hle : Module.finrank M E ≤ d := by
    rw [← hd, ← Module.finrank_mul_finrank F M E]
    exact Nat.le_mul_of_pos_left _ Module.finrank_pos
  exact pgroup_case hC ih M E hle (hC.ext F M hF) p hP n

theorem isZero_groupCohomology_units (hC : NormClass C) (F E : Type) [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] [IsGalois F E] (hF : C F) (n : ℕ) :
    IsZero (groupCohomology (Rep.ofAlgebraAutOnUnits F E) (n + 1)) :=
  vanishingAt hC _ F E rfl hF n

end WeilConjectures.GaloisCohomology


