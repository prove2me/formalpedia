-- Prove2me | Definitions.hex_9e.hex_67.Def_WeilConjectures_TraceFormula_FinitenessNoethGenericHeavy1
-- name    : WeilConjectures_TraceFormula_FinitenessNoethGenericHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:34:07.098939+00:00
-- url     : https://prove2.me/theorems/9e676186-6405-5c1f-88eb-e5e3107265cf
-- title:
--   Generic local constancy descends along radicial extensions
-- statement:
--   For domains and a finite radicial $R\to B$ of exponent the characteristic, and $b\ne0$ in $B$, there is $c\ne0$ in $R$ such that local constancy of a pulled-back sheaf over $D(b)$ implies local constancy over $D(c)$ (`lcc_away_of_lcc_away_specExt`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_0c.hex_08.Thm_WeilConjectures_TraceFormula_Finiteness_isFiniteLocallyConstant_of_pullback_univHomeo
import Definitions.hex_ed.hex_7e.Def_WeilConjectures_TraceFormula_FinitenessRadicialFrobHeavy1
import Definitions.hex_76.hex_a1.Def_WeilConjectures_TraceFormula_FinitenessNoethGeneric

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Generic local constancy descends along radicial extensions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.JShriek
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency.types false

section Radicial

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

theorem lcc_away_of_lcc_away_specExt [IsDomain R] [IsDomain B]
    (hE : IsFiniteRadicialExt R B (ringExpChar R)) {b : B} (hb : b ≠ 0) :
    ∃ c : R, c ≠ 0 ∧ ∀ M : SmallEtaleAbelianSheaf (Spec (.of R)),
      IsFiniteLocallyConstant ((smallEtalePullback (ιAway b)).obj
        ((smallEtalePullback (specExt R B)).obj M)) →
      IsFiniteLocallyConstant ((smallEtalePullback (ιAway c)).obj M) := by
  obtain ⟨n, c, hc⟩ := hE.2.2 b
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact hb ((pow_eq_zero_iff (pow_ne_zero n (by rw [ringExpChar]; omega))).mp hc.symm)
  refine ⟨c, hc0, fun M hM ↦ ?_⟩
  have hdvd : b ∣ algebraMap R B c := by
    rw [hc]
    exact dvd_pow_self b (pow_ne_zero n (by rw [ringExpChar]; omega))
  have h1 : IsFiniteLocallyConstant ((smallEtalePullback (ιAway (algebraMap R B c))).obj
      ((smallEtalePullback (specExt R B)).obj M)) := by
    obtain ⟨d, hd⟩ := hdvd
    rw [hd]
    exact lcc_away_mul hM d
  letI := (Localization.awayMap (algebraMap R B) c).toAlgebra
  have : IsDomain (Localization.Away c) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hc0)
  have hE' := hE.away c
  rw [← ringExpChar_eq_of_injective (algebraMap R (Localization.Away c))
    (IsLocalization.injective (Localization.Away c)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hc0))] at hE'
  have : IsIntegralHom (specExt (Localization.Away c) (Localization.Away (algebraMap R B c))) :=
    isIntegralHom_spec hE'
  have : UniversallyInjective (specExt (Localization.Away c)
      (Localization.Away (algebraMap R B c))) := universallyInjective_spec hE'
  have : Surjective (specExt (Localization.Away c) (Localization.Away (algebraMap R B c))) :=
    surjective_spec hE'
  refine WeilConjectures.TraceFormula.Finiteness.isFiniteLocallyConstant_of_pullback_univHomeo _
    (etaleLocalLiftHyp_of_isFiniteRadicialExt hE') _ ?_
  have hsq : ιAway (algebraMap R B c) ≫ specExt R B =
      specExt (Localization.Away c) (Localization.Away (algebraMap R B c)) ≫ ιAway c := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext x
    simp [RingHom.algebraMap_toAlgebra, Localization.awayMap, IsLocalization.Away.map]
  exact (isFiniteLocallyConstant_iso
    (((smallEtalePullbackComp (ιAway (algebraMap R B c)) (specExt R B)).app M).symm ≪≫
      (pullbackEqIso hsq).app M ≪≫ (smallEtalePullbackComp _ (ιAway c)).app M)).mp h1

end Radicial

end WeilConjectures.TraceFormula.Finiteness


