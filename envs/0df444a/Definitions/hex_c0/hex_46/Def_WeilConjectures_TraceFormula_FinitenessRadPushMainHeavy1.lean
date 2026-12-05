-- Prove2me | Definitions.hex_c0.hex_46.Def_WeilConjectures_TraceFormula_FinitenessRadPushMainHeavy1
-- name    : WeilConjectures_TraceFormula_FinitenessRadPushMainHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:20:34.38293+00:00
-- url     : https://prove2.me/theorems/c0460b7c-5695-5ba1-9b69-b3e622549817
-- title:
--   Étale-local lifting for purely inseparable maps
-- statement:
--   For a purely inseparable factor $\beta$, `EtaleLocalLiftHyp (Spec.map β)` holds (`etaleLocalLiftHyp_of_isPurelyInsepFactor`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_17.hex_81.Thm_WeilConjectures_TraceFormula_Finiteness_etaleLocalLiftHyp_of_sandwich
import Theorems.hex_bd.hex_35.Thm_WeilConjectures_TraceFormula_Finiteness_exists_frobSandwich_of_finite
import Theorems.hex_2d.hex_8a.Thm_WeilConjectures_TraceFormula_Finiteness_isFrobPow_spec
import Definitions.hex_0e.hex_52.Def_WeilConjectures_TraceFormula_FinitenessRadPushMain

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Étale-local lifting for purely inseparable maps -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem etaleLocalLiftHyp_of_isPurelyInsepFactor {C D : CommRingCat.{0}} (β : C ⟶ D)
    (hβ : IsPurelyInsepFactor β) : EtaleLocalLiftHyp (Spec.map β) := by
  obtain ⟨hfin, hinj, q, hq, hq0, hpow⟩ := hβ
  by_cases hC : Nontrivial C
  · have : Fact q.Prime := ⟨hq⟩
    have : CharP C q := (CharP.charP_iff_prime_eq_zero hq).2 hq0
    have : CharP D q := charP_of_injective_ringHom (f := β.hom) hinj q
    obtain ⟨N, φ, -, hφ2⟩ := WeilConjectures.TraceFormula.Finiteness.exists_frobSandwich_of_finite β.hom hfin hinj q hpow
    let ψ : ZMod q →+* C := ZMod.castHom (dvd_refl q) C
    let fT : Spec C ⟶ Spec (.of (ZMod q)) := Spec.map (CommRingCat.ofHom ψ)
    have hV' := WeilConjectures.TraceFormula.Finiteness.isFrobPow_spec q N D (β.hom.comp ψ)
    have e : Spec.map β ≫ fT = Spec.map (CommRingCat.ofHom (β.hom.comp ψ)) := by
      rw [← Spec.map_comp]
      rfl
    rw [← e] at hV'
    refine WeilConjectures.TraceFormula.Finiteness.etaleLocalLiftHyp_of_sandwich (Spec.map β) fT (Spec.map (CommRingCat.ofHom φ)) _ hV' ?_
    rw [← Spec.map_comp]
    congr 1
    ext d
    exact (hφ2 d).trans (iterateFrobenius_def (R := D) (p := q) (n := N) d).symm
  · intro U' f' _ u'
    exfalso
    have : Subsingleton C := not_nontrivial_iff_subsingleton.1 hC
    have : Subsingleton D := by
      refine ⟨fun a b ↦ ?_⟩
      have h01 : (1 : D) = 0 := by
        rw [← map_one β.hom, ← map_zero β.hom, Subsingleton.elim (1 : C) 0]
      rw [← mul_one a, ← mul_one b, h01, mul_zero, mul_zero]
    have : IsEmpty (Spec D) := inferInstanceAs (IsEmpty (PrimeSpectrum D))
    exact IsEmpty.false (f' u')

end WeilConjectures.TraceFormula.Finiteness


