-- Prove2me | solution 1 for GlobalTheory.DiscSpec.Model.discreteSpectrum_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:35:04.559757+00:00
-- url     : https://prove2.me/submissions/2dc799b7-2e77-46ff-8c80-69fe37a940f0

import Mathlib
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Definitions.hex_11.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOneOfInfOfVal
import Definitions.hex_aa.hex_fb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsDiscreteOfIsNormalised_4239c47e35479b35
import Theorems.hex_2c.hex_e1.Thm_GlobalTheory_DiscSpec_Model_eq_of_iso
import Theorems.hex_19.hex_ad.Thm_GlobalTheory_DiscSpec_Model_iso_of_isSpehOf_one
import Theorems.hex_28.hex_bb.Thm_GlobalTheory_DiscSpec_Model_isDiscrete_of_isNormalised
import Theorems.hex_dd.hex_8e.Thm_GlobalTheory_DiscSpec_Model_isUnitary_of_isNormalised
import Theorems.hex_fa.hex_dc.Thm_GlobalTheory_DiscSpec_Model_hasSpehComp_rank_one
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_5f.hex_96.Thm_GlobalTheory_DiscSpec_IsSpehOf_mul_eq
import Theorems.hex_30.hex_2b.Thm_GlobalTheory_DiscSpec_isIsoGL_iff
import Theorems.hex_cf.hex_20.Thm_GlobalTheory_DiscSpec_isNormalised_of_isDiscrete
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_DiscSpec_isSpehOf_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host MeasureTheory Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.IdeleCovolume
open GlobalTheory GlobalTheory.DiscSpec GlobalTheory.DiscSpec.Model
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.DiscSpec.Model
theorem _root_.solution :
    (∀ V : Submodule ℂ (Sm E 1), IsDiscrete V →
      ∃ (a d : ℕ) (π : CuspSub E a), π.IsUnitary ∧ IsNormalised π ∧ IsSpehOf V π d) ∧
    (∀ (a d : ℕ) (π : CuspSub E a), d * a = 1 → IsNormalised π →
      ∃! V : Submodule ℂ (Sm E 1), IsDiscrete V ∧ IsSpehOf V π d) ∧
    (∀ V : Submodule ℂ (Sm E 1), IsDiscrete V → ∀ (a d a' d' : ℕ) (π : CuspSub E a) (π' : CuspSub E a'),
      IsNormalised π → IsNormalised π' → IsSpehOf V π d → IsSpehOf V π' d' →
        d = d' ∧ (⟨a, CG.mk π⟩ : Σ b, CG E b) = ⟨a', CG.mk π'⟩) ∧
    (∀ V V' : Submodule ℂ (Sm E 1), IsDiscrete V → IsDiscrete V' → IsIsoGL V V' → V = V') ∧
    ∀ V : Submodule ℂ (Sm E 1), IsDiscrete V → ∀ (a d : ℕ) (π : CuspSub E a),
      IsNormalised π → IsSpehOf V π d → HasSpehComp V π d := by
  have key : ∀ {V : Submodule ℂ (Sm E 1)} (hV : IsDiscrete V) {π : CuspSub E 1}, IsSpehOf V π 1 → π = toCusp hV :=
    fun hV π h => eq_of_iso (iso_of_isSpehOf_one (π' := toCusp hV) h)
  refine ⟨fun V hV => ?_, fun a d π h hn => ?_, fun V hV a d a' d' π π' _ _ e e' => ?_, fun V V' hV hV' h => ?_,
    fun V hV a d π _ e => ?_⟩
  · have hn : IsNormalised (toCusp hV) := isNormalised_of_isDiscrete hV
    exact ⟨1, 1, toCusp hV, isUnitary_of_isNormalised hn, hn, isSpehOf_one (toCusp hV)⟩
  · obtain ⟨rfl, rfl⟩ := mul_eq_one.1 h
    exact ⟨π.V, ⟨isDiscrete_of_isNormalised hn, isSpehOf_one π⟩, fun V hV => by rw [key hV.1 hV.2]; rfl⟩
  · obtain ⟨rfl, rfl⟩ := mul_eq_one.1 e.mul_eq
    obtain ⟨rfl, rfl⟩ := mul_eq_one.1 e'.mul_eq
    rw [key hV e, key hV e']
    exact ⟨rfl, rfl⟩
  · exact congrArg CuspSub.V (eq_of_iso ((isIsoGL_iff (toCusp hV) (toCusp hV')).1 h))
  · obtain ⟨rfl, rfl⟩ := mul_eq_one.1 e.mul_eq
    rw [key hV e]
    exact hasSpehComp_rank_one (toCusp hV)
end GlobalTheory.DiscSpec.Model
