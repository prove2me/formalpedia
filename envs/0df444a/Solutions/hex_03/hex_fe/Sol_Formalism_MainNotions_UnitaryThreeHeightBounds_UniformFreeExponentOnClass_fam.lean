-- Prove2me | solution 1 for Formalism.MainNotions.UnitaryThreeHeightBounds.UniformFreeExponentOnClass.fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:15:36.097597+00:00
-- url     : https://prove2.me/submissions/6917b9d9-0ceb-4f4d-8444-10feb532caa9

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_78.hex_72.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_InstLocalRingSymplecticCoefficients
import Definitions.hex_1e.hex_5c.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_UnitaryThreeIrreduciblePoints
import Definitions.hex_d1.hex_aa.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_GradedCompletionLemmas
import Definitions.hex_4f.hex_05.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_GradedPowerSeriesLemmas
import Definitions.hex_63.hex_f7.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_UnitaryThreeHeightBounds
import Theorems.hex_3b.hex_fd.Thm_Formalism_MainNotions_UnitaryThreeHeightBounds_family_free_exponent_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TV
open Formalism Formalism.MainNotions Formalism.MainNotions.UnitaryThreeHeightBounds
variable (D : D7) (V : VData D)
variable {D}
variable (D)
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (VF : ∀ x (i : Fm.Ix x), VData (Fm.D x i))
namespace Formalism.MainNotions.UnitaryThreeHeightBounds
namespace UniformFreeExponentOnClass
theorem _root_.solution {𝒞 : ∀ D : D7, VData D → Prop} (h : UniformFreeExponentOnClass 𝒞) (C₃ : ℝ) (B₃ : ℕ) (C₂ : ℝ) (B₂ : ℕ) :
    ∃ C₁ C₂' : ℝ, ∀ {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (VF : ∀ x (i : Fm.Ix x), VData (Fm.D x i)),
      (∀ x (i : Fm.Ix x), 𝒞 (Fm.D x i) (VF x i)) → FamilyFreeExponentStatement Fm VF C₃ B₃ C₂ B₂ C₁ C₂' :=
  let ⟨C₁, C₂', h'⟩ := h C₃ B₃ C₂ B₂
  ⟨C₁, C₂', fun Fm VF hc => family_free_exponent_of Fm VF C₃ B₃ C₂ B₂ C₁ C₂' fun x i => h' _ _ (hc x i)⟩
end UniformFreeExponentOnClass
end Formalism.MainNotions.UnitaryThreeHeightBounds
