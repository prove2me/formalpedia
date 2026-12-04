-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.isCompact_scaled
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:51:53.064404+00:00
-- url     : https://prove2.me/submissions/5d366ea9-f3ef-4fde-a8c4-3d7e7e444440

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_ed.hex_8e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabfin
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Theorems.hex_e9.hex_6f.Thm_Formalism_MainNotions_Gaps_LevGap_isCompact_intAd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution (c : F) (hc : c ≠ 0) :
    IsCompact {a : 𝔸 | algebraMap F 𝔸 c * a ∈ intAd F} := by
  have e : {a : 𝔸 | algebraMap F 𝔸 c * a ∈ intAd F} =
      (fun y => algebraMap F 𝔸 c⁻¹ * y) '' (intAd F : Set 𝔸) := by
    ext a
    constructor
    · intro h
      refine ⟨_, h, ?_⟩
      show algebraMap F 𝔸 c⁻¹ * (algebraMap F 𝔸 c * a) = a
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    · rintro ⟨y, hy, rfl⟩
      show algebraMap F 𝔸 c * (algebraMap F 𝔸 c⁻¹ * y) ∈ intAd F
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
      exact hy
  rw [e]
  exact isCompact_intAd.image (continuous_const.mul continuous_id)
end Formalism.MainNotions.Gaps.LevGap
