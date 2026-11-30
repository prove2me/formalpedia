-- Prove2me | solution 1 for PI.IsoDetW.Loc.rlen_mulR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T09:50:33.875618+00:00
-- url     : https://prove2.me/submissions/d96ff57e-4324-43cb-8d07-f1b9e53a4234

import Mathlib
import Definitions.hex_4a.hex_44.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDeterminant_AlgebraMapMemCI
import Definitions.hex_d8.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDeterminant_SpanSingletonAlgebraMap
import Theorems.hex_7b.hex_0c.Thm_PI_IsoDetW_Loc_mulR_injective
import Theorems.hex_30.hex_1c.Thm_PI_IsoDetW_Loc_mulR_sat
import Theorems.hex_7b.hex_ad.Thm_PI_IsoDetW_Loc_map_mulR
import Theorems.hex_d4.hex_91.Thm_PI_IsoDetW_Loc_relativeLength_localized_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IsoDetW PI.IsoDetW.Loc
open PI.IsoDetDefs IsDedekindDomain
variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
local notation "FI" => FractionalIdeal (nonZeroDivisors R) K
namespace PI.IsoDetW.Loc
theorem _root_.solution (P : HeightOneSpectrum R) {a : K} (ha : a ≠ 0) (I J : FI) :
    relative₂ (localization₂ P.asIdeal ((FractionalIdeal.spanSingleton _ a * I : FI) : Submodule R K))
      (localization₂ P.asIdeal ((FractionalIdeal.spanSingleton _ a * J : FI) : Submodule R K)) =
    relative₂ (localization₂ P.asIdeal (I : Submodule R K)) (localization₂ P.asIdeal (J : Submodule R K)) := by
  rw [← map_mulR, ← map_mulR]
  exact relativeLength_localized_map P.asIdeal (mulR a) (mulR_injective ha) (mulR_sat P.asIdeal a) _ _
end PI.IsoDetW.Loc
