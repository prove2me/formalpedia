-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_one_isUnramifiedAt_f62f250fa76a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:55:45.307173+00:00
-- url     : https://prove2.me/submissions/ffdaeed8-324e-425a-a6ba-2d33e063bd65

import Mathlib
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_39.hex_95.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_BaseChange
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
import Definitions.hex_f7.hex_25.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_UnitLevels_KrFieldExample
import Definitions.hex_df.hex_67.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_UnitLevels_KrCharsStatements

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open NumberField NumberField.InfinitePlace IsDedekindDomain ComplexConjugate
open GroundTheory.Global GroundTheory.Global.AdeleBaseChange
open scoped NumberField.AdeleRing nonZeroDivisors
variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GroundTheory.Heights₂.Theta
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) :
    IsUnramifiedAt (1 : HeckeCharacter E) w := by
  intro a _
  rfl
end GroundTheory.Heights₂.Theta
