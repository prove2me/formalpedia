-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_AlgHeckeCharacter_modulus_le_conductor_b60e7619a7d9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:06:25.67552+00:00
-- url     : https://prove2.me/submissions/03f035ca-559b-44f3-9387-aa0c87750954

import Mathlib
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_df.hex_67.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_UnitLevels_KrCharsStatements
import Definitions.hex_e4.hex_27.Def_GroundTheory_HeightsAndTheta_Theta_AlgebraicHecke_Characters
import Theorems.hex_18.hex_33.Thm_P2M_GroundTheory_Heights__Theta_AlgHeckeCharacter_isDefinedModulo_modulus_51313857707d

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
open NumberField NumberField.InfinitePlace IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  ComplexConjugate WithZero
open GroundTheory.Global
open scoped nonZeroDivisors
variable (E : Type*) [Field E] [NumberField E]
variable (LL : Type*) [Field LL] (ι : LL →+* ℂ)
open GroundTheory.Heights₂.Theta.AlgHeckeCharacter
variable {E LL ι} (ch : AlgHeckeCharacter E LL ι)
namespace GroundTheory.Heights₂.Theta.AlgHeckeCharacter
theorem _root_.solution : ch.modulus ≤ ch.conductor :=
  le_sSup ch.isDefinedModulo_modulus
end GroundTheory.Heights₂.Theta.AlgHeckeCharacter
