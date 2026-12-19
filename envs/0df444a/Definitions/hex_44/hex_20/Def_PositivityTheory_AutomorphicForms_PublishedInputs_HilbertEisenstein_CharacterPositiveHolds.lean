-- Prove2me | Definitions.hex_44.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_CharacterPositiveHolds
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_CharacterPositiveHolds
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T16:28:40.453803+00:00
-- url     : https://prove2.me/theorems/4420b0bd-1498-5e79-bcb8-1a58e2c61ab4
-- title:
--   Character Positive Holds
-- statement:
--   Definitions and structural lemmas for Character Positive Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/CharacterPositiveHolds.lean

import Definitions.hex_72.hex_75.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_HcToIdele
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base
open scoped Matrix
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published GroundTheory.LocalField
namespace UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.CharacterPositivity
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
end UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.CharacterPositivity
namespace UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein
open L4 CharacterPositivity
end UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein


