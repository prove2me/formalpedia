-- Prove2me | Definitions.hex_7c.hex_a9.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_ATransP
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_ATransP
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T15:28:28.367665+00:00
-- url     : https://prove2.me/theorems/7ca9138e-9b64-5368-8836-f693e4feaa01
-- title:
--   ATrans P
-- statement:
--   Definitions and structural lemmas for ATrans P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/RealArchimedeanBounds/ATransP.lean

import Definitions.hex_e9.hex_12.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_ATrans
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
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.Sd UpperTheory.V.Sd.Wc
open scoped Matrix NNReal
namespace UpperTheory.Esk
end UpperTheory.Esk


