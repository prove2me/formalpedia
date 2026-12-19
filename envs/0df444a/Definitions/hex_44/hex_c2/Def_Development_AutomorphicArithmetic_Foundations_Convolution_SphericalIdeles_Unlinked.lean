-- Prove2me | Definitions.hex_44.hex_c2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalIdeles_Unlinked
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SphericalIdeles_Unlinked
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T02:38:47.706934+00:00
-- url     : https://prove2.me/theorems/44c29101-89b2-5204-9450-d330f68fc631
-- title:
--   Unlinked
-- statement:
--   Definitions and structural lemmas for Unlinked, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalIdeles/Unlinked.lean

import Mathlib
import Definitions.hex_b4.hex_6d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalIdeles_RamDefs
import Definitions.hex_c4.hex_cc.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_JacquetShalikaBound
import Definitions.hex_43.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_AbsoluteCharacterNorms_UnitExponentHolds
import Definitions.hex_f4.hex_24.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_SatakeTwists_SatakeTwistHolds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep UpperTheory.CBC


