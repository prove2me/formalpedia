-- Prove2me | Definitions.hex_7f.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_DeterminantOneCharacters_DeterminantOneConditionHolds
-- name    : Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_DeterminantOneCharacters_DeterminantOneConditionHolds
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T20:05:58.402298+00:00
-- url     : https://prove2.me/theorems/7feaf7d9-bc91-5ed1-8a3f-9f7f70644c6d
-- title:
--   Determinant One Condition Holds
-- statement:
--   Definitions and structural lemmas for Determinant One Condition Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/DeterminantOneCharacters/DeterminantOneConditionHolds.lean

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_7f.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_SphericalVectorMemFixedRight
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep
namespace PositivityTheory.RgJS
namespace LocalDeterminantOne
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
def locU (w : HeightOneSpectrum (𝓞 E)) : (w.adicCompletion E)ˣ →* (Af E)ˣ := Units.map (corner (sLoc E w))
end LocalDeterminantOne
end PositivityTheory.RgJS


