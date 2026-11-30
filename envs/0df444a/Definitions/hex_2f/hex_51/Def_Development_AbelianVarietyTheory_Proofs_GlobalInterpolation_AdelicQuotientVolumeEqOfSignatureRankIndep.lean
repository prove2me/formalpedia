-- Prove2me | Definitions.hex_2f.hex_51.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicQuotientVolumeEqOfSignatureRankIndep
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicQuotientVolumeEqOfSignatureRankIndep
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T16:14:15.17321+00:00
-- url     : https://prove2.me/theorems/2f5132b9-2a74-43ad-b5f9-e274943379b4
-- title:
--   Adelic Quotient Volume Eq Of Signature Rank Indep
-- statement:
--   Definitions and structural lemmas for Adelic Quotient Volume Eq Of Signature Rank Indep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdelicQuotientVolumeEqOfSignatureRankIndep.lean

import Mathlib
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_c7.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_Lemmas
import Definitions.hex_c5.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RetieVolTieGAndCdScaleTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Glob
end GlobalTheory.Glob


