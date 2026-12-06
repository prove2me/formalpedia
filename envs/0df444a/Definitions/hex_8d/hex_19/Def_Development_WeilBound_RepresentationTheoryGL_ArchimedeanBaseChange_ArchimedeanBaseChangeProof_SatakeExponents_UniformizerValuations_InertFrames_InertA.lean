-- Prove2me | Definitions.hex_8d.hex_19.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertFrames_InertA
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertFrames_InertA
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:22:59.332742+00:00
-- url     : https://prove2.me/theorems/8d19cb87-72de-5ef5-8d6a-7388ecaf2cb0
-- title:
--   Inert A
-- statement:
--   Definitions and structural lemmas for Inert A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/InertFrames/InertA.lean

import Definitions.hex_08.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameInert
import Definitions.hex_65.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_LRSplit
import Definitions.hex_78.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_Chebotarev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Pointwise
namespace PositivityTheory.Rg.BcB.F.Inert
namespace InertPlacesInfinite
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
abbrev inertSet (E : Type) [Field E] [NumberField E] [IsCMField E] :
    Set (HeightOneSpectrum (𝓞 (maximalRealSubfield E))) :=
  GroundTheory.Global.chebotarevSet (K := maximalRealSubfield E) (L := E) {IsCMField.complexConj E}
end InertPlacesInfinite
end PositivityTheory.Rg.BcB.F.Inert
end


