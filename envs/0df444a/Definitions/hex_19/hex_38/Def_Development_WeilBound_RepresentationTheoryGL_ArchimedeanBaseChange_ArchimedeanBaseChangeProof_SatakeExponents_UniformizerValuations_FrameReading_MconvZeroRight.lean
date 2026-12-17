-- Prove2me | Definitions.hex_19.hex_38.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_MconvZeroRight
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_MconvZeroRight
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:43:59.06833+00:00
-- url     : https://prove2.me/theorems/193849cf-5c6a-5a7b-8fbb-589db1ff999a
-- title:
--   Mconv Zero Right
-- statement:
--   Definitions and structural lemmas for Mconv Zero Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/MconvZeroRight.lean

import Definitions.hex_05.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameL
import Theorems.hex_fe.hex_08.Thm_Formalism_FourierDecayAlt_P_B2x6_ent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 1000000
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical
namespace PositivityTheory.Rg.BcB.F.Rd
attribute [local instance] PositivityTheory.Rg.BcB.F.borelF
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def fac {κ : Pl E → Type} {a b : ℕ} (P : Finset (Pl E)) (L : LM κ a b) (x y : ∀ w : P, κ w) (h : Hf E a b)
    (w : Pl E) : ℂ :=
  L.ent P x y w (atW w h) * if IsSplitAt w then L.t w (atW w (thP E a b h)) else 1
end PositivityTheory.Rg.BcB.F.Rd
end


