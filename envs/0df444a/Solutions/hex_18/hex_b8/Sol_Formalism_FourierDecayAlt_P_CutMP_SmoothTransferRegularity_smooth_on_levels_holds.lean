-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.smooth_on_levels_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:42:29.307312+00:00
-- url     : https://prove2.me/submissions/ae4ec159-9de2-47b9-96c7-1fa30d855415

import Definitions.hex_c4.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpCapLOfOf
import Definitions.hex_52.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordFamilySymbolHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
theorem _root_.solution : CkLevOn := by
  intro k r m Dm E _ _ f hf g₀ hg₀
  have hg₀' : g₀ ∈ Q.Glev k r 0 ∩ Dm := ⟨⟨hg₀.1, fun a ha => absurd ha (Nat.not_lt_zero _)⟩, hg₀.2⟩
  obtain ⟨U, F, hU, hgU, hF, hfF⟩ := hf g₀ hg₀'
  exact ⟨U, F, hU, hgU, by exact_mod_cast hF, fun g hg hgG => hfF g hg ⟨hgG, fun a ha => absurd ha (Nat.not_lt_zero _)⟩⟩
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
