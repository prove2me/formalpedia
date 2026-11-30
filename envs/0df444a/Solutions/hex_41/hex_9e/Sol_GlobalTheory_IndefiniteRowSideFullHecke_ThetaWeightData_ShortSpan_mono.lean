-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightData.ShortSpan.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:07:39.547983+00:00
-- url     : https://prove2.me/submissions/f05775d7-a1db-46c4-b629-8fbf5e2d3e3b

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_b4.hex_cf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdaptedStandardBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightData
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
variable {Xo c} {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r)
namespace GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightData
namespace ShortSpan
theorem _root_.solution {x : ℝ} {G : WTZ E} {S : Set (Rul Xo c)} {A A' B B' : ℝ} (h : ShortSpan U x G S A A')
    (hA : A ≤ B) (hA' : A' ≤ B') : ShortSpan U x G S B B' := by
  obtain ⟨h1, h2, ⟨Na, h3, h4, h5⟩, h6⟩ := h
  exact ⟨h1, fun f hf Z σ z hz => (h2 f hf Z σ z hz).trans (Real.exp_le_exp.2 hA), ⟨Na, h3, h4.trans hA', h5⟩, h6⟩
end ShortSpan
end GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightData
