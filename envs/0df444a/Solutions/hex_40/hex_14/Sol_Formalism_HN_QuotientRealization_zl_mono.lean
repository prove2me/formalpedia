-- Prove2me | solution 1 for Formalism.HN.QuotientRealization.zl_mono
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T06:48:24.373812+00:00
-- url     : https://prove2.me/submissions/5215389b-5989-4401-8317-82e775d928cc

import Definitions.hex_a4.hex_26.Def_Formalism_HarderNarasimhan_QuotRealize
import Definitions.hex_84.hex_b6.Def_Formalism_LatticeSlopes_ExistsSaturatedSlopeEqMuMax
import Definitions.hex_44.hex_c2.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DiscreteSpanOfLinIndep
import Definitions.hex_f0.hex_f5.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_PlaceSplit
import Definitions.hex_77.hex_1c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SlopeIneqMean
import Definitions.hex_1a.hex_c5.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_QuotRealize

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField Matrix
noncomputable section
open Formalism Formalism.HN
open Formalism.HN.QuotientRealization
namespace Formalism.HN.QuotientRealization
theorem _root_.solution {R V E : Type*} [Ring R] [AddCommGroup V] [Module R V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (ρ : V →+ E) {N N' : Submodule R V}
    (h : N ≤ N') : zl ρ N ≤ zl ρ N' := by
  rintro x ⟨y, hy, rfl⟩
  exact ⟨y, h hy, rfl⟩
end Formalism.HN.QuotientRealization
