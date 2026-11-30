-- Prove2me | solution 1 for PositivityTheory.RgBcC.lef_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:07:39.266124+00:00
-- url     : https://prove2.me/submissions/93038be0-e070-4982-90e3-11ad820177c4

import Definitions.hex_00.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_IsMultZero
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate ComplexOrder
open PositivityTheory PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G th tw hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace PositivityTheory.RgBcC
theorem _root_.solution (h0 : CxEx) (h1 : VCSt) (h2 : LSt) : Lef := by
  intro n lam hlam
  obtain ⟨E, Fr, ε, ι, S, Γ, T, h⟩ := h0 n lam hlam
  exact ⟨E, T, h.TK, h.Tiso, h.Tsq, fun μ _ k val τ hk =>
    ⟨h1 n lam E Fr ε ι S Γ T h μ k val τ hk, h2 n lam E Fr ε ι S Γ T h μ k val τ hk⟩⟩
end PositivityTheory.RgBcC
