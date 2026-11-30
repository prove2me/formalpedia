-- Prove2me | solution 1 for PositivityTheory.PfBern.cocyclesToWachVectorsExponent.trAnti_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:54:03.831373+00:00
-- url     : https://prove2.me/submissions/3b0331ab-33a6-46e3-ae04-91b82d76e661

import Mathlib
import Definitions.hex_0c.hex_20.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_TheoremAFromLeviTranspose_TheoremAOfLeviTranspose
import Definitions.hex_86.hex_82.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_LeviTransposeDistributions_BoundOneTwo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology Filter ValuativeRel GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.GelfandKazhdan PositivityTheory.PfBern.ThmA
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.cocyclesToWachVectorsExponent
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.PfBern.cocyclesToWachVectorsExponent
theorem _root_.solution {m : ℕ} (T : SB (GL (Fin m) k) →ₗ[ℂ] ℂ) :
    TrAnti T ↔ ∀ φ, T (pull trHomeo φ) = -T φ := by
  constructor
  · intro h φ
    exact h φ _ fun x y hy => by
      have : y = trGL x := Units.ext hy
      rw [this]
      rfl
  · intro h φ ψ hψ
    have e : ψ = pull trHomeo φ := Subtype.ext (funext fun x => hψ x (trGL x) rfl)
    rw [e]
    exact h φ
end PositivityTheory.PfBern.cocyclesToWachVectorsExponent
