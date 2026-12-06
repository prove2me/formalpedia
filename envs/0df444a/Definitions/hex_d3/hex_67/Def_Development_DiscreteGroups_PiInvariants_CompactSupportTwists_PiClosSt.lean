-- Prove2me | Definitions.hex_d3.hex_67.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiClosSt
-- name    : Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiClosSt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:14:29.162214+00:00
-- url     : https://prove2.me/theorems/d3679052-8e84-5d6e-af05-77ff9365dced
-- title:
--   Pi Clos St
-- statement:
--   Definitions and structural lemmas for Pi Clos St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiClosSt.lean

import Definitions.hex_cb.hex_3c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_PowerBoundFastDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
namespace DiscreteGroups.T1.G
attribute [local instance] borelH
def PiClosureInv : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 1 ≤ n →
  ∀ (D : Dom E n 0) (π : CuspSub E n), ThetaFix π → ∀ (ι : Type) [Fintype ι] (ψ : ι → Sm E n) (u : ι → ℝ → ℂ)
  (z : H E n 0) (f : Hs (ι := ι) D), (∀ i, ψ i ∈ π.V ∧ Continuous (u i) ∧ HasCompactSupport (u i)) →
  (∀ i, (f i : H E n 0 → ℂ) =ᵐ[D.ν] fun x => (ψ i).1 (x * z).1 * u i (ldet (x * z))) → f ∈ piSp D π ι
end DiscreteGroups.T1.G
end


