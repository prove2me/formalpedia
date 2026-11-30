-- Prove2me | solution 1 for Formalism.L2.Ker.I3.JetMomEq.momentLawUnderBasisChange_iff_largerSupportMomentCondition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:22:48.798568+00:00
-- url     : https://prove2.me/submissions/963d18f5-6fb0-4b94-9d8f-3487ac492bcb

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_83.hex_14.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.I3 Formalism.L2.Ker.I3.JetMomEq
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.Ker.I3.JetMomA
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : IdE D → ℂ)
namespace Formalism.L2.Ker.I3.JetMomEq
theorem _root_.solution :
    (∀ (q : ℕ) [Fact q.Prime], JetMomA.SplitK D q → Nat.Coprime (Ideal.absNorm cc) q →
      ∀ lam : Qbar →+* ℂ_[q], MomentLawUnderBasisChange B χ lam) ↔ LargerSupportMomentCondition D cc δ (B.eNat χ) := by
  constructor
  · intro h p _ lam hs hcop
    exact h p hs hcop lam
  · intro h q _ hs hcop lam
    exact h q lam hs hcop
end Formalism.L2.Ker.I3.JetMomEq
