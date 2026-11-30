-- Prove2me | Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsSigma
-- name    : Formalism_LocalToGlobal_InertKernelTheory_DefsSigma
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T06:39:41.075075+00:00
-- url     : https://prove2.me/theorems/ceff80a8-b42c-434e-8620-ecf1d19f2374
-- title:
--   Defs Sigma
-- statement:
--   Definitions and structural lemmas for Defs Sigma, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/DefsSigma.lean

import Mathlib
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_d7.hex_dd.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_SemiChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.KerInert.Sigma
open NumberField Formalism.BasicNotions
def InvAlg : Prop :=
  ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), Formalism.MainNotions.TaylorLogMetric.IsCurveIdeal D cc → Formalism.MainNotions.TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ →
    ∀ L : PeriodPair, L.lattice.toAddSubgroup = Formalism.MainNotions.TaylorLogMetric.lamOf D cc δ →
      L.g₂ ∈ Formalism.MainNotions.TaylorLogMetric.Qbar ∧ L.g₃ ∈ Formalism.MainNotions.TaylorLogMetric.Qbar
def SecondEisensteinAlgebraic : Prop :=
  ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), Formalism.MainNotions.TaylorLogMetric.IsCurveIdeal D cc → Formalism.MainNotions.TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ →
    ∀ L : PeriodPair, L.lattice.toAddSubgroup = Formalism.MainNotions.TaylorLogMetric.lamOf D cc δ →
      Formalism.L2.Th1.F.s2 L ∈ Formalism.MainNotions.TaylorLogMetric.Qbar
end Formalism.L2.KerInert.Sigma


