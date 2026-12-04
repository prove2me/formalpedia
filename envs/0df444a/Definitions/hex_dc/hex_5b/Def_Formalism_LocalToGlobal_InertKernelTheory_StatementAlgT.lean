-- Prove2me | Definitions.hex_dc.hex_5b.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlgT
-- name    : Formalism_LocalToGlobal_InertKernelTheory_StatementAlgT
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T13:36:27.380264+00:00
-- url     : https://prove2.me/theorems/dc5b877d-170f-502a-93ba-a4ba624fdd9a
-- title:
--   Statement Alg T
-- statement:
--   Definitions and structural lemmas for Statement Alg T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/StatementAlgT.lean

import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.L2.Ker
def AlgTAll : Prop :=
  ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (χ : Formalism.MainNotions.TaylorLogMetric.IdE D → ℂ),
    Formalism.MainNotions.TaylorLogMetric.IsCurveIdeal D cc → Formalism.MainNotions.TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ → Formalism.MainNotions.TaylorLogMetric.IsChi D χ → B.AlgT χ
end Formalism.L2.KerInert


