-- Prove2me | Definitions.hex_48.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_KerTransAll
-- name    : Formalism_LocalToGlobal_InertKernelTheory_KerTransAll
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T10:24:35.48832+00:00
-- url     : https://prove2.me/theorems/48737c48-8507-5877-9fe7-546eac5ae002
-- title:
--   Ker Trans All
-- statement:
--   Definitions and structural lemmas for Ker Trans All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/KerTransAll.lean

import Definitions.hex_0c.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlg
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
open NumberField Formalism.BasicNotions Classical
open Formalism.L2.Th1.H (taylorMv tens4 kernel4 alphaQ stdH matH)
def KerTransAll : Prop :=
  ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Ker.Base D cc δ),
    Formalism.MainNotions.TaylorLogMetric.IsCurveIdeal D cc → Formalism.MainNotions.TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ → KerTransAlg B
end Formalism.L2.KerInert


