-- Prove2me | Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
-- name    : Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T04:14:38.920656+00:00
-- url     : https://prove2.me/theorems/d4df2ba5-b8e9-5d94-b552-0d928c580cf2
-- title:
--   Int Basis
-- statement:
--   Definitions and structural lemmas for Int Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntBasis.lean

import Definitions.hex_2e.hex_5b.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBasis
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_28.hex_28.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_OrderOfSignGroupDvdTwo
import Definitions.hex_aa.hex_5a.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CardTrivialFirstComponent
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_20.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntRing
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits
namespace IntegralOrthonormalChange
variable {p : ℕ} [Fact p.Prime]
noncomputable def intRing (p : ℕ) [Fact p.Prime] : Subring ℂ_[p] :=
  _root_.UpperTheory.Reformulated.B.CapelliIdentity₂.intRing p
theorem emb_mem (D : D7) (τ : D.what₂.Tau) (x : D.host.E) : embT D τ x ∈ Qbar := by
  rw [mem_algebraicClosure_iff']
  exact (Algebra.IsIntegral.isIntegral x).map (embT D τ).toRatAlgHom
def embQ (D : D7) (τ : D.what₂.Tau) : D.host.E →+* Qbar := (embT D τ).codRestrict Qbar (emb_mem D τ)
end IntegralOrthonormalChange
end Formalism.L2.KerInert


