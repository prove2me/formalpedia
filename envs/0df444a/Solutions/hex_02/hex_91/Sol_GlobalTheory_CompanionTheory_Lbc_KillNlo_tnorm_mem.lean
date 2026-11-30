-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Lbc.KillNlo.tnorm_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:23:31.28002+00:00
-- url     : https://prove2.me/submissions/24530dfc-f43c-4ffe-b052-07f831059b01

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_59.hex_ba.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraExtra
import Definitions.hex_d5.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousInvOfPowEqOne
import Theorems.hex_76.hex_3c.Thm_GlobalTheory_CompanionTheory_Lbc_KillNlo_tnorm_zero
import Theorems.hex_96.hex_ca.Thm_GlobalTheory_CompanionTheory_Lbc_KillNlo_tnorm_succ
import Theorems.hex_c1.hex_cd.Thm_GlobalTheory_CompanionTheory_Lbc_KillNlo_pow_apply_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel Filter Topology PositivityTheory.Lbc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Lbc GlobalTheory.CompanionTheory.Lbc.KillNlo
variable {G : Type} [Group G]
namespace GlobalTheory.CompanionTheory.Lbc.KillNlo
theorem _root_.solution {H : Subgroup G} {θ : MulAut G} (h : H.map θ.toMonoidHom = H) (i : ℕ) {x : G}
    (hx : x ∈ H) : tnorm θ i x ∈ H := by
  induction i with
  | zero => rw [tnorm_zero]; exact H.one_mem
  | succ i ih => rw [tnorm_succ]; exact H.mul_mem ih (pow_apply_mem h i hx)
end GlobalTheory.CompanionTheory.Lbc.KillNlo
