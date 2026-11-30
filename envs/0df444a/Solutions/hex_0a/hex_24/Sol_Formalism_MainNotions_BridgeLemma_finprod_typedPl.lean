-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.finprod_typedPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:42:59.255769+00:00
-- url     : https://prove2.me/submissions/1a3e8f37-d969-4204-a693-78bc46ac0ce3

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Theorems.hex_1f.hex_d9.Thm_Formalism_MainNotions_BridgeLemma_splitsCompl_down
import Theorems.hex_84.hex_4a.Thm_Formalism_MainNotions_BridgeLemma_finite_plOver
import Theorems.hex_b9.hex_44.Thm_Formalism_MainNotions_BridgeLemma_finprod_plOver
import Theorems.hex_b7.hex_db.Thm_Formalism_MainNotions_BridgeLemma_disjoint_plOver
import Theorems.hex_ad.hex_6e.Thm_Formalism_MainNotions_BridgeLemma_finrank_hostF_eq
import Theorems.hex_54.hex_df.Thm_Formalism_MainNotions_BridgeLemma_typedPl_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField IsDedekindDomain
variable (D : D7)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (h0 : SplitsE D (D.host.g 0)) (h1 : SplitsE D (D.host.g 1)) (φ : ℝ → ℝ) :
    ∏ᶠ p ∈ typedPl D, φ (Ideal.absNorm p.asIdeal : ℝ) =
      φ (D.host.g 0 : ℝ) ^ D.R.f * φ (D.host.g 1 : ℝ) ^ D.R.f := by
  have hF0 : SplitsCompl D.host.F (D.host.g 0) := splitsCompl_down D.host.F D.host.E _ (D.host.g_prime 0) h0
  have hF1 : SplitsCompl D.host.F (D.host.g 1) := splitsCompl_down D.host.F D.host.E _ (D.host.g_prime 1) h1
  rw [typedPl_eq, finprod_mem_union (disjoint_plOver _ (D.host.g_prime 0) (D.host.g_prime 1) D.host.g_ne)
    (finite_plOver _ (D.host.g_prime 0)) (finite_plOver _ (D.host.g_prime 1)),
    finprod_plOver _ (D.host.g_prime 0) hF0, finprod_plOver _ (D.host.g_prime 1) hF1, finrank_hostF_eq]
end Formalism.MainNotions.BridgeLemma
