-- Prove2me | solution 1 for Formalism.L2.Col.ocbPhi_forb_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:43:39.356142+00:00
-- url     : https://prove2.me/submissions/09a6b304-ed8f-4bf6-a1d9-c3485248c689

import Definitions.hex_9d.hex_90.Def_Formalism_LocalToGlobal_Columns_OcbBEntEntB
import Definitions.hex_0a.hex_77.Def_Formalism_LocalToGlobal_Columns_OcbPhiFIdxFPos
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
namespace Formalism.L2.Col
theorem _root_.solution {k₀ m t a p p' : ℕ} (hk : 1 ≤ k₀) (hm : 4 ≤ m) (hra : k₀ + m - 1 ≤ a) (hne : p ≠ p') (hp' : p' < a) :
    (a ≤ p ∨ (p' < k₀ + m - 1 ∧ p < a ∧ (k₀ + m - 1 ≤ p ∨ symIdx k₀ (m / 2 - 1) p' < symIdx k₀ (m / 2 - 1) p ∨
        (p' = k₀ + (m / 2 - 1) ∧ p < k₀))) ∨
      (k₀ + m - 1 ≤ p' ∧ p < a ∧ (p' - (k₀ + m - 1)) / t < (p - (k₀ + m - 1)) / t)) ↔ ¬ ocbAllow k₀ m t a p p' := by
  have hdiv : p ≤ p' → (p - (k₀ + m - 1)) / t ≤ (p' - (k₀ + m - 1)) / t :=
    fun h => Nat.div_le_div_right (by omega)
  unfold ocbAllow symIdx
  split_ifs <;> omega
end Formalism.L2.Col
