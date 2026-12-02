-- Prove2me | solution 1 for UpperTheory.KStar.nuBudget_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:05:51.214312+00:00
-- url     : https://prove2.me/submissions/4598f16e-7296-4051-a955-af7f65e73338

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_ba.hex_50.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistedPlaces
import Definitions.hex_66.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_NuRecord
import Definitions.hex_b0.hex_23.Def_Development_AutomorphicArithmetic_CyclotomicBounds_CyclotomicOrders_NuHost
import Theorems.hex_d8.hex_a0.Thm_UpperTheory_Mu_budget_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions
open UpperTheory UpperTheory.KStar
namespace UpperTheory.KStar
theorem _root_.solution (D : D7) : nuBudget D ≤ 2 * Real.log D.R.n + Real.log D.R.t + Real.log D.R.r :=
  UpperTheory.Mu.budget_le D.host
end UpperTheory.KStar
