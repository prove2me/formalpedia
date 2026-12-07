-- Prove2me | solution 1 for Formalism.BasicNotions.CmpTie.frobenius_crystalline_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:59:22.219738+00:00
-- url     : https://prove2.me/submissions/b426d407-6d34-4c20-bc8f-4052a15dfa4c

import Definitions.hex_9a.hex_55.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_CFDefs
import Definitions.hex_12.hex_71.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_CFPlain
import Theorems.hex_c0.hex_5f.Thm_Cmp6_compat_native
import Theorems.hex_83.hex_34.Thm_P2M_Formalism_BasicNotions_CmpTie_Compat__B_139dece495e2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.CmpTie
open Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
variable (l : ℕ) [Fact l.Prime]
set_option maxRecDepth 20000
namespace Formalism.BasicNotions.CmpTie
theorem _root_.solution : ∀ b : Per.Bcris l, equivCrystalline l (Per.φB l b) = Per6.φB l (equivCrystalline l b) := by
  intro b
  exact (Cmp6.compat_native l).2.2.2.2.2.2.1 b
end Formalism.BasicNotions.CmpTie
