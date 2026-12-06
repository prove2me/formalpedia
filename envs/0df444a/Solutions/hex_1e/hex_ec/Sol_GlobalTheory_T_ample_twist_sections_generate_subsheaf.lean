-- Prove2me | solution 1 for GlobalTheory.T.ample_twist_sections_generate_subsheaf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:48:11.836733+00:00
-- url     : https://prove2.me/submissions/4509a1a5-c24e-4ee5-ab4a-fe9e9fdd0cdb

import Mathlib
import Definitions.hex_3c.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AmpleTwistSectionsGenerateSubsheaf
import Mathlib
import Definitions.hex_48.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenHom
import Definitions.hex_d7.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AmpleTwistSectionsGenerateSubsheafStatement
import Theorems.hex_b1.hex_3c.Thm_GlobalTheory_CompanionTheory_GE_TwGen_le_of_genSub_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.TwGen
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X : Scheme.{0}} [IsNoetherian X] {H : ReciprocityTheory.ChartRestriction.G.Semi.LB X} (hA : GlobalTheory.IsAmpleLB H) {P : X.Modules} (S : Subobject P), IsCoherent (S : X.Modules) → ∃ n₀ : ℤ, ∀ n, n₀ ≤ n → ∀ B : Subobject P, (∀ b ∈ twSecs H n S, genSub hA.isLB n b ≤ B) → S ≤ B := by
  first | exact @GlobalTheory.CompanionTheory.GE.TwGen.le_of_genSub_le | exact GlobalTheory.CompanionTheory.GE.TwGen.le_of_genSub_le | (intros; apply GlobalTheory.CompanionTheory.GE.TwGen.le_of_genSub_le <;> assumption)
end _root_.GlobalTheory.T
