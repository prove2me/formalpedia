-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.isCompact_heckeSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:34:44.017033+00:00
-- url     : https://prove2.me/submissions/f5b46b55-7052-40d6-be5a-d20d1aaa4d2b

import Mathlib
import Definitions.hex_1b.hex_13.Def_GroundTheory_AutomorphicForms_GL2Classical_Adelic
import Definitions.hex_c1.hex_d4.Def_GroundTheory_AutomorphicForms_GL2Classical_ConstantTerm
import Definitions.hex_44.hex_9d.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeCosets
import Theorems.hex_44.hex_f9.Thm_GroundTheory_Automorphic_GL2Classical_isCompact_Gamma0Level
import Theorems.hex_d1.hex_2b.Thm_GroundTheory_Automorphic_GL2Classical_heckeSet_eq_biUnion
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open GroundTheory.Global
open scoped Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable (N : ℕ) [NeZero N]
variable (p : ℕ) [NeZero p]
variable [Fact p.Prime]
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution : IsCompact (heckeSet N p) := by
  rw [heckeSet_eq_biUnion]
  exact (heckeReps N p).isCompact_biUnion fun ξ _ => (isCompact_Gamma0Level N).smul _
end GroundTheory.Automorphic.GL2Classical
