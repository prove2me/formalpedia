-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.coe_glOfDetOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:53:21.767482+00:00
-- url     : https://prove2.me/submissions/c2ed2b15-11eb-42db-97fb-9a5cc22a5c23

import Mathlib
import Definitions.hex_1b.hex_13.Def_GroundTheory_AutomorphicForms_GL2Classical_Adelic
import Definitions.hex_c1.hex_d4.Def_GroundTheory_AutomorphicForms_GL2Classical_ConstantTerm
import Definitions.hex_44.hex_9d.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeCosets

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
theorem _root_.solution (a b c d : ℤ) (h : a * d - b * c = 1) :
    ((glOfDetOne a b c d h : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = !![(a : ℚ), b; c, d] := rfl
end GroundTheory.Automorphic.GL2Classical
