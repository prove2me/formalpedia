-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.intCast_mem_levelIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:49:42.209834+00:00
-- url     : https://prove2.me/submissions/6e20429b-7382-4b65-8ff3-cfb68eed7681

import Mathlib
import Definitions.hex_1b.hex_13.Def_GroundTheory_AutomorphicForms_GL2Classical_Adelic
import Definitions.hex_c1.hex_d4.Def_GroundTheory_AutomorphicForms_GL2Classical_ConstantTerm
import Definitions.hex_44.hex_9d.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeCosets
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Automorphic_GL2Classical_intCast_mem_integralFiniteAdeles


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
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution {N : ℕ} {m : ℤ} (hm : (N : ℤ) ∣ m) : (m : 𝔸f) ∈ levelIdeal N := by
  obtain ⟨t, rfl⟩ := hm
  exact ⟨t, intCast_mem_integralFiniteAdeles t, by push_cast; ring⟩
end GroundTheory.Automorphic.GL2Classical
