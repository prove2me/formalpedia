-- Prove2me | solution 1 for UpperTheory.V.Af.mem_Ohat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:02:22.067499+00:00
-- url     : https://prove2.me/submissions/8e0a19e1-3a81-4eda-931d-7b18d02aca8c

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_30.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_KLevTop
import Theorems.hex_f8.hex_e1.Thm_GroundTheory_Global_mem_integralFiniteAdeles


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep
open UpperTheory UpperTheory.V UpperTheory.V.Af
variable {F : Type} [Field F] [NumberField F] {n M N : ℕ}
namespace UpperTheory.V.Af
theorem _root_.solution {x : Af F} : x ∈ Ohat F ↔ x ∈ GroundTheory.Global.integralFiniteAdeles (𝓞 F) F := by
  rw [GroundTheory.Global.mem_integralFiniteAdeles, Ohat, Subring.mem_iInf]
  rfl
end UpperTheory.V.Af
