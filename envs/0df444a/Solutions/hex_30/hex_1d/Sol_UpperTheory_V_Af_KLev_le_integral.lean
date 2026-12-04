-- Prove2me | solution 1 for UpperTheory.V.Af.KLev_le_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:36:55.376788+00:00
-- url     : https://prove2.me/submissions/5934d3c6-e513-46a7-b2f0-a623814bb981

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_30.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_KLevTop
import Theorems.hex_32.hex_c2.Thm_UpperTheory_V_Af_mem_Ohat
import Theorems.hex_ba.hex_ea.Thm_UpperTheory_V_Af_mem_KLev
import Theorems.hex_9e.hex_1f.Thm_GroundTheory_Automorphic_AdelicGLn_mem_integralFiniteGL_iff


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
theorem _root_.solution : KLev F n M ≤ GroundTheory.Automorphic.AdelicGLn.integralFiniteGL F n := fun _ hg =>
  (GroundTheory.Automorphic.AdelicGLn.mem_integralFiniteGL_iff F n).2
    ⟨fun a b => mem_Ohat.1 ((mem_KLev.1 hg).1 a b), fun a b => mem_Ohat.1 ((mem_KLev.1 hg).2.1 a b)⟩
end UpperTheory.V.Af
