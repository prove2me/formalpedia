-- Prove2me | solution 1 for UpperTheory.V.Af.HasFixed.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:05:40.339541+00:00
-- url     : https://prove2.me/submissions/7ca35fe1-f482-4863-bb1e-d7a5f90c853c

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_30.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_KLevTop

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
namespace HasFixed
theorem _root_.solution {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ Γ V} {U U' : Subgroup Γ}
    (h : HasFixed ρ U) (hU : U' ≤ U) : HasFixed ρ U' :=
  let ⟨v, h0, hv⟩ := h
  ⟨v, h0, fun u hu => hv u (hU hu)⟩
end HasFixed
end UpperTheory.V.Af
