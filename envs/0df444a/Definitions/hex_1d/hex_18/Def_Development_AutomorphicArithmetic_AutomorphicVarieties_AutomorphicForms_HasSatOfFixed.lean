-- Prove2me | Definitions.hex_1d.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HasSatOfFixed
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HasSatOfFixed
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T20:18:04.314937+00:00
-- url     : https://prove2.me/theorems/1d18391d-f62d-5011-9ecd-5f4c9d37fc4c
-- title:
--   Has Sat Of Fixed
-- statement:
--   Definitions and structural lemmas for Has Sat Of Fixed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/HasSatOfFixed.lean

import Definitions.hex_9b.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LocIsotypic
import Definitions.hex_d3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemCharIdem
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_1a.hex_57.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HasFixedVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.LFun Formalism.UG
namespace UpperTheory.V.Af
variable {F : Type} [Field F] [NumberField F]
theorem sLoc_mem (w : HeightOneSpectrum (𝓞 F)) (x : Ov F w) : sLoc F w x ∈ Ohat F := by
  classical
  refine Subring.mem_iInf.2 fun v => ?_
  change (Pi.single w (x : w.adicCompletion F) : ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletion F) v ∈
    v.adicCompletionIntegers F
  by_cases h : v = w
  · subst h
    rw [Pi.single_eq_same]
    exact x.2
  · rw [Pi.single_eq_of_ne h]
    exact zero_mem _
def P2M_HasSatOfFixed_sInt (w : HeightOneSpectrum (𝓞 F)) : Ov F w →ₙ+* Ohat F where
  toFun x := ⟨sLoc F w x, sLoc_mem w x⟩
  map_mul' x y := Subtype.ext (map_mul (sLoc F w) x.1 y.1)
  map_zero' := Subtype.ext (map_zero (sLoc F w))
  map_add' x y := Subtype.ext (map_add (sLoc F w) x.1 y.1)
end UpperTheory.V.Af


