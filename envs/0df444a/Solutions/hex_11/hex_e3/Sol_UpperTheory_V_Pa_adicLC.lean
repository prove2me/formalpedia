-- Prove2me | solution 1 for UpperTheory.V.Pa.adicLC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:02:21.794546+00:00
-- url     : https://prove2.me/submissions/b9c51b47-3e32-4df3-bcb1-8e05ce6239f6

import Definitions.hex_4a.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_EpsilonEtaTensorDual
import Definitions.hex_d9.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_AdicLC
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
namespace UpperTheory.V.Pa
theorem _root_.solution :
    ∀ (Γ R : Type) [TopologicalSpace Γ] [CommRing R] (t : R) (m : ℕ) (f : Γ → R), t ^ m = 0 → (AdicCont (Ideal.span {t}) f ↔ IsLocallyConstant f) := by
  intro Γ R _ _ t m f ht
  constructor
  · intro h
    refine IsLocallyConstant.desc f (Ideal.Quotient.mk (Ideal.span {t} ^ m)) (h m) ?_
    intro a b hab
    rw [Ideal.Quotient.eq, Ideal.span_singleton_pow, ht, Ideal.mem_span_singleton, zero_dvd_iff,
      sub_eq_zero] at hab
    exact hab
  · intro h N
    exact h.comp _
end UpperTheory.V.Pa
