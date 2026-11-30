-- Prove2me | Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T08:08:30.309335+00:00
-- url     : https://prove2.me/theorems/1eaa3636-9e2f-48ac-8327-94947fd526b4
-- title:
--   Weber Ray Field St
-- statement:
--   Definitions and structural lemmas for Weber Ray Field St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/WeberRayClassFields/WeberRayFieldSt.lean

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
namespace GlobalTheory.Published
open NumberField GlobalTheory.FieldSize
def WeberRayFieldSt : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] [Algebra K ℂ], Module.finrank ℚ K = 2 → discr K < -4 →
    ∀ L : PeriodPair, (∀ z, z ∈ L.lattice ↔ ∃ a : 𝓞 K, algebraMap K ℂ (a : K) = z) → ∀ n : ℕ, 0 < n →
      ∃ (_ : NumberField (IntermediateField.adjoin K (weberSet L n)))
        (_ : IsAbelianGalois K (IntermediateField.adjoin K (weberSet L n))),
        IsRay (IntermediateField.adjoin K (weberSet L n)) (Ideal.span {(n : 𝓞 K)})
end GlobalTheory.Published


