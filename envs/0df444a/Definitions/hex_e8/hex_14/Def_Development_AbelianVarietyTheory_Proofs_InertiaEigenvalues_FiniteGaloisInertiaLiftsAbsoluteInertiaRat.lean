-- Prove2me | Definitions.hex_e8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteGaloisInertiaLiftsAbsoluteInertiaRat
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteGaloisInertiaLiftsAbsoluteInertiaRat
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T15:25:02.335068+00:00
-- url     : https://prove2.me/theorems/e8145367-67e8-4dcf-85d1-9ca8d7006f67
-- title:
--   Finite Galois Inertia Lifts Absolute Inertia Rat
-- statement:
--   Definitions and structural lemmas for Finite Galois Inertia Lifts Absolute Inertia Rat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteGaloisInertiaLiftsAbsoluteInertiaRat.lean

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField Pointwise
namespace GlobalTheory.InertiaLift
variable {F Ω : Type*} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
noncomputable def intEquiv (s : Ω ≃+* Ω) : IntCl F Ω ≃+* IntCl F Ω where
  toFun b := ⟨s b, IsIntegral.tower_top (R := ℤ)
    ((isIntegral_int_of_isIntegral b.2).map s.toRingHom.toIntAlgHom)⟩
  invFun b := ⟨s.symm b, IsIntegral.tower_top (R := ℤ)
    ((isIntegral_int_of_isIntegral b.2).map s.symm.toRingHom.toIntAlgHom)⟩
  left_inv b := Subtype.ext (s.symm_apply_apply b)
  right_inv b := Subtype.ext (s.apply_symm_apply b)
  map_mul' a b := Subtype.ext (map_mul s (a : Ω) b)
  map_add' a b := Subtype.ext (map_add s (a : Ω) b)
end GlobalTheory.InertiaLift


