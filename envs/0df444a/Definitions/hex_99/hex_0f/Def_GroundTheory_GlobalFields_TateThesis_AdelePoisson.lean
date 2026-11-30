-- Prove2me | Definitions.hex_99.hex_0f.Def_GroundTheory_GlobalFields_TateThesis_AdelePoisson
-- name    : GroundTheory_GlobalFields_TateThesis_AdelePoisson
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T10:40:52.547627+00:00
-- url     : https://prove2.me/theorems/990f807e-46bb-5cc5-b3b3-01adb1fba5bd
-- title:
--   Adele Poisson
-- statement:
--   Definitions and structural lemmas for Adele Poisson, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelePoisson.lean

import Mathlib
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
import Definitions.hex_25.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_TraceLatticePoisson
import Definitions.hex_04.hex_2c.Def_GroundTheory_GlobalFields_IdeleGroups_ClassGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Global
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  MeasureTheory Measure Filter WithZero
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
  nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
def idealLatticeEquiv (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ((J : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) ≃ idealLattice K J :=
  (LinearEquiv.ofInjective _ (fun _ _ h ↦ Subtype.ext (mixedEmbedding_injective K h))).toEquiv
def mixedMulLeft (u : (mixedSpace K)ˣ) : mixedSpace K ≃L[ℝ] mixedSpace K :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ (u : mixedSpace K) * x
      invFun := fun x ↦ ((u⁻¹ : (mixedSpace K)ˣ) : mixedSpace K) * x
      map_add' := mul_add _
      map_smul' := fun r x ↦ mul_smul_comm r _ x
      left_inv := fun x ↦ Units.inv_mul_cancel_left u x
      right_inv := fun x ↦ Units.mul_inv_cancel_left u x }
end
end GroundTheory.Global


