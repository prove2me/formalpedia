-- Prove2me | Definitions.hex_c1.hex_62.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_InertGen
-- name    : Development_AutomorphicArithmetic_PrimeDiscriminants_InertGen
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:15:20.987525+00:00
-- url     : https://prove2.me/theorems/c1622189-5888-5db3-9b03-8e0c071ae490
-- title:
--   Inert Gen
-- statement:
--   Definitions and structural lemmas for Inert Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/InertGen.lean

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_e6.hex_f6.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_CycBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField
noncomputable section
namespace UpperTheory.InertGen
open Formalism.HC Formalism.FrobeniusOrbits Formalism.BasicNotions
section Raw
variable {φ : Frame} (H : HostRaw φ)
def inertG (l : ℕ) : Subgroup (H.E ≃ₐ[ℚ] H.E) :=
  ((ZMod.unitsMap (Nat.ordCompl_dvd H.condN l)).ker).map (H.gal.symm.toMonoidHom.comp H.art)
def inertField (l : ℕ) : IntermediateField ℚ H.E := fixedField (inertG H l)
theorem exists_gen (l : ℕ) : ∃ θ : H.E, ℚ⟮θ⟯ = inertField H l := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ (inertField H l)
  refine ⟨α, ?_⟩
  have := congrArg (IntermediateField.lift (F := inertField H l)) hα
  exact (IntermediateField.lift_adjoin_simple ℚ (inertField H l) α).symm.trans
    (this.trans (IntermediateField.lift_top ℚ (inertField H l)))
def thetaAt (l : ℕ) : H.E := (exists_gen H l).choose
end Raw
variable {R : Ranks} (H : Host R)
end UpperTheory.InertGen
end


