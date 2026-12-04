-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_unitsInvariantOpen_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:04:42.165903+00:00
-- url     : https://prove2.me/submissions/bdb51a38-31b4-4ac1-b030-6c22d1b8751c

import Mathlib
import Definitions.hex_32.hex_4e.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_Bockstein
import Definitions.hex_53.hex_e7.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_KummerCup
import Theorems.hex_4b.hex_79.Thm_GroundTheory_LocalField_mem_invariants
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
open GroundTheory.ProfCoh.KummerCupSupport
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory IntermediateField
attribute [local instance 2000] Rep.hV2
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
omit [IsSepClosure K Ksep]
namespace GroundTheory.ProfCoh
theorem _root_.solution (W : Subgroup Gal(Ksep/K))
    (v : (Rep.res W.subtype (galUnits.{0} K Ksep)).ρ.invariants) :
    ∃ a : (fixedField W)ˣ, unitsInvariantOpen W a = v := by
  have ha : ((Additive.toMul (v : Rep.res W.subtype (galUnits.{0} K Ksep)) : Ksepˣ) : Ksep) ∈
      fixedField W :=
    (mem_fixedField_iff _ _).2 fun σ hσ =>
      congrArg (fun y : Additive Ksepˣ => ((Additive.toMul y : Ksepˣ) : Ksep))
        ((Representation.mem_invariants _ _).1 v.2 ⟨σ, hσ⟩)
  refine ⟨Units.mk0 ⟨_, ha⟩ fun h =>
    (Additive.toMul (v : Rep.res W.subtype (galUnits.{0} K Ksep)) : Ksepˣ).ne_zero
      (congrArg Subtype.val h), Subtype.ext (congrArg Additive.ofMul (Units.ext rfl))⟩
end GroundTheory.ProfCoh
