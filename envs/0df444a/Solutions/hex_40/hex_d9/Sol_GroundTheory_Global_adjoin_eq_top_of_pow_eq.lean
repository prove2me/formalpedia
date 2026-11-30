-- Prove2me | solution 1 for GroundTheory.Global.adjoin_eq_top_of_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:43:44.117052+00:00
-- url     : https://prove2.me/submissions/787244be-b704-46a6-9ba5-c9242e884f13

import Mathlib
import Definitions.hex_03.hex_b5.Def_GroundTheory_GlobalFields_SplittingFromInequality
import Definitions.hex_0e.hex_3c.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups
import Definitions.hex_de.hex_22.Def_GroundTheory_GlobalFields_KummerTheory_SplittingKummer
import Definitions.hex_c5.hex_72.Def_GroundTheory_GlobalFields_KummerTheory_Unramified
import Definitions.hex_f4.hex_c5.Def_GroundTheory_GlobalFields_ExistenceTheorem_LocalPowers
import Theorems.hex_9f.hex_ad.Thm_GroundTheory_Global_forall_mem_zpowers_exists_pow_eq
import Theorems.hex_c4.hex_74.Thm_GroundTheory_Global_algHom_kummerExtension_mem_fieldRange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IntermediateField GroundTheory.ProfCoh
open IdeleNorm SemiLocal
open scoped NumberField.LiesOver
noncomputable section
variable {K : Type*} [Field K] {n : ℕ} [NeZero n]
variable [HasEnoughRootsOfUnity K n] {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
omit [IsSepClosed Ω]
namespace GroundTheory.Global
theorem _root_.solution {y : Kˣ} (α : kummerExtension K n Ω (Subgroup.zpowers y))
    (hα : α ^ n = algebraMap K _ (y : K)) : adjoin K {α} = ⊤ := by
  refine eq_top_iff.2 fun m _ ↦ ?_
  have hg : AdjoinSimple.gen K α ^ n = algebraMap K (adjoin K {α}) (y : K) := by
    apply Subtype.ext
    rw [IntermediateField.coe_pow, AdjoinSimple.coe_gen, hα]
    rfl
  obtain ⟨f, hf⟩ := algHom_kummerExtension_mem_fieldRange (F := adjoin K {α})
    (AlgHom.id K (kummerExtension K n Ω (Subgroup.zpowers y)))
    (forall_mem_zpowers_exists_pow_eq ⟨_, hg⟩) m
  have hfm : (f : kummerExtension K n Ω (Subgroup.zpowers y)) = m := hf
  rw [← hfm]
  exact f.2
end GroundTheory.Global
