-- Prove2me | solution 1 for GlobalTheory.CommonQuot.max_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:58:55.077631+00:00
-- url     : https://prove2.me/submissions/d2211043-6695-4764-9d22-e12d5f70a844

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Definitions.hex_19.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonIrreducibleQuotient
import Theorems.hex_47.hex_a7.Thm_GlobalTheory_CommonQuot_stab_sup
import Theorems.hex_50.hex_17.Thm_GlobalTheory_CommonQuot_notMem_sup
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory.FockAlg (genSub)
noncomputable section
open GlobalTheory GlobalTheory.CommonQuot
variable {p q : ℕ}
namespace GlobalTheory.CommonQuot
theorem _root_.solution {X : GKMod p q} {x0 : X.V} {Λ : Ix p q → ℚ} (hx0 : IsHW X.act Λ x0)
    (hone : ∀ w ∈ hwSub X.act Λ, ∃ c : ℂ, w = c • x0) :
    (∀ Z, ∀ y ∈ maxSub X x0, X.act Z y ∈ maxSub X x0) ∧ x0 ∉ maxSub X x0 := by
  have hne : ({U | (∀ Z, ∀ y ∈ U, X.act Z y ∈ U) ∧ x0 ∉ U} : Set (Submodule ℂ X.V)).Nonempty :=
    ⟨⊥, fun Z y hy => by rw [Submodule.mem_bot] at hy ⊢; rw [hy, map_zero],
      fun h => hx0.1 ((Submodule.mem_bot ℂ).1 h)⟩
  have hdir : DirectedOn (· ≤ ·)
      ({U | (∀ Z, ∀ y ∈ U, X.act Z y ∈ U) ∧ x0 ∉ U} : Set (Submodule ℂ X.V)) := by
    rintro A ⟨hA, hxA⟩ B ⟨hB, hxB⟩
    exact ⟨A ⊔ B, ⟨stab_sup hA hB, notMem_sup hx0 hone hA hB hxA hxB⟩, le_sup_left, le_sup_right⟩
  refine ⟨fun Z y hy => ?_, fun h => ?_⟩
  · obtain ⟨U, hU, hyU⟩ := (Submodule.mem_sSup_of_directed hne hdir).1 hy
    exact le_sSup hU (hU.1 Z y hyU)
  · obtain ⟨U, hU, hyU⟩ := (Submodule.mem_sSup_of_directed hne hdir).1 h
    exact hU.2 hyU
end GlobalTheory.CommonQuot
