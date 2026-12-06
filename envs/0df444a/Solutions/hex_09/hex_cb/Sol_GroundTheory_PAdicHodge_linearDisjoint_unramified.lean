-- Prove2me | solution 1 for GroundTheory.PAdicHodge.linearDisjoint_unramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:05:54.560213+00:00
-- url     : https://prove2.me/submissions/29a58456-b76f-4798-a188-ac07b61c199f

import Mathlib
import Definitions.hex_55.hex_a1.Def_GroundTheory_PAdicHodge_BCrisTensorKAlg
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Definitions.hex_6b.hex_91.Def_GroundTheory_PAdicHodge_BCrisTensorK
import Theorems.hex_9d.hex_f9.Thm_GroundTheory_PAdicHodge_mem_unramifiedOver

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
namespace GroundTheory.PAdicHodge
theorem _root_.solution [FiniteDimensional ℚ_[p] K] :
    (unramifiedOver K ⊓ IntermediateField.normalClosure (maxUnramified p K) K (PadicAlgCl p)).LinearDisjoint K := by
  set K₀ := maxUnramified p K
  set N := IntermediateField.normalClosure K₀ K (PadicAlgCl p)
  set A := unramifiedOver K ⊓ N
  have : FiniteDimensional K₀ A :=
    FiniteDimensional.of_injective (IntermediateField.inclusion (inf_le_right : A ≤ N)).toLinearMap
      (IntermediateField.inclusion_injective (inf_le_right : A ≤ N))
  have : IsGalois K₀ A := ⟨⟩
  set B := (IsScalarTower.toAlgHom K₀ K (PadicAlgCl p)).fieldRange
  have : FiniteDimensional K₀ B := LinearEquiv.finiteDimensional
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K₀ K (PadicAlgCl p))).toLinearEquiv
  have hAB : A ⊓ B = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨hxU, -⟩, ⟨k, rfl⟩⟩
    rw [IntermediateField.mem_bot]
    exact ⟨⟨(k : PadicAlgCl p), k.2, (mem_unramifiedOver K).1 hxU⟩, rfl⟩
  have h := IntermediateField.linearDisjoint_iff'.1 (IntermediateField.LinearDisjoint.of_inf_eq_bot hAB)
  rw [IntermediateField.linearDisjoint_iff]
  rwa [AlgHom.fieldRange_toSubalgebra] at h
end GroundTheory.PAdicHodge
