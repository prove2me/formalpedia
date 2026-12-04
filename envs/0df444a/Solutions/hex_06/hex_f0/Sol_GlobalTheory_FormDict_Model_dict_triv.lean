-- Prove2me | solution 1 for GlobalTheory.FormDict.Model.dict_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:16:09.481743+00:00
-- url     : https://prove2.me/submissions/ce0c6743-e8bf-4513-af9b-9d8b03c73000

import Mathlib
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinIso
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinsetDefiniteUnitaryDoubleCosets
import Definitions.hex_b4.hex_02.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitaryFinitePointsToGLFiniteAdelesIsUnitary
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_2a.hex_54.Thm_GlobalTheory_UnitaryBC_isAutRepU_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.UnitaryBC.ClassTransport
open scoped TensorProduct
open GlobalTheory GlobalTheory.FormDict GlobalTheory.FormDict.Model
variable (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ)
local notation "F₀" => maximalRealSubfield L
variable {L n}
namespace GlobalTheory.FormDict.Model
theorem _root_.solution (F : FinIso L n) : Dict F (trivRep L n) (Submodule.span ℂ {(fun _ => 1 : UA L n → ℂ)}) := by
  refine ⟨isAutRepU_const, ?_⟩
  rw [Submodule.map_span, Set.image_singleton]
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · rintro _ rfl
    exact ⟨fun _ => (1 : ℂ), Submodule.mem_span_singleton_self (R := ℂ) (fun _ => 1 : GAf L n → ℂ), (LinearMap.id : ℂ →ₗ[ℂ] ℂ), rfl⟩
  · rintro _ ⟨f, hf, lam, rfl⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_singleton (R := ℂ) (M := GAf L n → ℂ)).1 hf
    exact Submodule.mem_span_singleton.2 ⟨lam (c • (1 : ℂ)), funext fun x => mul_one _⟩
end GlobalTheory.FormDict.Model
