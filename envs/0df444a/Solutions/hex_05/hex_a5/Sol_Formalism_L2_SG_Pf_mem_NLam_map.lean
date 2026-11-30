-- Prove2me | solution 1 for Formalism.L2.SG.Pf.mem_NLam_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:45:10.047126+00:00
-- url     : https://prove2.me/submissions/21ba76a2-9e0b-4824-8333-8d1e651af334

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Theorems.hex_0b.hex_60.Thm_Formalism_L2_SG_Pf_conj_mem_NLam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (β : S.V ≃ₗ[E] S.V) (hβ : β ∈ Formalism.HermitianLatticesTheory.isom S.hT)
variable {T : E}
include hβ
namespace Formalism.L2.SG.Pf
theorem _root_.solution (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T) (n : S.V ≃ₗ[E] S.V) :
    n ∈ NLam (Formalism.HermitianLatticesTheory.gmap β Λ) (mapL β hβ F) ↔ β⁻¹ * n * β ∈ NLam Λ F := by
  have : β * (β⁻¹ * n * β) * β⁻¹ = n := by group
  rw [← conj_mem_NLam β hβ Λ F (β⁻¹ * n * β), this]
end Formalism.L2.SG.Pf
