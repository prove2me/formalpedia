-- Prove2me | solution 1 for P2M_Formalism_L2_LocGap_Gal_eq___of_congr_27b0dbd12dba
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:23:48.878699+00:00
-- url     : https://prove2.me/submissions/d0bacd71-20cd-4fba-9fc9-962cfba437e7

import Mathlib
import Definitions.hex_4e.hex_d9.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalQ0
import Definitions.hex_dd.hex_21.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalUnramifiedSubfield
import Theorems.hex_ce.hex_51.Thm_P2M_Formalism_L2_LocGap_Gal___coe_acd9be1abac4
import Theorems.hex_04.hex_b2.Thm_Formalism_L2_LocGap_Gal_eq_FrobQ_of_congr
import Theorems.hex_40.hex_de.Thm_Formalism_L2_LocGap_Gal_exists_GQ_of_algHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LocGap Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.DiscreteGroups
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.L2.LocGap.Gal
theorem _root_.solution (K : FinExt l) (τ : ↥(K0 K) →ₐ[ℚ_[l]] ↥(K0 K))
    (hτ : ∀ x : ↥(K0 K), ‖((x : ↥(K0 K)) : Om l)‖ ≤ 1 →
      ‖(((τ x : ↥(K0 K))) : Om l) - ((x : ↥(K0 K)) : Om l) ^ l‖ < 1) : τ = σ K := by
  obtain ⟨g, hg⟩ := exists_GQ_of_algHom ((K0 K).val.comp τ)
  have h1 : ∀ y ∈ K0 K, ‖y‖ ≤ 1 → ‖g y - y ^ l‖ < 1 := by
    intro y hy hy1
    have := hτ ⟨y, hy⟩ hy1
    have h2 : g y = ((τ ⟨y, hy⟩ : ↥(K0 K)) : Om l) := hg ⟨y, hy⟩
    rw [h2]
    exact this
  ext x
  rw [σ_coe, ← eq_FrobQ_of_congr (finiteDimensional_unramified_subfield K) (unramified_subfield_le_maxUnramified K) g h1 x.2]
  exact (hg x).symm
end Formalism.L2.LocGap.Gal
