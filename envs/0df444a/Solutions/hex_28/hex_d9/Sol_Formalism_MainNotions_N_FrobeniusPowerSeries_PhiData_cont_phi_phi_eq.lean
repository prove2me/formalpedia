-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.cont_phi_phi_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:25:47.185161+00:00
-- url     : https://prove2.me/submissions/4dc453ca-d61d-48ee-b5cf-e5f65165ba5b

import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow
import Theorems.hex_ce.hex_7c.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContD_mem_iff_le
import Theorems.hex_3b.hex_d6.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContD_enat_le_of_forall
import Theorems.hex_ab.hex_c2.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContD_alg_C
import Theorems.hex_e5.hex_65.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_DESC
import Theorems.hex_97.hex_be.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_Cont_enat_le_of_forall
import Theorems.hex_97.hex_05.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_Cont_mem_iff_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace PhiData
theorem _root_.solution {g : O⟦X⟧} (hg : IsDist g) (f : O⟦X⟧) :
    cont ϖ (P.φ g) (P.φ f) = cont ϖ g f := by
  apply le_antisymm
  · apply ContD.enat_le_of_forall
    intro k hk
    rw [← ContD.mem_iff_le] at hk ⊢
    exact P.DESC hϖ f g k hk
  · apply ContD.enat_le_of_forall
    intro k hk
    rw [← ContD.mem_iff_le] at hk ⊢
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hk
    rw [Ideal.mem_span_pair]
    refine ⟨P.φ a, P.φ b, ?_⟩
    rw [← hab, map_add, map_mul, map_mul, map_pow, ContD.alg_C]
end PhiData
end Formalism.MainNotions.N.FrobeniusPowerSeries
