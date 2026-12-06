-- Prove2me | solution 2 for GlobalTheory.CongOpenSmall.bounds_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:45:55.297169+00:00
-- url     : https://prove2.me/submissions/0ec03f35-b800-4c6a-88e0-0d9dcea09e2f

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Definitions.hex_45.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdicCompletionCongruenceSubgroupsOpenCompactSmal
import Theorems.hex_5c.hex_4b.Thm_GlobalTheory_CongOpenSmall_entry_le_of_mem_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CongOpenSmall
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {a : ℕ}
namespace GlobalTheory.CongOpenSmall
theorem _root_.solution (t : w.adicCompletionIntegers E) (g : GL (Fin a) (w.adicCompletion E))
    (hg : g ∈ cong w a t) (i j : Fin a) :
    Valued.v ((g : Matrix (Fin a) (Fin a) (w.adicCompletion E)) i j
        - (1 : Matrix (Fin a) (Fin a) (w.adicCompletion E)) i j) ≤ Valued.v (t : w.adicCompletion E) ∧
      Valued.v ((↑g⁻¹ : Matrix (Fin a) (Fin a) (w.adicCompletion E)) i j
        - (1 : Matrix (Fin a) (Fin a) (w.adicCompletion E)) i j) ≤ Valued.v (t : w.adicCompletion E) := by
  obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.1 hg
  refine ⟨entry_le_of_mem_ker t h hh i j, ?_⟩
  rw [← map_inv]
  exact entry_le_of_mem_ker t h⁻¹ (inv_mem hh) i j
end GlobalTheory.CongOpenSmall
