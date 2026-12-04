-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.layerU_Kn_H_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:28:08.941194+00:00
-- url     : https://prove2.me/submissions/49804c27-f310-4e87-86ef-5624a9ca3bf0

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_a9.hex_b3.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_FinCoh
import Definitions.hex_37.hex_5e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RestrictedMultiplicativeH1Subsingleton
import Definitions.hex_1e.hex_90.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsG
import Definitions.hex_fe.hex_05.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsHerbrand
import Definitions.hex_ff.hex_81.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfResEqZeroOfCoprime
import Definitions.hex_5b.hex_38.Def_ReciprocityTheory_GroupCohomology_FiniteLevel
import Definitions.hex_7e.hex_72.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsCT
import Theorems.hex_56.hex_26.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_cyc_subsingleton
import Theorems.hex_1c.hex_73.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_frob_sub_eq_of_sum_eq_zero_layerU
import Theorems.hex_6c.hex_ee.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_layerU_Kn_norm_surjective
import Theorems.hex_34.hex_a4.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_discreteTopology_GalLK
import Theorems.hex_04.hex_11.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finiteDimensional_Kn
import Theorems.hex_fa.hex_c9.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finite_GalLK
import Theorems.hex_e7.hex_c3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_zpowers_frobLK_Kn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) {n : ℕ} (hn : 0 < n) (i : ℕ) (hi : 0 < i) :
    Subsingleton ((layerU p K (Kn p K n)).H i) := by
  have hL := finiteDimensional_Kn p K hK hn
  have := discreteTopology_GalLK (K := K) hL
  have := finite_GalLK (K := K) hL
  let := Fintype.ofFinite (GalLK p K (Kn p K n))
  exact cyc_subsingleton _ _ (mem_zpowers_frobLK_Kn hK hn) (layerU_Kn_norm_surjective hK hn)
    (exists_frob_sub_eq_of_sum_eq_zero_layerU hK hn) i hi
end ReciprocityTheory.DiscreteGroups.LocalClassField
