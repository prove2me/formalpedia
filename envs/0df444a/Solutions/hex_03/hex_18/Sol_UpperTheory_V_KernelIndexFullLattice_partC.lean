-- Prove2me | solution 1 for UpperTheory.V.KernelIndexFullLattice.partC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:41:25.047505+00:00
-- url     : https://prove2.me/submissions/62d94a0f-a832-4789-95e8-9b3b47c148fa

import Definitions.hex_d8.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_AbsCompactAlt
import Definitions.hex_48.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_Assemble
import Theorems.hex_c9.hex_1a.Thm_UpperTheory_V_KernelIndexFullLattice_exists_split
import Theorems.hex_76.hex_59.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_exists_split
import Theorems.hex_b9.hex_df.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_centralSection_mul_mem_normOneGL
import Theorems.hex_a3.hex_e7.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_norm_le_of_mem_cuspForms


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open UpperTheory UpperTheory.V UpperTheory.V.KernelIndexFullLattice
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace UpperTheory.V.KernelIndexFullLattice
theorem _root_.solution (hS : SplitEq) (hB : BrCusp) : GlobalTheory.Published.CuspFormsBoundedGL := by
  intro E _ _ _ a φ hφ hn
  obtain ⟨C, hC⟩ := exists_norm_le_of_mem_cuspForms (hB E a φ hφ)
  refine ⟨C, fun g => ?_⟩
  obtain ⟨s, y, hy, rfl⟩ := exists_centralSection_mul_mem_normOneGL g
  obtain ⟨t, ht⟩ := exists_split (E := E) (a := a) hS s
  rw [ht, hn]
  exact hC y hy
end UpperTheory.V.KernelIndexFullLattice
