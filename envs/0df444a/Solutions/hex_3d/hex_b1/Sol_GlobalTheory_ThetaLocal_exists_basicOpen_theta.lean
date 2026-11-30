-- Prove2me | solution 1 for GlobalTheory.ThetaLocal.exists_basicOpen_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:22:24.910971+00:00
-- url     : https://prove2.me/submissions/4179c809-c8e9-45fb-9bf2-73885da5f204

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_4f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RegularOfBoundedAtPadicAlgClPoints
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_JacobsonClosedPointsToolsInt
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAddExtension
import Definitions.hex_9c.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLineBundleOfNormOneGenerators
import Definitions.hex_6e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLocalSectionNeZeroOnFibres
import Theorems.hex_74.hex_94.Thm_GlobalTheory_ThetaLocal_isUnit_gs_iff_mem
import Theorems.hex_8f.hex_44.Thm_GlobalTheory_NormGlue_preimage_nonempty
import Theorems.hex_9e.hex_82.Thm_GlobalTheory_ZJ_Core_isIntegral_G
import Theorems.hex_38.hex_ae.Thm_GlobalTheory_ZJ_Core_isOpenImmersion_a
import Theorems.hex_88.hex_96.Thm_GlobalTheory_ZJ_Core_nonempty_A
import Theorems.hex_c0.hex_de.Thm_GlobalTheory_jacobson_closedPoints_tools_int
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
open GlobalTheory
open GlobalTheory.ThetaLocal
open NormGlue
namespace GlobalTheory.ThetaLocal
theorem _root_.solution {C : Core} (T : C.Theta) :
    ∃ j, ((C.A.left.basicOpen (T.θ.f j) : C.A.left.Opens) : Set C.A.left).Nonempty := by
  have := C.lft
  have := C.isIntegral_G
  have := C.isOpenImmersion_a
  obtain ⟨-, -, -, hcl, -⟩ := GlobalTheory.jacobson_closedPoints_tools_int C.Z C.π
  obtain ⟨z, hz, -⟩ := hcl (genericPoint C.Z) PEmpty (fun k => k.elim) ⊤ trivial
  obtain ⟨x, hx, -⟩ := T.s_ne z hz
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
  obtain ⟨y₀⟩ := C.nonempty_A
  obtain ⟨y, hy⟩ := preimage_nonempty C.a y₀ ⟨x, hi⟩
  obtain ⟨j, hj⟩ := exists_chart T.L.isLB ((mulN C.A T.m).left y)
  have hyi : C.a y ∈ T.O₁.U i := C.G.toScheme.basicOpen_le _ hy
  have hu := (isUnit_gs_iff_mem C.a y _ hyi _).2 hy
  rw [T.w_sec y i j hyi hj] at hu
  exact ⟨j, _, (isUnit_gs_iff_mem _ y _ hj _).1 (isUnit_of_mul_isUnit_right hu)⟩
end GlobalTheory.ThetaLocal
