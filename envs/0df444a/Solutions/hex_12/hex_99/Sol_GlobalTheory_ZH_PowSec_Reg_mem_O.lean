-- Prove2me | solution 1 for GlobalTheory.ZH.PowSec.Reg.mem_O
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:53:20.549631+00:00
-- url     : https://prove2.me/submissions/47f83afb-3c38-4e76-a5b9-2c8f6236617c

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_29.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSystemBaseSectionValueChart
import Definitions.hex_e4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BasisOriginValuesRegularAndUnit
import Definitions.hex_e9.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BasisValueAtOrigin
import Definitions.hex_a7.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitExtendOfGeneric
import Definitions.hex_16.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinearIndependentOnFibresOfClosedPoints
import Definitions.hex_fd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteResidueFieldOfIsClosedOfLocallyOfFiniteTyp
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_a9.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionsPowLineBundleFromLocalBasis
import Theorems.hex_0d.hex_3d.Thm_GlobalTheory_ZH_PowSec_le_of_mem
import Theorems.hex_ce.hex_3e.Thm_GlobalTheory_NormGlue_valF_comp_appIso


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
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.PowSec
open GlobalTheory.Points
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω}
  {U₀ : M.Z.Opens} {Q : ZHPre ρ M U₀}
variable {W : M.Z.Opens} {j : Sp Ω ⟶ W.toScheme} (hj : j ≫ W.ι = M.pt)
include hj
namespace GlobalTheory.ZH.PowSec
namespace Reg
theorem _root_.solution {z : W.toScheme} {F : ∀ (K : Type) [Field K], (Sp K ⟶ W.toScheme) → K} (h : Reg z F) :
    F Ω j ∈ M.O (W.ι z) := by
  obtain ⟨V, f, hz, hf⟩ := h
  rw [← hf Ω j (le_of_mem hj hz), ← NormGlue.valF_comp_appIso W.ι V f j, hj]
  exact RatModel.valF_mem_O (U := W.ι ''ᵁ V) ⟨z, hz, rfl⟩ _
end Reg
end GlobalTheory.ZH.PowSec
