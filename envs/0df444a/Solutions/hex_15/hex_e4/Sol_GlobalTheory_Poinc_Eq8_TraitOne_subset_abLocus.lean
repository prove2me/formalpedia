-- Prove2me | solution 1 for GlobalTheory.Poinc.Eq8.TraitOne.subset_abLocus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T01:43:43.719414+00:00
-- url     : https://prove2.me/submissions/9abff7a8-df41-45f6-8ef3-04a3a37776de

import Mathlib
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_19.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEighthPowerTraitLatticeEquivLocalExtStatement
import Definitions.hex_06.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSurjectiveLatticeCoordMapEquivariantDvrStatement
import Definitions.hex_a7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftAdicCompletion
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SharpByPull
import Definitions.hex_93.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndCharExistsOfIsMonHom
import Definitions.hex_2a.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointCompletionPositiveResidueChar
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_37.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelPointsEqOfSameDegenerationData
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_07.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSemiAbelianOfGenericAbelianOfClosedIsGt
import Definitions.hex_cf.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSurjectiveDiagonalLatticeMapTrait
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e2.hex_81.Thm_GlobalTheory_FamSiegel_proper
import Theorems.hex_e0.hex_ad.Thm_GlobalTheory_UnramSub_range
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_54.hex_79.Thm_P2M_GlobalTheory_ProjVar_Var_range___0e169fcd68d2
import Theorems.hex_51.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocusOne
import Theorems.hex_ca.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocus_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 GlobalTheory.Poinc.Eq8.TraitOne
namespace GlobalTheory.Poinc.Eq8.TraitOne
theorem _root_.solution {o' Ω : Type} [CommRing o'] [Field Ω] [Algebra o' Ω] {S : ThetaSys o' Ω} {ρ : S.Real}
    {M : RatModel o' Ω} {U₀ : M.Z.Opens} {EE : M.Lat S.J} (FinalForm : ZHOut ρ M U₀ EE) :
    (U₀ : Set M.Z) ⊆ abLocus FinalForm.G := by
  intro z hz
  obtain ⟨z', rfl⟩ : z ∈ Set.range U₀.ι := by rw [Scheme.Opens.range_ι]; exact hz
  rw [abLocus_pullback (G' := (Over.pullback FinalForm.u₀).obj ρ.P.A) abLocusOne FinalForm.semi FinalForm.cart.1]
  intro K _ _ t _
  haveI := ρ.P.isAb.proper
  show IsProper (pullback.snd (pullback.snd ρ.P.A.hom FinalForm.u₀) t)
  infer_instance
end GlobalTheory.Poinc.Eq8.TraitOne
