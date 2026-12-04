-- Prove2me | solution 1 for GlobalTheory.SectionUnif.exists_sec_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:26:45.120716+00:00
-- url     : https://prove2.me/submissions/d2ada0d0-8f08-4927-9925-934ab94c6a6d

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationCompleteLocalDomainPrime
import Definitions.hex_48.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegDataPsiOfSectionNonzeroFibres
import Definitions.hex_7f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FibrewiseNonzeroSectionProdAndBaseChange
import Definitions.hex_a1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfMemAdjoinInv
import Definitions.hex_24.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformisationCompleteDVR
import Definitions.hex_83.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EgaHolds
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_6e.hex_2c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OverExtOfPoints
import Definitions.hex_89.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsExtraMore
import Definitions.hex_59.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianGenericFibrePolarizationIso
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_b7.hex_8e.Thm_GlobalTheory_FibreNonzero_isIso_snd_left
import Theorems.hex_1e.hex_d2.Thm_GlobalTheory_FibreNonzero_mem_nonzeroLocus_pullOne
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_ba.hex_02.Thm_GlobalTheory_isReduced_of_smooth_of_isReduced


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU GlobalTheory.LN GlobalTheory.PsiRing
noncomputable section
open GlobalTheory GlobalTheory.SectionUnif
variable {R V : Type} [CommRing R] [IsDomain R] [CommRing V] [IsDomain V] {I : Ideal R} {I' : Ideal V}
  {D : DegPre R} {D' : DegPre V} {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {A' : PolAV (Spec (CommRingCat.of (FractionRing V)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] {G' : Over (Spec (CommRingCat.of V))} [GrpObj G']
  [IsCommMonObj G']
namespace GlobalTheory.SectionUnif
theorem _root_.solution (U : PreU I D A G) (θ : LB.Sec U.P.L.L) (k : U.P.L.L.ι) (hθ : θ.f k ≠ 0) :
    ∃ (σ : U.SecGT (𝟙_ _) 1) (y : (𝟙_ _ ⊗ G).left), y ∈ nonzeroLocus σ := by
  have := U.semi.smooth
  have : IsReduced G.left := isReduced_of_smooth_of_isReduced G.hom
  have := FibreNonzero.isIso_snd_left G
  have h : G.left.basicOpen (θ.f k) ≠ ⊥ := fun h => hθ ((basicOpen_eq_bot_iff _).1 h)
  obtain ⟨g, hg⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 h
  obtain ⟨z, rfl⟩ := (snd (𝟙_ _) G).left.surjective g
  exact ⟨FibreNonzero.pullOne θ _, z, FibreNonzero.mem_nonzeroLocus_pullOne θ _ z k hg⟩
end GlobalTheory.SectionUnif
