-- Prove2me | solution 1 for GlobalTheory.GtBasis.isTangent_tanComb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T10:49:03.994755+00:00
-- url     : https://prove2.me/submissions/c4c81eda-5c2d-4424-b88a-ced6ba3a5dd5

import Mathlib
import Definitions.hex_df.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TanRel
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_f7.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationPointsAddPullTangent
import Definitions.hex_b6.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorLiftsToDegenerationPoint
import Definitions.hex_78.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationTangentPointUniqueLift
import Definitions.hex_53.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentRelationAdditiveScaling
import Definitions.hex_90.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsPointOfIffThick
import Definitions.hex_66.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionTangentCharacterValuesAdditiveStatement
import Definitions.hex_e2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusTangentCombinationCharacterValuesStatement
import Definitions.hex_de.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieBasisTorusExtensionOfLiftsAndDuals
import Theorems.hex_f5.hex_d0.Thm_GlobalTheory_GtBasis_isTangent_iff
import Theorems.hex_ab.hex_7c.Thm_GlobalTheory_GtBasis_isTangent_mul
import Theorems.hex_5b.hex_8d.Thm_GlobalTheory_GtBasis_isTangent_scale
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_2d.hex_f2.Thm_GlobalTheory_HolLieFrame_isTangent_mul
import Theorems.hex_66.hex_a8.Thm_GlobalTheory_KS_SquareField_isTangent_iff
import Theorems.hex_b0.hex_e6.Thm_GlobalTheory_PowLie_isTangent_iff
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_8a.hex_fe.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_isTangent_iff
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.GtBasis
open GlobalTheory.TorusModel
variable {R : Type} [CommRing R]
variable {G : Over (Sp R)} [GrpObj G]
namespace GlobalTheory.GtBasis
theorem _root_.solution {m : ℕ} (c : Fin m → R) {v : Fin m → (epsR R ⟶ G)} (h : ∀ i, IsTangent (v i)) :
    IsTangent (tanComb c v) := by
  unfold tanComb
  refine List.prod_induction (fun y => IsTangent y) (fun _ _ => isTangent_mul) ?_ ?_
  · exact (isTangent_iff _).2 (MonObj.comp_one _)
  · intro y hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    exact isTangent_scale _ (h i)
end GlobalTheory.GtBasis
