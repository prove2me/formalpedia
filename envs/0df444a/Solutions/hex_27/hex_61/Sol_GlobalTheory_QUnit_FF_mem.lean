-- Prove2me | solution 1 for GlobalTheory.QUnit.FF_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T02:45:13.84739+00:00
-- url     : https://prove2.me/submissions/75fa156f-1c79-43ac-9a18-a14d07980610

import Mathlib
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_d4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantFourierPartsBoundedClassMinimaStatement
import Definitions.hex_e5.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormLeOfMemMapPow
import Definitions.hex_f4.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassicalPointCentredClosedPointArithmetic
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_5d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTrivialisationCoordinateNeZeroClassicalStatement
import Definitions.hex_93.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemStalkOfClassicalValuesNormLeOneStatement
import Definitions.hex_0d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMinimalPsiCoordinateAssociatedFourierPower
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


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
open GlobalTheory GlobalTheory.QUnit
namespace GlobalTheory.QUnit
theorem _root_.solution {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω) (T : AddSubgroup S.Gam) (c : T →+ ZMod S.N) (k : S.J × (T → ZMod ((S.r * S.N) ^ 2))) : S.FF T c k ∈ S.R := by
  unfold ThetaSys.FF
  refine finsum_induction (fun v => v ∈ S.R) (zero_mem _) (fun _ _ => add_mem) fun t => ?_
  exact mul_mem (Subalgebra.algebraMap_mem _ _) (sum_mem fun i _ => mul_mem (Subalgebra.algebraMap_mem _ _) (S.ev_mem _ _))
end GlobalTheory.QUnit
