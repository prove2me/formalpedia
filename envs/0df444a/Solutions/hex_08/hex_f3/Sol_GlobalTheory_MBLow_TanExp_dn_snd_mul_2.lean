-- Prove2me | solution 2 for GlobalTheory.MBLow.TanExp.dn_snd_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:41:27.579803+00:00
-- url     : https://prove2.me/submissions/576ff946-0445-49bd-9583-3490dc2cac41

import Mathlib
import Definitions.hex_df.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TanRel
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_b6.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorLiftsToDegenerationPoint
import Definitions.hex_a7.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigValD
import Definitions.hex_a1.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelTangentVectorTorusPointReducesToOriginStatement
import Definitions.hex_fc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSectionValueTangentEqAdicExpansionSumStatement
import Definitions.hex_5b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumDualNumberCoordsOfAdicSumStatement
import Definitions.hex_33.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstJetTermsGaugeUnitMulBaseChangeStatement
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValueGenericTangentEqUnitMulCombinationStatement
import Definitions.hex_01.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorSectionValueEqExpansionSum
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd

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
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.TanExp
variable {K : Type} [Field K]
theorem solution (u x : DualNumber K) : (u * x).snd = u.fst * x.snd + u.snd * x.fst := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold snd; try unfold u.fst; try unfold x.snd; first | rfl | ring | abel | norm_num | simp_all | grind)
