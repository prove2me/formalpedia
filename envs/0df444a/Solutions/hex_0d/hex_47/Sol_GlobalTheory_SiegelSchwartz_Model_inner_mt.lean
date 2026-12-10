-- Prove2me | solution 1 for GlobalTheory.SiegelSchwartz.Model.inner_mt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:15:40.056674+00:00
-- url     : https://prove2.me/submissions/4f576840-e0b9-4f27-9b38-cad1cb5d70fa

import Mathlib
import Definitions.hex_4a.hex_1b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilSiegelFormula_8ab34a23f7f69cc1
import Definitions.hex_c3.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FirstClauseRankZero
import Definitions.hex_3d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HypsSatisfiable
import Definitions.hex_3c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ShiftedAdditiveCharacterArchimedeanParameters
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_0c.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LeftInvTerm_8490c51f15d16bc2
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_54.hex_ee.Thm_GlobalTheory_AutFunCompare_adj_mul
import Theorems.hex_bb.hex_d6.Thm_GlobalTheory_CartanTrace_adj_mul
import Theorems.hex_11.hex_9a.Thm_GlobalTheory_FockCompare_IsCart_adj_mul
import Theorems.hex_87.hex_7e.Thm_GlobalTheory_HalfDecomp_adj_mul
import Theorems.hex_8e.hex_30.Thm_GlobalTheory_Ker_ONBasis_adj_mul
import Theorems.hex_57.hex_04.Thm_GlobalTheory_LeviRes_mt_unitary
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_MixModel_adj_mul
import Theorems.hex_a6.hex_e7.Thm_GlobalTheory_MixModel_mt_unitary
import Theorems.hex_9a.hex_12.Thm_GlobalTheory_RatAut_mt_unitary
import Theorems.hex_69.hex_97.Thm_GlobalTheory_RatEqui_adj_mul
import Theorems.hex_d6.hex_5c.Thm_GlobalTheory_SplitOnto_adj_mul
import Theorems.hex_aa.hex_bb.Thm_GlobalTheory_TowerForm_adj_mul
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_UnfoldRat_unfold
import Theorems.hex_29.hex_e6.Thm_GlobalTheory_UnitarySplit_adj_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.adj_mul



set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SiegelSchwartz GlobalTheory.SiegelSchwartz.Model
open GlobalTheory.StdUnn
variable {D : D7} {n : ℕ}
namespace GlobalTheory.SiegelSchwartz.Model
theorem _root_.solution (V : HSp D) (h : GA D V) (x y : Mx D V.rank n) :
    StdUnn.inner V (Formalism.L2.Theta.mt V h ⬝ x) (Formalism.L2.Theta.mt V h ⬝ y) = StdUnn.inner V x y := by
  unfold StdUnn.inner
  rw [adj_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (gA V), ← Matrix.mul_assoc (adj (Formalism.L2.Theta.mt V h)), mt_unitary]
end GlobalTheory.SiegelSchwartz.Model
