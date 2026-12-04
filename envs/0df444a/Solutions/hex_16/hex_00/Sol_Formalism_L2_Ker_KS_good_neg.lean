-- Prove2me | solution 1 for Formalism.L2.Ker.KS.good_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:10:06.740891+00:00
-- url     : https://prove2.me/submissions/2371bf5e-975e-4322-977f-a60854c36810

import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_67.hex_a4.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_RelIndexNeZeroOfNsmulMem
import Definitions.hex_b7.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_NormLeOneOfRoot
import Definitions.hex_83.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_NsmulRelIdxMem
import Definitions.hex_f8.hex_f8.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapDet
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_50.hex_d8.Thm_PI_KLW_Unimod_neg_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.KS
open Formalism.MainNotions
open Formalism.L2.Th1.H (stdLat pow4 imgLat relIdx IsIsom IsSelfDual dualLat altE)
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.Ker.KS
theorem _root_.solution {p : ℕ} (Lt : AddSubgroup V) (T : V →ₗ[ℂ] V) {x : V} (hx : Good p Lt T x) : Good p Lt T (-x) := by
  obtain ⟨k, hk, h1⟩ := hx
  refine ⟨k, hk, ?_⟩
  rw [map_neg, smul_neg]
  exact Lt.neg_mem h1
end Formalism.L2.Ker.KS
