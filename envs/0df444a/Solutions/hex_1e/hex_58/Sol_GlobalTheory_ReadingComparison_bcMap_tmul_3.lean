-- Prove2me | solution 3 for GlobalTheory.ReadingComparison.bcMap_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:16:56.100592+00:00
-- url     : https://prove2.me/submissions/7ddc496b-ac0f-46dc-8af0-06b654439bdd

import Mathlib
import Definitions.hex_bf.hex_53.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieUpA
import Definitions.hex_61.hex_28.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_BaseChangeTensorProduct
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_15.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LinearIndependentOfIndepToC
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ReadingComparison
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps
  ReciprocityTheory.ChartRestriction.G.PullbackSections
open scoped TensorProduct
open GlobalTheory.IndefiniteRowSideFullHecke
variable {K L : Type} [Field K] [Field L] [Algebra K L] {σ : K →+* ℂ} {σ' : L →+* ℂ}
  {C W : Type} [AddCommGroup C] [Module K C] [AddCommGroup W] [Module ℂ W]
theorem solution (hσ : ∀ a, σ' (algebraMap K L a) = σ a) (f : C →ₛₗ[σ] W) (t : L) (x : C) :
    BaseChangeTensorProduct.bcMap hσ f (t ⊗ₜ x) = σ' t • f x := by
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
  | (try unfold BaseChangeTensorProduct.bcMap; first | rfl | ring | abel | norm_num | simp_all | grind)
