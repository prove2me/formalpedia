-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_dual_equiv_97ca67004b5e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:36:15.533879+00:00
-- url     : https://prove2.me/submissions/af4517f1-6761-481c-b1e5-ac43339ef9b9

import Mathlib
import Definitions.hex_1b.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Statements
import Definitions.hex_ef.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsClosedUnitaryOfComplex
import Definitions.hex_0c.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StDualIndexFinite
import Definitions.hex_da.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_DivisionPairOfAdelicFormsFaceColumnsData
import Theorems.hex_17.hex_47.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_archEmbed_equiv_f5c52b27c4c8
import Theorems.hex_9a.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_vecAt_equiv_4eae61b5c284
import Theorems.hex_87.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_invApply_equiv_54165e2f43e2
import Theorems.hex_01.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Majorant_equiv_f512e222f143
import Theorems.hex_b8.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Majorant_len_equiv_bbfadde09106
import Theorems.hex_4a.hex_41.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_mem_latOf_caac081535b1
import Theorems.hex_23.hex_36.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_IsLattice_equiv_9b5710ab838f
import Theorems.hex_6b.hex_85.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_isIntegral_conj_iff_25d40c14738f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison
open NumberField GroundTheory.Automorphic Module Matrix MeasureTheory
open scoped ENNReal ComplexOrder Pointwise
noncomputable section
set_option linter.unusedSectionVars false
variable {F : Type*} {E : Type} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable [IsCMField E]
variable {W : Type*} [AddCommGroup W] [Module E W] {N : ℕ}
variable (h : HermitianForm F E W) (v : Basis (Fin N) E W)
variable {h v}
namespace GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison
namespace dual
theorem _root_.solution (L : Submodule (𝓞 E) (Fin N → E)) :
    latOf v (IndefiniteRowSideFullHecke.FiniteCovolume.dual (divisionPairOfAdelicFormsFaceColumnsData h v) L) = dualLattice h (latOf v L) := by
  ext y
  change (∀ x ∈ L, IsIntegral ℤ ((divisionPairOfAdelicFormsFaceColumnsData h v).h (v.equivFun y) x)) ↔
    ∀ x ∈ latOf v L, h.toSesq y x ∈ integralClosure ℤ E
  constructor
  · intro hy x hx
    have := hy _ (mem_latOf.mp hx)
    rw [HermSpace.h.equiv, ← h.isSymm.eq y x, isIntegral_conj_iff] at this
    exact this
  · intro hy x hx
    have := hy (v.equivFun.symm x) (by rwa [mem_latOf, LinearEquiv.apply_symm_apply])
    rw [← v.equivFun.apply_symm_apply x, HermSpace.h.equiv, ← h.isSymm.eq, isIntegral_conj_iff]
    exact this
end dual
end GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison
