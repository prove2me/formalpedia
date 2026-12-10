-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.isoK_hermitian_sum_eq_emb4_hermitian_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T06:07:53.131378+00:00
-- url     : https://prove2.me/submissions/15b11b36-1aef-48a7-8341-f26d73908ff1

import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_12.hex_46.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_StdLat
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_70.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_Th0CharMulOpUTh0HalfPeriodEq
import Definitions.hex_f7.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlockFirstBlockEmb
import Definitions.hex_7c.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyGaussianIntegralsCongrFact
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_85.hex_5f.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_QuasiPeriodConstUniqueOf
import Definitions.hex_94.hex_45.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ThIndep
import Definitions.hex_f7.hex_56.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DetIdealsKernelNormOne
import Definitions.hex_7c.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_ce.hex_ff.Thm_Formalism_L2_Ker_Cd_Inhab_mem_stdL
import Theorems.hex_e9.hex_b7.Thm_Formalism_L2_Ker_Cd_Inhab_single_mem_stdL
import Theorems.hex_9d.hex_91.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_CU_emb_conj
import Theorems.hex_94.hex_07.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_FL_emb_conj
import Theorems.hex_7c.hex_1f.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_FL_sum_tau_trace
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_ff.hex_df.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_mem_stdL
import Theorems.hex_04.hex_58.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_single_mem_stdL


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
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd
open Formalism.L2.Th1.H
open Formalism.MainNotions
open Formalism.L2.Ker.Cd.Inhab (mem_stdL single_mem_stdL)
open Formalism.L2.Ker.Cd.IntegralLatticeDensity
variable {D : Car}
namespace Formalism.L2.Ker.Cd
theorem _root_.solution (γ : IsoK D) (x y : Fin 4 → D.host.E) :
    ∑ w, D.host.φ₀ ((γ.g x w : D.host.K) : D.host.E) * conj (D.host.φ₀ ((γ.g y w : D.host.K) : D.host.E))
      = ∑ w, emb4 D x w * conj (emb4 D y w) := by
  calc ∑ w, D.host.φ₀ ((γ.g x w : D.host.K) : D.host.E) * conj (D.host.φ₀ ((γ.g y w : D.host.K) : D.host.E))
      = D.host.φ₀ (∑ w, algebraMap D.host.K D.host.E (γ.g x w)
          * D.host.conj (algebraMap D.host.K D.host.E (γ.g y w))) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun w _ => ?_
        rw [map_mul, CU.emb_conj]; rfl
    _ = D.host.φ₀ (algebraMap D.host.K D.host.E
          (∑ a, Algebra.trace D.host.K D.host.E (x a * D.host.conj (y a)))) := by rw [γ.isom]
    _ = ∑ a, D.host.φ₀ (algebraMap D.host.K D.host.E
          (Algebra.trace D.host.K D.host.E (x a * D.host.conj (y a)))) := by rw [map_sum, map_sum]
    _ = ∑ a, ∑ τ, TaylorLogMetric.embT D τ (x a * D.host.conj (y a)) :=
        Finset.sum_congr rfl fun a _ => by rw [FL.sum_tau_trace]; rfl
    _ = ∑ w, emb4 D x w * conj (emb4 D y w) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun τ _ => ?_
        rw [map_mul, CU.emb_conj]; rfl
end Formalism.L2.Ker.Cd
