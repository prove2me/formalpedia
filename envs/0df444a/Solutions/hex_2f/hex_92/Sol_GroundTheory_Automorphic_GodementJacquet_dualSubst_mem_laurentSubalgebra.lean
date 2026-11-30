-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.dualSubst_mem_laurentSubalgebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:36:17.749304+00:00
-- url     : https://prove2.me/submissions/b1ae0219-b574-472f-a3da-3ac1f39d4d70

import Mathlib
import Definitions.hex_4f.hex_68.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFECoeff
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_16.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFEGamma
import Theorems.hex_68.hex_06.Thm_GroundTheory_Automorphic_GodementJacquet_dualSubst_algebraMap
import Theorems.hex_9b.hex_7a.Thm_GroundTheory_Automorphic_GodementJacquet_C_mem_laurentSubalgebra
import Theorems.hex_51.hex_b1.Thm_GroundTheory_Automorphic_GodementJacquet_X_inv_mem_laurentSubalgebra
import Theorems.hex_38.hex_28.Thm_GroundTheory_Automorphic_GodementJacquet_X_mem_laurentSubalgebra


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Measures GJMatrix Polynomial
open scoped NNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} [MeasurableSpace (GL (Fin n) F)]
  [BorelSpace (GL (Fin n) F)]
universe u
variable {V : Type u} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}
omit [MeasurableSpace F] [BorelSpace F]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {L : RatFunc ℂ} (hL : L ∈ laurentSubalgebra) :
    dualSubst F L ∈ laurentSubalgebra := by
  have hX : dualSubst F RatFunc.X = dualVar F := by
    rw [← RatFunc.algebraMap_X, dualSubst_algebraMap, aeval_X]
  have hle : laurentSubalgebra ≤ (laurentSubalgebra).comap (dualSubst F) := by
    rw [laurentSubalgebra, Algebra.adjoin_le_iff]
    rintro y (rfl | rfl)
    · rw [SetLike.mem_coe, Subalgebra.mem_comap, hX, dualVar]
      exact mul_mem (C_mem_laurentSubalgebra _) X_inv_mem_laurentSubalgebra
    · rw [SetLike.mem_coe, Subalgebra.mem_comap, map_inv₀, hX, dualVar, mul_inv, inv_inv,
        ← map_inv₀]
      exact mul_mem (C_mem_laurentSubalgebra _) X_mem_laurentSubalgebra
  exact hle hL
end GroundTheory.Automorphic.GodementJacquet
