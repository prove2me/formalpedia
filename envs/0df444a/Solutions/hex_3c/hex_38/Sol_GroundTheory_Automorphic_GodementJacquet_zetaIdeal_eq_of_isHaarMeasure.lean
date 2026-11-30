-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.zetaIdeal_eq_of_isHaarMeasure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:07:09.806763+00:00
-- url     : https://prove2.me/submissions/11f09712-7afd-4d20-9bc4-562846d81763

import Mathlib
import Definitions.hex_db.hex_ae.Def_GroundTheory_AutomorphicForms_GL2_GJLaurentIdeal
import Definitions.hex_34.hex_fb.Def_GroundTheory_AutomorphicForms_GL2_GJZetaCore
import Definitions.hex_12.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJLocalZeta
import Theorems.hex_04.hex_39.Thm_GroundTheory_Automorphic_GodementJacquet_zetaIdeal_le_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Polynomial
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {π : Representation ℂ (GL (Fin n) F) V}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (μ ν : Measure (GL (Fin n) F)) [μ.IsHaarMeasure]
    [ν.IsHaarMeasure] : zetaIdeal π μ = zetaIdeal π ν := by
  have key : ∀ (μ ν : Measure (GL (Fin n) F)) [μ.IsHaarMeasure] [ν.IsHaarMeasure],
      zetaIdeal π μ ≤ zetaIdeal π ν := by
    intro μ ν _ _
    rw [Measure.isMulLeftInvariant_eq_smul ν μ]
    exact zetaIdeal_le_smul μ (Measure.haarScalarFactor_pos_of_isHaarMeasure ν μ).ne'
  exact le_antisymm (key μ ν) (key ν μ)
end GroundTheory.Automorphic.GodementJacquet
