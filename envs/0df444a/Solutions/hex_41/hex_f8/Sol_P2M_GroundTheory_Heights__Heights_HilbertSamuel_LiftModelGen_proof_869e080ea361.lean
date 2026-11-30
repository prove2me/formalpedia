-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModelGen_proof_869e080ea361
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:42:38.549136+00:00
-- url     : https://prove2.me/submissions/00750969-b7e9-4ed3-86cb-8d0b3ade06bc

import Mathlib
import Definitions.hex_96.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftSpread
import Definitions.hex_1c.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftAtPrime
import Definitions.hex_ac.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModelNef
import Definitions.hex_60.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModelGen
import Definitions.hex_28.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftBirationalAmple
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
import Definitions.hex_dd.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftModel
import Theorems.hex_74.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_core_b2343b9f979f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace LiftModelGen
theorem _root_.solution (hS : LiftSpread.Statement) (hA : LiftAtPrime.Statement) : LiftModelGen.Statement := by
  intro K _ _ ι _ _ Ω _ _ y D N hV hQ hF
  classical
  obtain ⟨q₁, m, t₁, hq₁, hm, h₁⟩ := hS K ι Ω y D N hV hQ
  have hP := fun p (hp : p ∈ m.primeFactors) =>
    hA K ι Ω y D N p hV (Nat.prime_of_mem_primeFactors hp) (hF p (Nat.prime_of_mem_primeFactors hp))
  choose! qP tP hqP hP using hP
  obtain ⟨a, F, ha, hmem, hgen, -⟩ := LiftModel.core y N (fun _ _ => True) hq₁ hm h₁ qP tP hqP hP
    (q₃ := 1) (t₃ := 0) le_rfl fun _ _ => ⟨0, Fin.elim0, fun j => j.elim0, trivial⟩
  exact ⟨a, {x // x ∈ F}, inferInstance, Subtype.val, ha, fun j => hmem j j.2, hgen⟩
end LiftModelGen
end GroundTheory.Heights₂.Heights.HilbertSamuel
