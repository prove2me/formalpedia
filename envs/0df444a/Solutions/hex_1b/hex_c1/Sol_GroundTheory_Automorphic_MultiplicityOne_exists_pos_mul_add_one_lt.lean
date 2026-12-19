-- Prove2me | solution 1 for GroundTheory.Automorphic.MultiplicityOne.exists_pos_mul_add_one_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T01:16:50.884239+00:00
-- url     : https://prove2.me/submissions/3b83f4e8-a2ef-4c10-a284-6b0538ef0508

import Mathlib
import Definitions.hex_71.hex_9f.Def_GroundTheory_AutomorphicForms_MultiplicityOne_ContinuousWhittakerOneRconvIntertwiner
import Definitions.hex_8a.hex_20.Def_GroundTheory_AutomorphicForms_UnitaryRepresentations_ExistsEqAlgebraMapOfIsSelfAdjoint
import Definitions.hex_0c.hex_28.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.MultiplicityOne
open Reduction AutomorphicForm RightCosetSpace CuspidalSpectrum FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
variable {μ : Measure (normOneGL K n)} [μ.IsHaarMeasure]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep (normOneGL K n) H}
omit [NumberField K] [μ.IsHaarMeasure] [CompleteSpace H]
namespace GroundTheory.Automorphic.MultiplicityOne
theorem _root_.solution {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ε' * (a + 1) < ε := by
  refine ⟨ε / (2 * (a + 1)), div_pos hε (by positivity), ?_⟩
  have h : ε / (2 * (a + 1)) * (a + 1) = ε / 2 := by field_simp
  rw [h]
  linarith
end GroundTheory.Automorphic.MultiplicityOne
