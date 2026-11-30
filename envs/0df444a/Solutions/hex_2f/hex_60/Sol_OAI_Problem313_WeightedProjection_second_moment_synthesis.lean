-- Prove2me | solution 1 for OAI.Problem313.WeightedProjection.second_moment_synthesis
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T03:14:00.937433+00:00
-- url     : https://prove2.me/submissions/2712b698-4a5d-4cdf-ace3-034edae23955

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/SharpThreshold/ProjectionIdentities.lean:L53-L71
-- (upload_full_project.md Phase 4): solution for node OAI.Problem313.WeightedProjection.second_moment_synthesis. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_ac.hex_bd.Def_SharpThreshold
import Definitions.hex_ca.hex_48.Def_OAI_Combinatorics_SharpThreshold_Model
import Definitions.hex_08.hex_71.Def_OAI_Combinatorics_SharpThreshold_BlockOrbit
import Definitions.hex_8c.hex_7f.Def_OAI_Combinatorics_SharpThreshold_FourierBasis
import Definitions.hex_bc.hex_22.Def_OAI_Combinatorics_SharpThreshold_FourierOrthogonality
import Definitions.hex_b4.hex_c2.Def_OAI_Combinatorics_SharpThreshold_FourierOption
import Definitions.hex_71.hex_14.Def_OAI_Combinatorics_SharpThreshold_SupportDegree
import Definitions.hex_24.hex_61.Def_OAI_Combinatorics_SharpThreshold_BlockCounting
import Definitions.hex_35.hex_8d.Def_OAI_Combinatorics_SharpThreshold_GraphBlockCapture
import Definitions.hex_2e.hex_84.Def_OAI_Combinatorics_SharpThreshold_Permutation
import Definitions.hex_72.hex_de.Def_OAI_Combinatorics_SharpThreshold_InfluenceReindex
import Definitions.hex_72.hex_5e.Def_OAI_Combinatorics_SharpThreshold_BlockRestrictionSymmetry
import Definitions.hex_5e.hex_e9.Def_OAI_Combinatorics_SharpThreshold_BlockSymmetry
import Definitions.hex_7f.hex_d6.Def_OAI_Combinatorics_SharpThreshold_BlockOrbits
import Definitions.hex_bb.hex_29.Def_OAI_Combinatorics_SharpThreshold_Probability
import Definitions.hex_bc.hex_b0.Def_OAI_Combinatorics_SharpThreshold_FourierVariance
import Definitions.hex_df.hex_d9.Def_OAI_Combinatorics_SharpThreshold_RussoReindex
import Definitions.hex_fa.hex_93.Def_OAI_Combinatorics_SharpThreshold_FourierDerivative
import Definitions.hex_c6.hex_06.Def_OAI_Combinatorics_SharpThreshold_BooleanDerivative
import Definitions.hex_2f.hex_91.Def_OAI_Combinatorics_SharpThreshold_RestrictionInfluence
import Definitions.hex_90.hex_c8.Def_OAI_Combinatorics_SharpThreshold_RestrictionMassSubtype
import Definitions.hex_99.hex_aa.Def_OAI_Combinatorics_SharpThreshold_ProjectionIdentities
import Theorems.hex_48.hex_59.Thm_OAI_Problem313_WeightedProjection_coefficient_synthesis

-- ---- from OAI.Combinatorics.SharpThreshold.ProjectionIdentities ----
namespace OAI

universe u v

noncomputable section

namespace Problem313.WeightedProjection

open scoped BigOperators

variable {ι : Type u} {X : Type v} [Fintype X]

/-- Pairing a function with a finite spectral expansion pairs its coefficients. -/
theorem inner_synthesis (w : X → ℝ) (basis : ι → X → ℝ)
    (f : X → ℝ) (L : Finset ι) (c : ι → ℝ) :
    (∑ x, w x * f x * synthesis basis L c x) =
      ∑ i ∈ L, c i * coefficient w basis f i := by
  simp only [synthesis, coefficient, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro x hx
  ring

/-- The squared norm of a finite orthonormal expansion is its coefficient energy. -/
theorem second_moment_synthesis [DecidableEq ι]
    (w : X → ℝ) (basis : ι → X → ℝ)
    (horth : ∀ i j, (∑ x, w x * basis i x * basis j x) = if i = j then 1 else 0)
    (L : Finset ι) (c : ι → ℝ) :
    (∑ x, w x * (synthesis basis L c x) ^ 2) = ∑ i ∈ L, (c i) ^ 2 := by
  have hid := inner_synthesis w basis (synthesis basis L c) L c
  simp only [coefficient_synthesis w basis horth] at hid
  calc
    (∑ x, w x * (synthesis basis L c x) ^ 2) =
        ∑ x, w x * synthesis basis L c x * synthesis basis L c x := by
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = ∑ i ∈ L, c i * (if i ∈ L then c i else 0) := hid
    _ = ∑ i ∈ L, (c i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [hi, pow_two]

end Problem313.WeightedProjection

end

end OAI

-- ---- platform node ----
open OAI OAI.Problem313 OAI.Problem313.WeightedProjection
open scoped BigOperators


theorem solution.{u,v} : type_of% @_root_.OAI.Problem313.WeightedProjection.second_moment_synthesis.{u,v} := @_root_.OAI.Problem313.WeightedProjection.second_moment_synthesis.{u,v}
