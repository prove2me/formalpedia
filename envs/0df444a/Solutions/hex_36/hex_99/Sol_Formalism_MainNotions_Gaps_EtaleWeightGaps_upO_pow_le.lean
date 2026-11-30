-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.upO_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:51:51.917323+00:00
-- url     : https://prove2.me/submissions/19a34105-f06d-4d9f-b9e2-557f4d8182c3

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_94.hex_ed.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ZeroGeneratorsLeThetaSpan
import Theorems.hex_94.hex_83.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_upO_mul_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ)
variable {X}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (A : Submodule (𝓞 B.KO) X.Forms) (n : ℕ) : upO X la N A ^ n ≤ upO X la N (A ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Submodule.one_le]
    exact Submodule.subset_span ⟨1, Submodule.one_le.1 le_rfl, map_one _⟩
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (mul_le_mul' ih le_rfl).trans (upO_mul_le la N _ _)
end Formalism.MainNotions.Gaps.EtaleWeightGaps
