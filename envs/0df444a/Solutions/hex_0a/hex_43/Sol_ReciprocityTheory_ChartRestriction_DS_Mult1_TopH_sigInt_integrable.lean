-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.sigInt_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:54:36.648131+00:00
-- url     : https://prove2.me/submissions/ddc2a1bf-2400-491e-900a-a5fb4d835a7d

import Definitions.hex_e4.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HpkMulVecMulVec
import Definitions.hex_a6.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_SigIntIntegrable
import Theorems.hex_a1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_ae_G
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_aesm_G
import Theorems.hex_4c.hex_f3.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_test_cont
import Theorems.hex_c9.hex_c7.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_test_bound
import Theorems.hex_db.hex_be.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_int_ind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
theorem _root_.solution (D : RealPlaceData k r Wp Wp) (X : SigData k r) {φ : Mat k r → ℂ} (hφ : IsTestG φ) :
    Integrable (fun g : Mt k r => φ (Matrix.of g) • X.σ (Matrix.of g) X.w) D.μG := by
  obtain ⟨K, hK, M, hM0, R, hR0, hKR, hb⟩ := test_bound hφ
  refine Integrable.mono' ((int_ind D hK).const_mul M) ?_ ?_
  · exact aesm_G D ((test_cont hφ).smul (X.rep.2.2 X.w))
  · filter_upwards [ae_G D] with g hg
    rw [norm_smul, X.rep.2.1 _ hg, X.w_norm, mul_one]
    exact hb _ hg
end ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
