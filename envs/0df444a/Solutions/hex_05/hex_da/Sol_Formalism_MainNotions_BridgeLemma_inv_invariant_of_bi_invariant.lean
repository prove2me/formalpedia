-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.inv_invariant_of_bi_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:14:28.820447+00:00
-- url     : https://prove2.me/submissions/b8cf6526-24bc-40c3-8371-94dc1fcfe131

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_65.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionConvolutionIdentity
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory
open scoped InnerProductSpace ComplexOrder ENNReal
variable {G : Type} [Group G] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [μ.IsOpenPosMeasure] [SigmaFinite μ]
    (f : G → ℝ) (hf : Continuous f) (hi : Integrable f μ) (h1 : 0 < f 1) : μ.IsInvInvariant := by
  have hUo : IsOpen {h : G | f 1 / 2 < f h} := isOpen_lt continuous_const hf
  have h1U : (1 : G) ∈ {h : G | f 1 / 2 < f h} := by
    show f 1 / 2 < f 1
    linarith
  have hUfin : μ {h : G | f 1 / 2 < f h} < ⊤ := by
    refine lt_of_le_of_lt (measure_mono fun h hh => ?_) (hi.measure_norm_ge_lt_top (half_pos h1))
    have hh' : f 1 / 2 < f h := hh
    show f 1 / 2 ≤ ‖f h‖
    rw [Real.norm_eq_abs]
    exact hh'.le.trans (le_abs_self _)
  have hso : IsOpen ({h : G | f 1 / 2 < f h} ∩ {h : G | f 1 / 2 < f h}⁻¹) := hUo.inter hUo.inv
  have hs1 : (1 : G) ∈ {h : G | f 1 / 2 < f h} ∩ {h : G | f 1 / 2 < f h}⁻¹ :=
    ⟨h1U, by rw [Set.mem_inv, inv_one]; exact h1U⟩
  have hsinv : ({h : G | f 1 / 2 < f h} ∩ {h : G | f 1 / 2 < f h}⁻¹)⁻¹ =
      {h : G | f 1 / 2 < f h} ∩ {h : G | f 1 / 2 < f h}⁻¹ := by
    rw [Set.inter_inv, inv_inv, Set.inter_comm]
  have hs0 : μ ({h : G | f 1 / 2 < f h} ∩ {h : G | f 1 / 2 < f h}⁻¹) ≠ 0 :=
    hso.measure_ne_zero μ ⟨1, hs1⟩
  have hstop : μ ({h : G | f 1 / 2 < f h} ∩ {h : G | f 1 / 2 < f h}⁻¹) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hUfin).ne
  have key := measure_eq_div_smul μ.inv μ hs0 hstop
  rw [Measure.inv_apply, hsinv, ENNReal.div_self hs0 hstop, one_smul] at key
  exact ⟨key⟩
end Formalism.MainNotions.BridgeLemma
