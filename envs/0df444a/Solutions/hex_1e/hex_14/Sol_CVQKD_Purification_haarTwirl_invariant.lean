-- Prove2me | solution 1 for CVQKD.Purification.haarTwirl_invariant
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:33.912245+00:00
-- url     : https://prove2.me/submissions/e86feca1-4fd8-4668-94ae-98874906a726

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_b4.hex_49.Def_CVQKD_Purification_FiniteConvexity
import Definitions.hex_b6.hex_b5.Def_CVQKD_Purification_FiniteTwirl
import Definitions.hex_f8.hex_d4.Def_CVQKD_Purification_HaarMeasure

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Set MeasureTheory Matrix
open CVQKD
open CVQKD.Purification
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ]
  (W : G →* Matrix.unitaryGroup I ℂ)

theorem solution [μ.IsMulLeftInvariant] (hW : Continuous W)
    (V : G) (M : Matrix I I ℂ) :
    (W V).val * haarTwirl μ W M * (W V).valᴴ = haarTwirl μ W M := by
  change unitaryConjugation (W V) (haarTwirl μ W M) = _
  conv_lhs => rw [haarTwirl_apply μ W hW]
  have hi : Integrable (fun U => (W U).val * M * (W U).valᴴ) μ :=
    ((ContinuousLinearMap.apply ℂ (Matrix I I ℂ) M).integrable_comp
      (integrable_unitaryConjugation μ W hW))
  rw [← (unitaryConjugation (W V)).integral_comp_comm hi]
  calc
    _ = ∫ U, unitaryConjugation (W (V * U)) M ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun U => by
        change unitaryConjugation (W V) (unitaryConjugation (W U) M) =
          unitaryConjugation (W (V * U)) M
        rw [map_mul, unitaryConjugation_mul]
        rfl
    _ = ∫ U, unitaryConjugation (W U) M ∂μ :=
      integral_mul_left_eq_self (μ := μ) (fun U => unitaryConjugation (W U) M) V
    _ = haarTwirl μ W M := (haarTwirl_apply μ W hW M).symm
