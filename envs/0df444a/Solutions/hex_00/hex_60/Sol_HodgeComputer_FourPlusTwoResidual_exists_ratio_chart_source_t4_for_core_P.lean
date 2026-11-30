-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.exists_ratio_chart_source_t4_for_core_P
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T10:52:11.731047+00:00
-- url     : https://prove2.me/submissions/9cfd058d-12e1-4fd3-99ce-acd0d9141085
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_a9.hex_70.Thm_HodgeComputer_FourPlusTwoResidual_exists_removable_cubic_t4_section_for_core_ratio_P
import Theorems.hex_21.hex_1e.Thm_HodgeComputer_FourPlusTwoResidual_ratio_chart_source_t4_of_removable_cubic_data
import Definitions.hex_04.hex_09.Def_HodgeComputerFourPlusTwoWormholeBridge
import Definitions.hex_76.hex_da.Def_HodgeComputerFourPlusTwoRatioChartFrame
import Mathlib.RingTheory.Localization.FractionRing

set_option autoImplicit false
noncomputable section

open HodgeComputer.FourPlusTwoResidual
open MvPolynomial

theorem solution
    {K : Type} [Field K] [CharZero K]
    [Algebra (MvPolynomial (Fin 4) ℂ) K]
    [IsFractionRing (MvPolynomial (Fin 4) ℂ) K]
    (δ : Fin 4 → Derivation ℤ K K)
    (Dr Ds Dt : Derivation ℤ K K)
    (a s t P : K)
    (ha : a ≠ 0) (ht : t ≠ 0)
    (hP : a ^ 6 * P = algebraMap (MvPolynomial (Fin 4) ℂ) K core)
    (hSrc : a ^ 6 * t ^ 3 = algebraMap (MvPolynomial (Fin 4) ℂ) K coreSource)
    (hFrame : RatioChartDeltaFrame δ Dr Ds Dt a s t)
    (hDa : Dr a = 0) (hDsa : Ds a = 0) (hDta : Dt a = 0)
    (hDt : Dr t = 0) (hDst : Ds t = 0) (hDtt : Dt t = 1)
    (hDss : Ds s = 1) :
    ∃ (qr qs qt : K), RatioChartSourceT4 Dr Ds Dt P qr qs qt t := by
  obtain ⟨qr, qs, qt, hRem⟩ :=
    exists_removable_cubic_t4_section_for_core_ratio_P δ Dr Ds Dt a s t P
      ha ht hP hSrc hFrame hDa hDsa hDta hDt hDst hDtt hDss
  exact ⟨qr, qs, qt,
    ratio_chart_source_t4_of_removable_cubic_data Dr Ds Dt a s t P qr qs qt
      ha ht hDa hDsa hDta hDt hDst hDtt hDss hRem⟩
