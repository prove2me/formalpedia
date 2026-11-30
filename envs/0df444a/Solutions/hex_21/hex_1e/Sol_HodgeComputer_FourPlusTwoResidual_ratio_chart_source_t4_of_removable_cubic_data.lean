-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.ratio_chart_source_t4_of_removable_cubic_data
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T10:52:12.293438+00:00
-- url     : https://prove2.me/submissions/2157cfcf-7f5d-4e06-99f8-62c858fac42a

import Definitions.hex_04.hex_09.Def_HodgeComputerFourPlusTwoWormholeBridge

set_option autoImplicit false
noncomputable section

open HodgeComputer.FourPlusTwoResidual

theorem solution
    {K : Type} [Field K] [CharZero K]
    (Dr Ds Dt : Derivation ℤ K K)
    (a s t P qr qs qt : K)
    (ha : a ≠ 0) (ht : t ≠ 0)
    (hDa : Dr a = 0) (hDsa : Ds a = 0) (hDta : Dt a = 0)
    (hDt : Dr t = 0) (hDst : Ds t = 0) (hDtt : Dt t = 1)
    (hDss : Ds s = 1)
    (hRem : -(P * (Dr qr + Ds qs + Dt qt) -
        (2 / 3 : K) * (qr * Dr P + qs * Ds P + qt * Dt P)) = t ^ 4) :
    RatioChartSourceT4 Dr Ds Dt P qr qs qt t :=
  hRem
