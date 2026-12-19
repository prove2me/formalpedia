-- Prove2me | solution 1 for cert246Data.shared_checks
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T18:18:06.842088+00:00
-- url     : https://prove2.me/submissions/a0c3ca0b-0684-4dea-9452-9330a423b087

import Definitions.hex_7f.hex_7b.Def_PG246_PolynomialData
set_option maxRecDepth 100000
set_option maxHeartbeats 3200000
theorem solution :
    (cert246Kernel.dataCheck 272 1295 12 25 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.labelEnc) = Bool.true ∧
    (cert246Kernel.encCheck 272 12 12 cert246Data.sigEnc) = Bool.true ∧
    (cert246Data.eraseTargetCheck 272 25 10 1023 cert246Data.sigEnc cert246Data.eraseTargetT) = Bool.true ∧
    (cert246Kernel.factCheck 115792089237316195423570985008687907853269984665640564039457584007913129639935 49 cert246Data.factT) = Bool.true := by
  exact ⟨Eq.refl true, Eq.refl true, Eq.refl true, Eq.refl true⟩
