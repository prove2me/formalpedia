-- Prove2me | solution 1 for H65K.Platform.HighGroup014.zeros
-- status  : ACCEPTED   (prove)
-- author  : @Johan Mercedes
-- created : 2026-10-28T07:09:30.948043+00:00
-- url     : https://prove2.me/submissions/08ef4a10-c5c2-419f-8250-de4b7626a6c5

import Theorems.hex_6f.hex_b9.Thm_TaoFivePrimes_arda_rh65k_arithmetic_group056
import Theorems.hex_d7.hex_3c.Thm_TaoFivePrimes_arda_rh65k_arithmetic_group057
import Theorems.hex_8b.hex_60.Thm_TaoFivePrimes_arda_rh65k_arithmetic_group058
import Theorems.hex_6e.hex_93.Thm_TaoFivePrimes_arda_rh65k_arithmetic_group059
import Theorems.hex_5e.hex_7d.Thm_RS5_bandZeros_of_ok
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH65K_0448
theorem checked : RS5.bandOK' samples = true := ((TaoFivePrimes.arda_rh65k_arithmetic_group056).1).1
end RH65K_0448

namespace RH65K_0449
theorem checked : RS5.bandOK' samples = true := (((TaoFivePrimes.arda_rh65k_arithmetic_group056).2).1).1
end RH65K_0449

namespace RH65K_0450
theorem checked : RS5.bandOK' samples = true := ((((TaoFivePrimes.arda_rh65k_arithmetic_group056).2).2).1).1
end RH65K_0450

namespace RH65K_0451
theorem checked : RS5.bandOK' samples = true := (((((TaoFivePrimes.arda_rh65k_arithmetic_group056).2).2).2).1).1
end RH65K_0451

namespace RH65K_0452
theorem checked : RS5.bandOK' samples = true := ((((((TaoFivePrimes.arda_rh65k_arithmetic_group056).2).2).2).2).1).1
end RH65K_0452

namespace RH65K_0453
theorem checked : RS5.bandOK' samples = true := (((((((TaoFivePrimes.arda_rh65k_arithmetic_group056).2).2).2).2).2).1).1
end RH65K_0453

namespace RH65K_0454
theorem checked : RS5.bandOK' samples = true := ((((((((TaoFivePrimes.arda_rh65k_arithmetic_group056).2).2).2).2).2).2).1).1
end RH65K_0454

namespace RH65K_0455
theorem checked : RS5.bandOK' samples = true := ((((((((TaoFivePrimes.arda_rh65k_arithmetic_group056).2).2).2).2).2).2).2).1
end RH65K_0455

namespace RH65K_0456
theorem checked : RS5.bandOK' samples = true := ((TaoFivePrimes.arda_rh65k_arithmetic_group057).1).1
end RH65K_0456

namespace RH65K_0457
theorem checked : RS5.bandOK' samples = true := (((TaoFivePrimes.arda_rh65k_arithmetic_group057).2).1).1
end RH65K_0457

namespace RH65K_0458
theorem checked : RS5.bandOK' samples = true := ((((TaoFivePrimes.arda_rh65k_arithmetic_group057).2).2).1).1
end RH65K_0458

namespace RH65K_0459
theorem checked : RS5.bandOK' samples = true := (((((TaoFivePrimes.arda_rh65k_arithmetic_group057).2).2).2).1).1
end RH65K_0459

namespace RH65K_0460
theorem checked : RS5.bandOK' samples = true := ((((((TaoFivePrimes.arda_rh65k_arithmetic_group057).2).2).2).2).1).1
end RH65K_0460

namespace RH65K_0461
theorem checked : RS5.bandOK' samples = true := (((((((TaoFivePrimes.arda_rh65k_arithmetic_group057).2).2).2).2).2).1).1
end RH65K_0461

namespace RH65K_0462
theorem checked : RS5.bandOK' samples = true := ((((((((TaoFivePrimes.arda_rh65k_arithmetic_group057).2).2).2).2).2).2).1).1
end RH65K_0462

namespace RH65K_0463
theorem checked : RS5.bandOK' samples = true := ((((((((TaoFivePrimes.arda_rh65k_arithmetic_group057).2).2).2).2).2).2).2).1
end RH65K_0463

namespace RH65K_0464
theorem checked : RS5.bandOK' samples = true := ((TaoFivePrimes.arda_rh65k_arithmetic_group058).1).1
end RH65K_0464

namespace RH65K_0465
theorem checked : RS5.bandOK' samples = true := (((TaoFivePrimes.arda_rh65k_arithmetic_group058).2).1).1
end RH65K_0465

namespace RH65K_0466
theorem checked : RS5.bandOK' samples = true := ((((TaoFivePrimes.arda_rh65k_arithmetic_group058).2).2).1).1
end RH65K_0466

namespace RH65K_0467
theorem checked : RS5.bandOK' samples = true := (((((TaoFivePrimes.arda_rh65k_arithmetic_group058).2).2).2).1).1
end RH65K_0467

namespace RH65K_0468
theorem checked : RS5.bandOK' samples = true := ((((((TaoFivePrimes.arda_rh65k_arithmetic_group058).2).2).2).2).1).1
end RH65K_0468

namespace RH65K_0469
theorem checked : RS5.bandOK' samples = true := (((((((TaoFivePrimes.arda_rh65k_arithmetic_group058).2).2).2).2).2).1).1
end RH65K_0469

namespace RH65K_0470
theorem checked : RS5.bandOK' samples = true := ((((((((TaoFivePrimes.arda_rh65k_arithmetic_group058).2).2).2).2).2).2).1).1
end RH65K_0470

namespace RH65K_0471
theorem checked : RS5.bandOK' samples = true := ((((((((TaoFivePrimes.arda_rh65k_arithmetic_group058).2).2).2).2).2).2).2).1
end RH65K_0471

namespace RH65K_0472
theorem checked : RS5.bandOK' samples = true := ((TaoFivePrimes.arda_rh65k_arithmetic_group059).1).1
end RH65K_0472

namespace RH65K_0473
theorem checked : RS5.bandOK' samples = true := (((TaoFivePrimes.arda_rh65k_arithmetic_group059).2).1).1
end RH65K_0473

namespace RH65K_0474
theorem checked : RS5.bandOK' samples = true := ((((TaoFivePrimes.arda_rh65k_arithmetic_group059).2).2).1).1
end RH65K_0474

namespace RH65K_0475
theorem checked : RS5.bandOK' samples = true := (((((TaoFivePrimes.arda_rh65k_arithmetic_group059).2).2).2).1).1
end RH65K_0475

namespace RH65K_0476
theorem checked : RS5.bandOK' samples = true := ((((((TaoFivePrimes.arda_rh65k_arithmetic_group059).2).2).2).2).1).1
end RH65K_0476

namespace RH65K_0477
theorem checked : RS5.bandOK' samples = true := (((((((TaoFivePrimes.arda_rh65k_arithmetic_group059).2).2).2).2).2).1).1
end RH65K_0477

namespace RH65K_0478
theorem checked : RS5.bandOK' samples = true := ((((((((TaoFivePrimes.arda_rh65k_arithmetic_group059).2).2).2).2).2).2).1).1
end RH65K_0478

namespace RH65K_0479
theorem checked : RS5.bandOK' samples = true := ((((((((TaoFivePrimes.arda_rh65k_arithmetic_group059).2).2).2).2).2).2).2).1
end RH65K_0479

namespace H65K_PlatformHighBatch0448
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0448.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0448.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0448.samples = true
  exact RH65K_0448.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((3491718488 : ℝ) / 65536) ((3497539723 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((3491718488 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0448.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((3497539723 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0448.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0448

namespace H65K_PlatformHighBatch0449
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0449.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0449.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0449.samples = true
  exact RH65K_0449.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((3497539723 : ℝ) / 65536) ((3503300008 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((3497539723 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0449.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((3503300008 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0449.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0449

namespace H65K_PlatformHighBatch0450
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0450.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0450.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0450.samples = true
  exact RH65K_0450.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((3503300008 : ℝ) / 65536) ((3509080750 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((3503300008 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0450.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((3509080750 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0450.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0450

namespace H65K_PlatformHighBatch0451
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0451.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0451.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0451.samples = true
  exact RH65K_0451.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((3509080750 : ℝ) / 65536) ((3514850875 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((3509080750 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0451.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((3514850875 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0451.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0451

namespace H65K_PlatformHighBatch0452
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0452.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0452.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0452.samples = true
  exact RH65K_0452.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((3514850875 : ℝ) / 65536) ((3520640636 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((3514850875 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0452.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((3520640636 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0452.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0452

namespace H65K_PlatformHighBatch0453
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0453.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0453.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0453.samples = true
  exact RH65K_0453.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((3520640636 : ℝ) / 65536) ((3526422930 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((3520640636 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0453.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((3526422930 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0453.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0453

namespace H65K_PlatformHighBatch0454
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0454.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0454.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0454.samples = true
  exact RH65K_0454.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((3526422930 : ℝ) / 65536) ((3532159233 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((3526422930 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0454.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((3532159233 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0454.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0454

namespace H65K_PlatformHighBatch0455
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0455.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0455.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0455.samples = true
  exact RH65K_0455.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((3532159233 : ℝ) / 65536) ((3537968177 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((3532159233 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0455.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((3537968177 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0455.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0455

namespace H65K_PlatformHighBatch0456
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0456.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0456.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0456.samples = true
  exact RH65K_0456.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((3537968177 : ℝ) / 65536) ((3543727628 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((3537968177 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0456.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((3543727628 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0456.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0456

namespace H65K_PlatformHighBatch0457
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0457.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0457.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0457.samples = true
  exact RH65K_0457.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((3543727628 : ℝ) / 65536) ((3549489080 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((3543727628 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0457.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((3549489080 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0457.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0457

namespace H65K_PlatformHighBatch0458
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0458.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0458.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0458.samples = true
  exact RH65K_0458.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((3549489080 : ℝ) / 65536) ((3555268240 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((3549489080 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0458.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((3555268240 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0458.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0458

namespace H65K_PlatformHighBatch0459
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0459.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0459.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0459.samples = true
  exact RH65K_0459.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((3555268240 : ℝ) / 65536) ((3561040481 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((3555268240 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0459.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((3561040481 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0459.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0459

namespace H65K_PlatformHighBatch0460
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0460.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0460.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0460.samples = true
  exact RH65K_0460.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((3561040481 : ℝ) / 65536) ((3566820501 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((3561040481 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0460.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((3566820501 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0460.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0460

namespace H65K_PlatformHighBatch0461
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0461.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0461.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0461.samples = true
  exact RH65K_0461.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((3566820501 : ℝ) / 65536) ((3572565357 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((3566820501 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0461.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((3572565357 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0461.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0461

namespace H65K_PlatformHighBatch0462
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0462.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0462.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0462.samples = true
  exact RH65K_0462.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((3572565357 : ℝ) / 65536) ((3578346111 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((3572565357 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0462.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((3578346111 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0462.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0462

namespace H65K_PlatformHighBatch0463
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0463.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0463.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0463.samples = true
  exact RH65K_0463.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((3578346111 : ℝ) / 65536) ((3584117109 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((3578346111 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0463.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((3584117109 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0463.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0463

namespace H65K_PlatformHighBatch0464
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0464.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0464.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0464.samples = true
  exact RH65K_0464.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((3584117109 : ℝ) / 65536) ((3589861263 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((3584117109 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0464.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((3589861263 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0464.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0464

namespace H65K_PlatformHighBatch0465
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0465.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0465.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0465.samples = true
  exact RH65K_0465.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((3589861263 : ℝ) / 65536) ((3595632529 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((3589861263 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0465.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((3595632529 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0465.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0465

namespace H65K_PlatformHighBatch0466
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0466.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0466.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0466.samples = true
  exact RH65K_0466.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((3595632529 : ℝ) / 65536) ((3601416194 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((3595632529 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0466.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((3601416194 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0466.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0466

namespace H65K_PlatformHighBatch0467
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0467.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0467.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0467.samples = true
  exact RH65K_0467.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((3601416194 : ℝ) / 65536) ((3607145871 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((3601416194 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0467.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((3607145871 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0467.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0467

namespace H65K_PlatformHighBatch0468
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0468.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0468.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0468.samples = true
  exact RH65K_0468.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((3607145871 : ℝ) / 65536) ((3612923697 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((3607145871 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0468.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((3612923697 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0468.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0468

namespace H65K_PlatformHighBatch0469
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0469.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0469.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0469.samples = true
  exact RH65K_0469.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((3612923697 : ℝ) / 65536) ((3618663957 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((3612923697 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0469.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((3618663957 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0469.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0469

namespace H65K_PlatformHighBatch0470
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0470.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0470.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0470.samples = true
  exact RH65K_0470.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((3618663957 : ℝ) / 65536) ((3624449955 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((3618663957 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0470.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((3624449955 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0470.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0470

namespace H65K_PlatformHighBatch0471
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0471.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0471.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0471.samples = true
  exact RH65K_0471.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((3624449955 : ℝ) / 65536) ((3630184829 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((3624449955 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0471.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((3630184829 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0471.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0471

namespace H65K_PlatformHighBatch0472
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0472.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0472.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0472.samples = true
  exact RH65K_0472.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((3630184829 : ℝ) / 65536) ((3635963496 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((3630184829 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0472.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((3635963496 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0472.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0472

namespace H65K_PlatformHighBatch0473
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0473.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0473.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0473.samples = true
  exact RH65K_0473.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((3635963496 : ℝ) / 65536) ((3641715289 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((3635963496 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0473.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((3641715289 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0473.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0473

namespace H65K_PlatformHighBatch0474
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0474.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0474.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0474.samples = true
  exact RH65K_0474.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((3641715289 : ℝ) / 65536) ((3647461859 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((3641715289 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0474.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((3647461859 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0474.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0474

namespace H65K_PlatformHighBatch0475
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0475.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0475.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0475.samples = true
  exact RH65K_0475.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((3647461859 : ℝ) / 65536) ((3653190803 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((3647461859 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0475.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((3653190803 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0475.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0475

namespace H65K_PlatformHighBatch0476
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0476.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0476.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0476.samples = true
  exact RH65K_0476.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((3653190803 : ℝ) / 65536) ((3658987651 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((3653190803 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0476.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((3658987651 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0476.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0476

namespace H65K_PlatformHighBatch0477
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0477.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0477.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0477.samples = true
  exact RH65K_0477.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((3658987651 : ℝ) / 65536) ((3664704023 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((3658987651 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0477.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((3664704023 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0477.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0477

namespace H65K_PlatformHighBatch0478
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0478.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0478.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0478.samples = true
  exact RH65K_0478.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((3664704023 : ℝ) / 65536) ((3670470728 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((3664704023 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0478.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((3670470728 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0478.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0478

namespace H65K_PlatformHighBatch0479
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0479.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0479.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0479.samples = true
  exact RH65K_0479.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((3670470728 : ℝ) / 65536) ((3676230740 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((3670470728 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0479.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((3676230740 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0479.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0479

theorem solution : RS5.BandZeros ((3491718488 : ℝ) / 65536) ((3676230740 : ℝ) / 65536) 4064 := by
  have h0 := H65K_PlatformHighBatch0448.zeros
  have h1 := h0.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0449.zeros
  have h2 := h1.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0450.zeros
  have h3 := h2.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0451.zeros
  have h4 := h3.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0452.zeros
  have h5 := h4.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0453.zeros
  have h6 := h5.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0454.zeros
  have h7 := h6.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0455.zeros
  have h8 := h7.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0456.zeros
  have h9 := h8.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0457.zeros
  have h10 := h9.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0458.zeros
  have h11 := h10.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0459.zeros
  have h12 := h11.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0460.zeros
  have h13 := h12.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0461.zeros
  have h14 := h13.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0462.zeros
  have h15 := h14.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0463.zeros
  have h16 := h15.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0464.zeros
  have h17 := h16.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0465.zeros
  have h18 := h17.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0466.zeros
  have h19 := h18.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0467.zeros
  have h20 := h19.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0468.zeros
  have h21 := h20.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0469.zeros
  have h22 := h21.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0470.zeros
  have h23 := h22.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0471.zeros
  have h24 := h23.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0472.zeros
  have h25 := h24.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0473.zeros
  have h26 := h25.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0474.zeros
  have h27 := h26.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0475.zeros
  have h28 := h27.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0476.zeros
  have h29 := h28.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0477.zeros
  have h30 := h29.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0478.zeros
  have h31 := h30.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0479.zeros
  exact h31
