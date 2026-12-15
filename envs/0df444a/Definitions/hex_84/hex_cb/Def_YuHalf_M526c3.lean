-- Prove2me | Definitions.hex_84.hex_cb.Def_YuHalf_M526c3
-- name    : YuHalf_M526c3
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-15T20:10:24.550333+00:00
-- url     : https://prove2.me/theorems/84cb9b4a-c479-5ca3-bf2f-dc64ca9343c8

import Definitions.hex_47.hex_25.Def_YuHalf_M418
import Definitions.hex_5f.hex_ae.Def_YuHalf_M419
import Definitions.hex_b9.hex_15.Def_YuHalf_M420
import Definitions.hex_17.hex_d1.Def_YuHalf_M421
import Definitions.hex_f9.hex_93.Def_YuHalf_M422
import Definitions.hex_75.hex_b7.Def_YuHalf_M526a

/- Def_YuHalf_M526c3: one theorem of the M526c bundle (split to fit the platform 300 s compile cap). -/

namespace QStab.Cert.Pair
theorem good_M1c3 : Good (evB3 (cqB 1)) (rootB3 1) := by
  have S := checkTree_sound (param_evB3 (cqB 1))
  exact (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves
    (a := 1) rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M1c3_0000)
    (good_of_halves (a := 0) rfl (S _ _ Data.M1c3_0001) (good_of_halves (a := 1) rfl (S _ _ Data.M1c3_0002) (S
    _ _ Data.M1c3_0003)))) (good_of_halves (a := 0) rfl (S _ _ Data.M1c3_0004) (S _ _ Data.M1c3_0005))) (S _ _
    Data.M1c3_0006)) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M1c3_0007) (good_of_halves (a := 1) rfl (S _ _ Data.M1c3_0008) (S
    _ _ Data.M1c3_0009))) (good_of_halves (a := 1) rfl (S _ _ Data.M1c3_0010) (S _ _ Data.M1c3_0011))) (S _ _
    Data.M1c3_0012)) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S
    _ _ Data.M1c3_0013) (good_of_halves (a := 0) rfl (S _ _ Data.M1c3_0014) (S _ _ Data.M1c3_0015)))
    (good_of_halves (a := 1) rfl (S _ _ Data.M1c3_0016) (S _ _ Data.M1c3_0017))) (S _ _ Data.M1c3_0018))))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (good_of_halves (a
    := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M1c3_0019) (good_of_halves (a := 0) rfl (S _ _
    Data.M1c3_0020) (S _ _ Data.M1c3_0021))) (good_of_halves (a := 0) rfl (S _ _ Data.M1c3_0022) (S _ _
    Data.M1c3_0023))) (S _ _ Data.M1c3_0024)) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M1c3_0025) (S _ _ Data.M1c3_0026)) (good_of_halves (a := 0) rfl
    (S _ _ Data.M1c3_0027) (S _ _ Data.M1c3_0028))) (S _ _ Data.M1c3_0029))) (good_of_halves (a := 0) rfl
    (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M1c3_0030) (S _ _ Data.M1c3_0031)) (S _ _ Data.M1c3_0032)) (S _ _ Data.M1c3_0033)) (good_of_halves (a
    := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M1c3_0034) (S _ _ Data.M1c3_0035)) (S _ _
    Data.M1c3_0036))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl
    (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M1c3_0037) (S _ _ Data.M1c3_0038))
    (S _ _ Data.M1c3_0039)) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M1c3_0040)
    (S _ _ Data.M1c3_0041)) (S _ _ Data.M1c3_0042))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl
    (S _ _ Data.M1c3_0043) (S _ _ Data.M1c3_0044)) (good_of_halves (a := 1) rfl (S _ _ Data.M1c3_0045) (S _ _
    Data.M1c3_0046)))) (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl
    (S _ _ Data.M1c3_0047) (S _ _ Data.M1c3_0048)) (good_of_halves (a := 1) rfl (S _ _ Data.M1c3_0049) (S _ _
    Data.M1c3_0050))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M1c3_0051) (S _ _
    Data.M1c3_0052)) (good_of_halves (a := 1) rfl (S _ _ Data.M1c3_0053) (S _ _ Data.M1c3_0054))))))
end QStab.Cert.Pair


