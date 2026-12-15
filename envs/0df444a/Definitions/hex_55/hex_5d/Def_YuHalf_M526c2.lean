-- Prove2me | Definitions.hex_55.hex_5d.Def_YuHalf_M526c2
-- name    : YuHalf_M526c2
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-15T20:31:00.577701+00:00
-- url     : https://prove2.me/theorems/555d54a3-abbd-5098-9f2b-2b9860dde450

import Definitions.hex_47.hex_25.Def_YuHalf_M418
import Definitions.hex_5f.hex_ae.Def_YuHalf_M419
import Definitions.hex_b9.hex_15.Def_YuHalf_M420
import Definitions.hex_17.hex_d1.Def_YuHalf_M421
import Definitions.hex_f9.hex_93.Def_YuHalf_M422
import Definitions.hex_75.hex_b7.Def_YuHalf_M526a

/- Def_YuHalf_M526c2: one theorem of the M526c bundle (split to fit the platform 300 s compile cap). -/

namespace QStab.Cert.Pair
theorem good_M1c2 : Good (evB2 (cqB 1)) (rootB12 1) := by
  have S := checkTree_sound (param_evB2 (cqB 1))
  exact (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves
    (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M1c2_0000) (S _ _ Data.M1c2_0001)) (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0002) (S _ _
    Data.M1c2_0003))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0004) (S _ _
    Data.M1c2_0005)) (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0006) (S _ _ Data.M1c2_0007))))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M1c2_0008) (S _ _ Data.M1c2_0009)) (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0010) (S _ _
    Data.M1c2_0011))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0012) (S _ _
    Data.M1c2_0013)) (S _ _ Data.M1c2_0014)))) (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0015) (good_of_halves (a := 0) rfl (S _ _ Data.M1c2_0016) (S
    _ _ Data.M1c2_0017))) (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0018) (good_of_halves (a := 0) rfl (S
    _ _ Data.M1c2_0019) (S _ _ Data.M1c2_0020)))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S
    _ _ Data.M1c2_0021) (good_of_halves (a := 0) rfl (S _ _ Data.M1c2_0022) (S _ _ Data.M1c2_0023)))
    (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0024) (good_of_halves (a := 0) rfl (S _ _ Data.M1c2_0025) (S
    _ _ Data.M1c2_0026)))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a :=
    0) rfl (good_of_halves (a := 0) rfl (S _ _ Data.M1c2_0027) (S _ _ Data.M1c2_0028)) (good_of_halves (a :=
    1) rfl (S _ _ Data.M1c2_0029) (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0030) (S _ _
    Data.M1c2_0031)))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0032)
    (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0033) (S _ _ Data.M1c2_0034))) (good_of_halves (a := 1) rfl
    (S _ _ Data.M1c2_0035) (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0036) (S _ _ Data.M1c2_0037)))))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M1c2_0038) (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0039) (good_of_halves (a := 0) rfl (S _ _
    Data.M1c2_0040) (S _ _ Data.M1c2_0041)))) (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0042)
    (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0043) (good_of_halves (a := 0) rfl (S _ _ Data.M1c2_0044) (S
    _ _ Data.M1c2_0045))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0046)
    (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0047) (good_of_halves (a := 0) rfl (S _ _ Data.M1c2_0048) (S
    _ _ Data.M1c2_0049)))) (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0050) (good_of_halves (a := 1) rfl (S
    _ _ Data.M1c2_0051) (good_of_halves (a := 0) rfl (S _ _ Data.M1c2_0052) (S _ _ Data.M1c2_0053))))))))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a
    := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0054) (good_of_halves (a := 0) rfl (S _ _
    Data.M1c2_0055) (S _ _ Data.M1c2_0056))) (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0057)
    (good_of_halves (a := 0) rfl (S _ _ Data.M1c2_0058) (S _ _ Data.M1c2_0059)))) (good_of_halves (a := 0) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0060) (good_of_halves (a := 0) rfl (S _ _ Data.M1c2_0061) (S
    _ _ Data.M1c2_0062))) (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0063) (good_of_halves (a := 1) rfl (S
    _ _ Data.M1c2_0064) (good_of_halves (a := 0) rfl (S _ _ Data.M1c2_0065) (S _ _ Data.M1c2_0066))))))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M1c2_0067) (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0068) (good_of_halves (a := 0) rfl (S _ _
    Data.M1c2_0069) (S _ _ Data.M1c2_0070)))) (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0071)
    (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0072) (good_of_halves (a := 0) rfl (S _ _ Data.M1c2_0073) (S
    _ _ Data.M1c2_0074))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0075)
    (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0076) (good_of_halves (a := 0) rfl (S _ _ Data.M1c2_0077) (S
    _ _ Data.M1c2_0078)))) (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0079) (good_of_halves (a := 1) rfl (S
    _ _ Data.M1c2_0080) (good_of_halves (a := 0) rfl (S _ _ Data.M1c2_0081) (S _ _ Data.M1c2_0082)))))))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a
    := 1) rfl (S _ _ Data.M1c2_0083) (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0084) (good_of_halves (a :=
    0) rfl (S _ _ Data.M1c2_0085) (S _ _ Data.M1c2_0086)))) (good_of_halves (a := 1) rfl (S _ _
    Data.M1c2_0087) (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0088) (good_of_halves (a := 0) rfl (S _ _
    Data.M1c2_0089) (S _ _ Data.M1c2_0090))))) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _
    _ Data.M1c2_0091) (S _ _ Data.M1c2_0092)) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M1c2_0093) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0094) (S _ _
    Data.M1c2_0095)) (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0096) (S _ _ Data.M1c2_0097))))
    (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0098) (good_of_halves (a := 0) rfl (good_of_halves (a := 1)
    rfl (S _ _ Data.M1c2_0099) (S _ _ Data.M1c2_0100)) (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0101) (S
    _ _ Data.M1c2_0102))))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (good_of_halves (a :=
    1) rfl (S _ _ Data.M1c2_0103) (S _ _ Data.M1c2_0104)) (good_of_halves (a := 0) rfl (good_of_halves (a :=
    1) rfl (S _ _ Data.M1c2_0105) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M1c2_0106) (S _ _ Data.M1c2_0107)) (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0108) (S _ _
    Data.M1c2_0109)))) (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0110) (good_of_halves (a := 0) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0111) (good_of_halves (a := 0) rfl (S _ _ Data.M1c2_0112) (S
    _ _ Data.M1c2_0113))) (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0114) (good_of_halves (a := 0) rfl (S
    _ _ Data.M1c2_0115) (S _ _ Data.M1c2_0116))))))) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl
    (S _ _ Data.M1c2_0117) (S _ _ Data.M1c2_0118)) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl
    (S _ _ Data.M1c2_0119) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0120)
    (good_of_halves (a := 0) rfl (S _ _ Data.M1c2_0121) (S _ _ Data.M1c2_0122))) (good_of_halves (a := 1) rfl
    (S _ _ Data.M1c2_0123) (good_of_halves (a := 0) rfl (S _ _ Data.M1c2_0124) (S _ _ Data.M1c2_0125)))))
    (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0126) (S _ _ Data.M1c2_0127))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0128) (good_of_halves (a := 0)
    rfl (S _ _ Data.M1c2_0129) (S _ _ Data.M1c2_0130))) (good_of_halves (a := 1) rfl (S _ _ Data.M1c2_0131)
    (good_of_halves (a := 0) rfl (S _ _ Data.M1c2_0132) (S _ _ Data.M1c2_0133)))))))))))
end QStab.Cert.Pair


