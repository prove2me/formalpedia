-- Prove2me | Definitions.hex_bd.hex_d0.Def_HardyCapsetEvaluationData069rows00V420261021
-- name    : HardyCapsetEvaluationData069rows00V420261021
-- status  : Definition
-- author  : @Somehow
-- created : 2026-10-21T02:43:03.633181+00:00
-- url     : https://prove2.me/theorems/bdd04dc5-02c3-4a33-bb7c-5f93e061d5a1
-- title:
--   HardyCapsetEvaluationData069rows00V420261021
-- statement:
--   Exact literal projections of the original certificate fields, for kernel-checked evaluation. Each use is linked to the original certificate by reflexivity; no new mathematical hypothesis is introduced.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace HardyCapset20261020.Cert
def er069_000 : Row := { vars := #[1, 163], coeff := #[1, 1], bound := 1, weight := 500001, edges := #[⟨0, 1, 384⟩], triples := #[] }
def er069_001 : Row := { vars := #[2, 164], coeff := #[1, 1], bound := 1, weight := 1000000, edges := #[⟨0, 1, 385⟩], triples := #[] }
def er069_002 : Row := { vars := #[4, 177], coeff := #[1, 1], bound := 1, weight := 1000001, edges := #[⟨0, 1, 353⟩], triples := #[] }
def er069_003 : Row := { vars := #[11, 12], coeff := #[1, 1], bound := 1, weight := 170732, edges := #[⟨0, 1, 26⟩], triples := #[] }
def er069_004 : Row := { vars := #[12, 56], coeff := #[1, 1], bound := 1, weight := 719513, edges := #[⟨0, 1, 190⟩], triples := #[] }
def er069_005 : Row := { vars := #[13, 74], coeff := #[1, 1], bound := 1, weight := 603659, edges := #[⟨0, 1, 155⟩], triples := #[] }
def er069_006 : Row := { vars := #[13, 78], coeff := #[1, 1], bound := 1, weight := 286586, edges := #[⟨0, 1, 188⟩], triples := #[] }
def er069_007 : Row := { vars := #[15, 72], coeff := #[1, 1], bound := 1, weight := 1000000, edges := #[⟨0, 1, 155⟩], triples := #[] }
def er069_008 : Row := { vars := #[16, 119], coeff := #[1, 1], bound := 1, weight := 1000001, edges := #[⟨0, 1, 105⟩], triples := #[] }
def er069_009 : Row := { vars := #[18, 125], coeff := #[1, 1], bound := 1, weight := 323171, edges := #[⟨0, 1, 76⟩], triples := #[] }
def er069_010 : Row := { vars := #[19, 116], coeff := #[1, 1], bound := 1, weight := 719513, edges := #[⟨0, 1, 88⟩], triples := #[] }
def er069_011 : Row := { vars := #[19, 233], coeff := #[1, 1], bound := 1, weight := 12196, edges := #[⟨0, 1, 500⟩], triples := #[] }
def er069_012 : Row := { vars := #[19, 285], coeff := #[1, 1], bound := 1, weight := 268293, edges := #[⟨0, 1, 446⟩], triples := #[] }
def er069_013 : Row := { vars := #[20, 230], coeff := #[1, 1], bound := 1, weight := 12196, edges := #[⟨0, 1, 494⟩], triples := #[] }
def er069_014 : Row := { vars := #[20, 441], coeff := #[1, 1], bound := 1, weight := 323171, edges := #[⟨0, 1, 279⟩], triples := #[] }
def er069_015 : Row := { vars := #[21, 236], coeff := #[1, 1], bound := 1, weight := 1000000, edges := #[⟨0, 1, 493⟩], triples := #[] }
def er069_016 : Row := { vars := #[26, 210], coeff := #[1, 1], bound := 1, weight := 500001, edges := #[⟨0, 1, 458⟩], triples := #[] }
def er069_017 : Row := { vars := #[26, 301], coeff := #[1, 1], bound := 1, weight := 500000, edges := #[⟨0, 1, 224⟩], triples := #[] }
def er069_018 : Row := { vars := #[27, 281], coeff := #[1, 1], bound := 1, weight := 274391, edges := #[⟨0, 1, 438⟩], triples := #[] }
def er069_019 : Row := { vars := #[28, 439], coeff := #[1, 1], bound := 1, weight := 500000, edges := #[⟨0, 1, 289⟩], triples := #[] }
def er069_020 : Row := { vars := #[29, 231], coeff := #[1, 1], bound := 1, weight := 554879, edges := #[⟨0, 1, 493⟩], triples := #[] }
def er069_021 : Row := { vars := #[29, 308], coeff := #[1, 1], bound := 1, weight := 335366, edges := #[⟨0, 1, 231⟩], triples := #[] }
def er069_022 : Row := { vars := #[30, 391], coeff := #[1, 1], bound := 1, weight := 225610, edges := #[⟨0, 1, 351⟩], triples := #[] }
def er069_023 : Row := { vars := #[34, 386], coeff := #[1, 1], bound := 1, weight := 603659, edges := #[⟨0, 1, 333⟩], triples := #[] }
def er069_024 : Row := { vars := #[35, 319], coeff := #[1, 1], bound := 1, weight := 274391, edges := #[⟨0, 1, 333⟩], triples := #[] }
def er069_025 : Row := { vars := #[36, 245], coeff := #[1, 1], bound := 1, weight := 109757, edges := #[⟨0, 1, 352⟩], triples := #[] }
def er069_026 : Row := { vars := #[38, 137], coeff := #[1, 1], bound := 1, weight := 603659, edges := #[⟨0, 1, 17⟩], triples := #[] }
def er069_027 : Row := { vars := #[39, 48], coeff := #[1, 1], bound := 1, weight := 1000000, edges := #[⟨0, 1, 105⟩], triples := #[] }
def er069_028 : Row := { vars := #[40, 401], coeff := #[1, 1], bound := 1, weight := 603659, edges := #[⟨0, 1, 192⟩], triples := #[] }
def er069_029 : Row := { vars := #[41, 304], coeff := #[1, 1], bound := 1, weight := 926830, edges := #[⟨0, 1, 304⟩], triples := #[] }
def er069_030 : Row := { vars := #[41, 386], coeff := #[1, 1], bound := 1, weight := 73171, edges := #[⟨0, 1, 266⟩], triples := #[] }
def er069_031 : Row := { vars := #[45, 190], coeff := #[1, 1], bound := 1, weight := 274391, edges := #[⟨0, 1, 413⟩], triples := #[] }
def er069_032 : Row := { vars := #[52, 281], coeff := #[1, 1], bound := 1, weight := 725610, edges := #[⟨0, 1, 386⟩], triples := #[] }
def er069_033 : Row := { vars := #[53, 361], coeff := #[1, 1], bound := 1, weight := 1000000, edges := #[⟨0, 1, 276⟩], triples := #[] }
def er069_034 : Row := { vars := #[53, 401], coeff := #[1, 1], bound := 1, weight := 1, edges := #[⟨0, 1, 212⟩], triples := #[] }
def er069_035 : Row := { vars := #[58, 205], coeff := #[1, 1], bound := 1, weight := 500001, edges := #[⟨0, 1, 440⟩], triples := #[] }
def er069_036 : Row := { vars := #[61, 63], coeff := #[1, 1], bound := 1, weight := 1, edges := #[⟨0, 1, 121⟩], triples := #[] }
def er069_037 : Row := { vars := #[61, 284], coeff := #[1, 1], bound := 1, weight := 274391, edges := #[⟨0, 1, 384⟩], triples := #[] }
def er069_038 : Row := { vars := #[63, 422], coeff := #[1, 1], bound := 1, weight := 1000001, edges := #[⟨0, 1, 225⟩], triples := #[] }
def er069_039 : Row := { vars := #[64, 282], coeff := #[1, 1], bound := 1, weight := 1000000, edges := #[⟨0, 1, 361⟩], triples := #[] }
def er069_040 : Row := { vars := #[69, 362], coeff := #[1, 1], bound := 1, weight := 1000000, edges := #[⟨0, 1, 255⟩], triples := #[] }
def er069_041 : Row := { vars := #[70, 126], coeff := #[1, 1], bound := 1, weight := 500001, edges := #[⟨0, 1, 31⟩], triples := #[] }
def er069_042 : Row := { vars := #[70, 301], coeff := #[1, 1], bound := 1, weight := 500001, edges := #[⟨0, 1, 333⟩], triples := #[] }
def er069_043 : Row := { vars := #[76, 379], coeff := #[1, 1], bound := 1, weight := 890244, edges := #[⟨0, 1, 296⟩], triples := #[] }
def er069_044 : Row := { vars := #[76, 401], coeff := #[1, 1], bound := 1, weight := 109757, edges := #[⟨0, 1, 226⟩], triples := #[] }
def er069_045 : Row := { vars := #[77, 260], coeff := #[1, 1], bound := 1, weight := 274391, edges := #[⟨0, 1, 361⟩], triples := #[] }
def er069_046 : Row := { vars := #[81, 323], coeff := #[1, 1], bound := 1, weight := 213415, edges := #[⟨0, 1, 345⟩], triples := #[] }
def er069_047 : Row := { vars := #[84, 423], coeff := #[1, 1], bound := 1, weight := 109757, edges := #[⟨0, 1, 219⟩], triples := #[] }
def er069_048 : Row := { vars := #[94, 438], coeff := #[1, 1], bound := 1, weight := 1000001, edges := #[⟨0, 1, 320⟩], triples := #[] }
def er069_049 : Row := { vars := #[95, 413], coeff := #[1, 1], bound := 1, weight := 1000000, edges := #[⟨0, 1, 334⟩], triples := #[] }
def er069_050 : Row := { vars := #[104, 423], coeff := #[1, 1], bound := 1, weight := 274391, edges := #[⟨0, 1, 348⟩], triples := #[] }
def er069_051 : Row := { vars := #[106, 113], coeff := #[1, 1], bound := 1, weight := 109757, edges := #[⟨0, 1, 164⟩], triples := #[] }
def er069_052 : Row := { vars := #[106, 414], coeff := #[1, 1], bound := 1, weight := 439025, edges := #[⟨0, 1, 333⟩], triples := #[] }
def er069_053 : Row := { vars := #[106, 434], coeff := #[1, 1], bound := 1, weight := 451220, edges := #[⟨0, 1, 309⟩], triples := #[] }
def er069_054 : Row := { vars := #[116, 150], coeff := #[1, 1], bound := 1, weight := 280488, edges := #[⟨0, 1, 440⟩], triples := #[] }
def er069_055 : Row := { vars := #[122, 315], coeff := #[1, 1], bound := 1, weight := 439025, edges := #[⟨0, 1, 266⟩], triples := #[] }
def er069_056 : Row := { vars := #[122, 414], coeff := #[1, 1], bound := 1, weight := 560976, edges := #[⟨0, 1, 309⟩], triples := #[] }
def er069_057 : Row := { vars := #[123, 150], coeff := #[1, 1], bound := 1, weight := 609757, edges := #[⟨0, 1, 439⟩], triples := #[] }
def er069_058 : Row := { vars := #[126, 312], coeff := #[1, 1], bound := 1, weight := 1, edges := #[⟨0, 1, 294⟩], triples := #[] }
def er069_059 : Row := { vars := #[127, 364], coeff := #[1, 1], bound := 1, weight := 213415, edges := #[⟨0, 1, 225⟩], triples := #[] }
def er069_060 : Row := { vars := #[129, 396], coeff := #[1, 1], bound := 1, weight := 890244, edges := #[⟨0, 1, 328⟩], triples := #[] }
def er069_061 : Row := { vars := #[129, 431], coeff := #[1, 1], bound := 1, weight := 109757, edges := #[⟨0, 1, 351⟩], triples := #[] }
def er069_062 : Row := { vars := #[130, 217], coeff := #[1, 1], bound := 1, weight := 603659, edges := #[⟨0, 1, 357⟩], triples := #[] }
def er069_063 : Row := { vars := #[136, 195], coeff := #[1, 1], bound := 1, weight := 829269, edges := #[⟨0, 1, 387⟩], triples := #[] }
end HardyCapset20261020.Cert


