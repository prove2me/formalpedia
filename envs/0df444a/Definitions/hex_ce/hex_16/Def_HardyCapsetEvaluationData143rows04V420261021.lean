-- Prove2me | Definitions.hex_ce.hex_16.Def_HardyCapsetEvaluationData143rows04V420261021
-- name    : HardyCapsetEvaluationData143rows04V420261021
-- status  : Definition
-- author  : @Somehow
-- created : 2026-10-21T02:49:25.866512+00:00
-- url     : https://prove2.me/theorems/ce163392-5c6c-4aa3-ac6d-1c38ef0d4c24
-- title:
--   HardyCapsetEvaluationData143rows04V420261021
-- statement:
--   Exact literal projections of the original certificate fields, for kernel-checked evaluation. Each use is linked to the original certificate by reflexivity; no new mathematical hypothesis is introduced.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace HardyCapset20261020.Cert
def er143_256 : Row := { vars := #[168], coeff := #[1], bound := 1, weight := 288889, edges := #[], triples := #[] }
def er143_257 : Row := { vars := #[171], coeff := #[1], bound := 1, weight := 400000, edges := #[], triples := #[] }
def er143_258 : Row := { vars := #[252], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er143_259 : Row := { vars := #[265], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er143_260 : Row := { vars := #[268], coeff := #[1], bound := 1, weight := 311112, edges := #[], triples := #[] }
def er143_261 : Row := { vars := #[274], coeff := #[1], bound := 1, weight := 200000, edges := #[], triples := #[] }
def er143_262 : Row := { vars := #[275], coeff := #[1], bound := 1, weight := 266667, edges := #[], triples := #[] }
def er143_263 : Row := { vars := #[280], coeff := #[1], bound := 1, weight := 311112, edges := #[], triples := #[] }
def er143_264 : Row := { vars := #[283], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er143_265 : Row := { vars := #[293], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er143_266 : Row := { vars := #[297], coeff := #[1], bound := 1, weight := 44445, edges := #[], triples := #[] }
def er143_267 : Row := { vars := #[299], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er143_268 : Row := { vars := #[307], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er143_269 : Row := { vars := #[308], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er143_270 : Row := { vars := #[312], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er143_271 : Row := { vars := #[313], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er143_272 : Row := { vars := #[316], coeff := #[1], bound := 1, weight := 688889, edges := #[], triples := #[] }
def er143_273 : Row := { vars := #[323], coeff := #[1], bound := 1, weight := 688889, edges := #[], triples := #[] }
def er143_274 : Row := { vars := #[324], coeff := #[1], bound := 1, weight := 955556, edges := #[], triples := #[] }
def er143_275 : Row := { vars := #[328], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er143_276 : Row := { vars := #[329], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er143_277 : Row := { vars := #[333], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er143_278 : Row := { vars := #[334], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er143_279 : Row := { vars := #[338], coeff := #[1], bound := 1, weight := 177778, edges := #[], triples := #[] }
def er143_280 : Row := { vars := #[340], coeff := #[1], bound := 1, weight := 311112, edges := #[], triples := #[] }
def er143_281 : Row := { vars := #[342], coeff := #[1], bound := 1, weight := 777778, edges := #[], triples := #[] }
def er143_282 : Row := { vars := #[343], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er143_283 : Row := { vars := #[351], coeff := #[1], bound := 1, weight := 666667, edges := #[], triples := #[] }
def er143_284 : Row := { vars := #[355], coeff := #[1], bound := 1, weight := 955556, edges := #[], triples := #[] }
def er143_285 : Row := { vars := #[356], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er143_286 : Row := { vars := #[358], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er143_287 : Row := { vars := #[365], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er143_288 : Row := { vars := #[366], coeff := #[1], bound := 1, weight := 133334, edges := #[], triples := #[] }
def er143_289 : Row := { vars := #[368], coeff := #[1], bound := 1, weight := 377778, edges := #[], triples := #[] }
def er143_290 : Row := { vars := #[369], coeff := #[1], bound := 1, weight := 88889, edges := #[], triples := #[] }
def er143_291 : Row := { vars := #[378], coeff := #[1], bound := 1, weight := 422223, edges := #[], triples := #[] }
def er143_292 : Row := { vars := #[383], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er143_293 : Row := { vars := #[393], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er143_294 : Row := { vars := #[394], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er143_295 : Row := { vars := #[395], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er143_296 : Row := { vars := #[396], coeff := #[1], bound := 1, weight := 800001, edges := #[], triples := #[] }
def er143_297 : Row := { vars := #[397], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er143_298 : Row := { vars := #[401], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er143_299 : Row := { vars := #[403], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er143_300 : Row := { vars := #[411], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er143_301 : Row := { vars := #[412], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er143_302 : Row := { vars := #[416], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er143_303 : Row := { vars := #[417], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er143_304 : Row := { vars := #[432], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er143_305 : Row := { vars := #[433], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er143_306 : Row := { vars := #[437], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er143_307 : Row := { vars := #[438], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
end HardyCapset20261020.Cert


