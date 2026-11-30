-- Prove2me | Definitions.hex_ed.hex_b3.Def_HardyCapsetEvaluationData184rows04V420261021
-- name    : HardyCapsetEvaluationData184rows04V420261021
-- status  : Definition
-- author  : @Somehow
-- created : 2026-10-21T03:34:47.211994+00:00
-- url     : https://prove2.me/theorems/edb3a8e2-65c0-48d4-840d-af417ee313ce
-- title:
--   HardyCapsetEvaluationData184rows04V420261021
-- statement:
--   Exact literal projections of the original certificate fields, for kernel-checked evaluation. Each use is linked to the original certificate by reflexivity; no new mathematical hypothesis is introduced.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace HardyCapset20261020.Cert
def er184_256 : Row := { vars := #[90], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_257 : Row := { vars := #[93], coeff := #[1], bound := 1, weight := 693878, edges := #[], triples := #[] }
def er184_258 : Row := { vars := #[94], coeff := #[1], bound := 1, weight := 493878, edges := #[], triples := #[] }
def er184_259 : Row := { vars := #[95], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_260 : Row := { vars := #[99], coeff := #[1], bound := 1, weight := 251531, edges := #[], triples := #[] }
def er184_261 : Row := { vars := #[102], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_262 : Row := { vars := #[103], coeff := #[1], bound := 1, weight := 848980, edges := #[], triples := #[] }
def er184_263 : Row := { vars := #[118], coeff := #[1], bound := 1, weight := 322960, edges := #[], triples := #[] }
def er184_264 : Row := { vars := #[163], coeff := #[1], bound := 1, weight := 677552, edges := #[], triples := #[] }
def er184_265 : Row := { vars := #[171], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_266 : Row := { vars := #[172], coeff := #[1], bound := 1, weight := 197449, edges := #[], triples := #[] }
def er184_267 : Row := { vars := #[179], coeff := #[1], bound := 1, weight := 475511, edges := #[], triples := #[] }
def er184_268 : Row := { vars := #[186], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_269 : Row := { vars := #[188], coeff := #[1], bound := 1, weight := 526531, edges := #[], triples := #[] }
def er184_270 : Row := { vars := #[189], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_271 : Row := { vars := #[194], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_272 : Row := { vars := #[195], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_273 : Row := { vars := #[196], coeff := #[1], bound := 1, weight := 529592, edges := #[], triples := #[] }
def er184_274 : Row := { vars := #[215], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_275 : Row := { vars := #[216], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_276 : Row := { vars := #[217], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_277 : Row := { vars := #[218], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_278 : Row := { vars := #[224], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_279 : Row := { vars := #[233], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_280 : Row := { vars := #[234], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_281 : Row := { vars := #[235], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_282 : Row := { vars := #[240], coeff := #[1], bound := 1, weight := 446429, edges := #[], triples := #[] }
def er184_283 : Row := { vars := #[241], coeff := #[1], bound := 1, weight := 942347, edges := #[], triples := #[] }
def er184_284 : Row := { vars := #[242], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_285 : Row := { vars := #[244], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_286 : Row := { vars := #[245], coeff := #[1], bound := 1, weight := 585205, edges := #[], triples := #[] }
def er184_287 : Row := { vars := #[246], coeff := #[1], bound := 1, weight := 639796, edges := #[], triples := #[] }
def er184_288 : Row := { vars := #[254], coeff := #[1], bound := 1, weight := 1000001, edges := #[], triples := #[] }
def er184_289 : Row := { vars := #[255], coeff := #[1], bound := 1, weight := 58674, edges := #[], triples := #[] }
def er184_290 : Row := { vars := #[306], coeff := #[1], bound := 1, weight := 710205, edges := #[], triples := #[] }
def er184_291 : Row := { vars := #[312], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_292 : Row := { vars := #[314], coeff := #[1], bound := 1, weight := 693878, edges := #[], triples := #[] }
def er184_293 : Row := { vars := #[323], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_294 : Row := { vars := #[328], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_295 : Row := { vars := #[329], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_296 : Row := { vars := #[330], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_297 : Row := { vars := #[331], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_298 : Row := { vars := #[337], coeff := #[1], bound := 1, weight := 856633, edges := #[], triples := #[] }
def er184_299 : Row := { vars := #[338], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_300 : Row := { vars := #[339], coeff := #[1], bound := 1, weight := 185715, edges := #[], triples := #[] }
def er184_301 : Row := { vars := #[352], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_302 : Row := { vars := #[357], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_303 : Row := { vars := #[358], coeff := #[1], bound := 1, weight := 526531, edges := #[], triples := #[] }
def er184_304 : Row := { vars := #[359], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_305 : Row := { vars := #[360], coeff := #[1], bound := 1, weight := 316327, edges := #[], triples := #[] }
def er184_306 : Row := { vars := #[366], coeff := #[1], bound := 1, weight := 506123, edges := #[], triples := #[] }
def er184_307 : Row := { vars := #[367], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_308 : Row := { vars := #[369], coeff := #[1], bound := 1, weight := 763266, edges := #[], triples := #[] }
def er184_309 : Row := { vars := #[374], coeff := #[1], bound := 1, weight := 36225, edges := #[], triples := #[] }
def er184_310 : Row := { vars := #[375], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_311 : Row := { vars := #[376], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_312 : Row := { vars := #[383], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_313 : Row := { vars := #[384], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
def er184_314 : Row := { vars := #[385], coeff := #[1], bound := 1, weight := 1000000, edges := #[], triples := #[] }
end HardyCapset20261020.Cert


