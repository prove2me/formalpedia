-- Prove2me | Definitions.hex_db.hex_e4.Def_HardyCapsetEvaluationData028rows03V420261021
-- name    : HardyCapsetEvaluationData028rows03V420261021
-- status  : Definition
-- author  : @Somehow
-- created : 2026-10-21T02:22:48.144979+00:00
-- url     : https://prove2.me/theorems/dbe4cd81-4c2e-42c6-bc63-a96414910006
-- title:
--   HardyCapsetEvaluationData028rows03V420261021
-- statement:
--   Exact literal projections of the original certificate fields, for kernel-checked evaluation. Each use is linked to the original certificate by reflexivity; no new mathematical hypothesis is introduced.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace HardyCapset20261020.Cert
def er028_192 : Row := { vars := #[118, 128, 139, 159], coeff := #[1, 1, 1, 1], bound := 1, weight := 754927, edges := #[⟨0, 1, 128⟩, ⟨0, 2, 15⟩, ⟨0, 3, 25⟩, ⟨1, 2, 32⟩, ⟨1, 3, 4⟩, ⟨2, 3, 150⟩], triples := #[] }
def er028_193 : Row := { vars := #[120, 519, 380, 547], coeff := #[1, 1, 1, 1], bound := 1, weight := 624435, edges := #[⟨0, 1, 199⟩, ⟨0, 2, 402⟩, ⟨0, 3, 203⟩, ⟨1, 2, 167⟩, ⟨1, 3, 476⟩, ⟨2, 3, 144⟩], triples := #[] }
def er028_194 : Row := { vars := #[120, 589, 356], coeff := #[1, 1, 1], bound := 1, weight := 284373, edges := #[⟨0, 1, 238⟩, ⟨0, 2, 361⟩, ⟨1, 2, 164⟩], triples := #[] }
def er028_195 : Row := { vars := #[123, 141, 544, 324], coeff := #[1, 1, 1, 1], bound := 1, weight := 151228, edges := #[⟨0, 1, 26⟩, ⟨0, 2, 199⟩, ⟨0, 3, 375⟩, ⟨1, 2, 334⟩, ⟨1, 3, 492⟩, ⟨2, 3, 174⟩], triples := #[] }
def er028_196 : Row := { vars := #[126, 333, 558, 158], coeff := #[1, 1, 1, 1], bound := 1, weight := 50912, edges := #[⟨0, 1, 375⟩, ⟨0, 2, 243⟩, ⟨0, 3, 11⟩, ⟨1, 2, 139⟩, ⟨1, 3, 498⟩, ⟨2, 3, 312⟩], triples := #[] }
def er028_197 : Row := { vars := #[133, 554, 381], coeff := #[1, 1, 1], bound := 1, weight := 180215, edges := #[⟨0, 1, 216⟩, ⟨0, 2, 397⟩, ⟨1, 2, 134⟩], triples := #[] }
def er028_198 : Row := { vars := #[134, 136, 162, 142], coeff := #[1, 1, 1, 1], bound := 1, weight := 569597, edges := #[⟨0, 1, 128⟩, ⟨0, 2, 35⟩, ⟨0, 3, 25⟩, ⟨1, 2, 32⟩, ⟨1, 3, 22⟩, ⟨2, 3, 150⟩], triples := #[] }
def er028_199 : Row := { vars := #[134, 392, 347], coeff := #[1, 1, 1], bound := 1, weight := 318067, edges := #[⟨0, 1, 396⟩, ⟨0, 2, 359⟩, ⟨1, 2, 304⟩], triples := #[] }
def er028_200 : Row := { vars := #[135, 467, 346], coeff := #[1, 1, 1], bound := 1, weight := 343460, edges := #[⟨0, 1, 251⟩, ⟨0, 2, 357⟩, ⟨1, 2, 10⟩], triples := #[] }
def er028_201 : Row := { vars := #[135, 347, 350, 455], coeff := #[1, 1, 1, 1], bound := 1, weight := 333459, edges := #[⟨0, 1, 356⟩, ⟨0, 2, 352⟩, ⟨0, 3, 253⟩, ⟨1, 2, 320⟩, ⟨1, 3, 5⟩, ⟨2, 3, 2⟩], triples := #[] }
def er028_202 : Row := { vars := #[136, 386, 341], coeff := #[1, 1, 1], bound := 1, weight := 16519, edges := #[⟨0, 1, 396⟩, ⟨0, 2, 359⟩, ⟨1, 2, 303⟩], triples := #[] }
def er028_203 : Row := { vars := #[136, 522, 366, 533], coeff := #[1, 1, 1, 1], bound := 1, weight := 413886, edges := #[⟨0, 1, 203⟩, ⟨0, 2, 399⟩, ⟨0, 3, 199⟩, ⟨1, 2, 144⟩, ⟨1, 3, 482⟩, ⟨2, 3, 167⟩], triples := #[] }
def er028_204 : Row := { vars := #[137, 522, 235, 533], coeff := #[1, 1, 1, 1], bound := 1, weight := 99479, edges := #[⟨0, 1, 200⟩, ⟨0, 2, 409⟩, ⟨0, 3, 196⟩, ⟨1, 2, 10⟩, ⟨1, 3, 482⟩, ⟨2, 3, 33⟩], triples := #[] }
def er028_205 : Row := { vars := #[137, 522, 263, 550], coeff := #[1, 1, 1, 1], bound := 1, weight := 413494, edges := #[⟨0, 1, 200⟩, ⟨0, 2, 412⟩, ⟨0, 3, 212⟩, ⟨1, 2, 23⟩, ⟨1, 3, 476⟩, ⟨2, 3, 33⟩], triples := #[] }
def er028_206 : Row := { vars := #[137, 330, 455, 358], coeff := #[1, 1, 1, 1], bound := 1, weight := 94893, edges := #[⟨0, 1, 360⟩, ⟨0, 2, 252⟩, ⟨0, 3, 372⟩, ⟨1, 2, 23⟩, ⟨1, 3, 316⟩, ⟨2, 3, 33⟩], triples := #[] }
def er028_207 : Row := { vars := #[137, 341, 344, 455], coeff := #[1, 1, 1, 1], bound := 1, weight := 120696, edges := #[⟨0, 1, 356⟩, ⟨0, 2, 352⟩, ⟨0, 3, 252⟩, ⟨1, 2, 316⟩, ⟨1, 3, 13⟩, ⟨2, 3, 10⟩], triples := #[] }
def er028_208 : Row := { vars := #[137, 341, 255], coeff := #[1, 1, 1], bound := 1, weight := 119462, edges := #[⟨0, 1, 356⟩, ⟨0, 2, 406⟩, ⟨1, 2, 229⟩], triples := #[] }
def er028_209 : Row := { vars := #[139, 159, 147, 155], coeff := #[1, 1, 1, 1], bound := 1, weight := 2184, edges := #[⟨0, 1, 150⟩, ⟨0, 2, 137⟩, ⟨0, 3, 165⟩, ⟨1, 2, 152⟩, ⟨1, 3, 142⟩, ⟨2, 3, 159⟩], triples := #[] }
def er028_210 : Row := { vars := #[140, 153, 417, 225], coeff := #[1, 1, 1, 1], bound := 1, weight := 682882, edges := #[⟨0, 1, 159⟩, ⟨0, 2, 267⟩, ⟨0, 3, 427⟩, ⟨1, 2, 258⟩, ⟨1, 3, 418⟩, ⟨2, 3, 55⟩], triples := #[] }
def er028_211 : Row := { vars := #[141, 147, 533, 233], coeff := #[1, 1, 1, 1], bound := 1, weight := 486637, edges := #[⟨0, 1, 135⟩, ⟨0, 2, 348⟩, ⟨0, 3, 361⟩, ⟨1, 2, 343⟩, ⟨1, 3, 367⟩, ⟨2, 3, 50⟩], triples := #[] }
def er028_212 : Row := { vars := #[141, 539, 165, 229], coeff := #[1, 1, 1, 1], bound := 1, weight := 107992, edges := #[⟨0, 1, 344⟩, ⟨0, 2, 156⟩, ⟨0, 3, 353⟩, ⟨1, 2, 333⟩, ⟨1, 3, 67⟩, ⟨2, 3, 371⟩], triples := #[] }
def er028_213 : Row := { vars := #[141, 164, 582, 228], coeff := #[1, 1, 1, 1], bound := 1, weight := 1, edges := #[⟨0, 1, 157⟩, ⟨0, 2, 322⟩, ⟨0, 3, 355⟩, ⟨1, 2, 311⟩, ⟨1, 3, 370⟩, ⟨2, 3, 31⟩], triples := #[] }
def er028_214 : Row := { vars := #[142, 162, 304, 496], coeff := #[1, 1, 1, 1], bound := 1, weight := 248019, edges := #[⟨0, 1, 150⟩, ⟨0, 2, 388⟩, ⟨0, 3, 228⟩, ⟨1, 2, 391⟩, ⟨1, 3, 231⟩, ⟨2, 3, 128⟩], triples := #[] }
def er028_215 : Row := { vars := #[142, 149, 304, 468], coeff := #[1, 1, 1, 1], bound := 1, weight := 91193, edges := #[⟨0, 1, 158⟩, ⟨0, 2, 388⟩, ⟨0, 3, 226⟩, ⟨1, 2, 387⟩, ⟨1, 3, 231⟩, ⟨2, 3, 126⟩], triples := #[] }
def er028_216 : Row := { vars := #[143, 150, 454, 234], coeff := #[1, 1, 1, 1], bound := 1, weight := 798094, edges := #[⟨0, 1, 159⟩, ⟨0, 2, 238⟩, ⟨0, 3, 396⟩, ⟨1, 2, 237⟩, ⟨1, 3, 401⟩, ⟨2, 3, 114⟩], triples := #[] }
def er028_217 : Row := { vars := #[143, 150, 510, 322], coeff := #[1, 1, 1, 1], bound := 1, weight := 189662, edges := #[⟨0, 1, 159⟩, ⟨0, 2, 300⟩, ⟨0, 3, 462⟩, ⟨1, 2, 305⟩, ⟨1, 3, 461⟩, ⟨2, 3, 150⟩], triples := #[] }
def er028_218 : Row := { vars := #[144, 390, 246], coeff := #[1, 1, 1], bound := 1, weight := 139618, edges := #[⟨0, 1, 481⟩, ⟨0, 2, 396⟩, ⟨1, 2, 221⟩], triples := #[] }
def er028_219 : Row := { vars := #[145, 388, 492], coeff := #[1, 1, 1], bound := 1, weight := 215833, edges := #[⟨0, 1, 481⟩, ⟨0, 2, 231⟩, ⟨1, 2, 60⟩], triples := #[] }
def er028_220 : Row := { vars := #[146, 523, 240], coeff := #[1, 1, 1], bound := 1, weight := 165755, edges := #[⟨0, 1, 332⟩, ⟨0, 2, 396⟩, ⟨1, 2, 6⟩], triples := #[] }
def er028_221 : Row := { vars := #[146, 398, 237], coeff := #[1, 1, 1], bound := 1, weight := 440077, edges := #[⟨0, 1, 472⟩, ⟨0, 2, 397⟩, ⟨1, 2, 205⟩], triples := #[] }
def er028_222 : Row := { vars := #[146, 150, 432], coeff := #[1, 1, 1], bound := 1, weight := 12245, edges := #[⟨0, 1, 162⟩, ⟨0, 2, 236⟩, ⟨1, 2, 243⟩], triples := #[] }
def er028_223 : Row := { vars := #[146, 443, 342], coeff := #[1, 1, 1], bound := 1, weight := 332240, edges := #[⟨0, 1, 241⟩, ⟨0, 2, 503⟩, ⟨1, 2, 21⟩], triples := #[] }
def er028_224 : Row := { vars := #[147, 396, 500], coeff := #[1, 1, 1], bound := 1, weight := 51848, edges := #[⟨0, 1, 472⟩, ⟨0, 2, 228⟩, ⟨1, 2, 67⟩], triples := #[] }
def er028_225 : Row := { vars := #[147, 294, 330], coeff := #[1, 1, 1], bound := 1, weight := 428957, edges := #[⟨0, 1, 391⟩, ⟨0, 2, 492⟩, ⟨1, 2, 217⟩], triples := #[] }
def er028_226 : Row := { vars := #[149, 152, 304, 496], coeff := #[1, 1, 1, 1], bound := 1, weight := 412524, edges := #[⟨0, 1, 150⟩, ⟨0, 2, 387⟩, ⟨0, 3, 227⟩, ⟨1, 2, 386⟩, ⟨1, 3, 226⟩, ⟨2, 3, 128⟩], triples := #[] }
def er028_227 : Row := { vars := #[154, 568, 230, 585], coeff := #[1, 1, 1, 1], bound := 1, weight := 137115, edges := #[⟨0, 1, 321⟩, ⟨0, 2, 370⟩, ⟨0, 3, 312⟩, ⟨1, 2, 31⟩, ⟨1, 3, 508⟩, ⟨2, 3, 21⟩], triples := #[] }
def er028_228 : Row := { vars := #[154, 452, 362], coeff := #[1, 1, 1], bound := 1, weight := 22902, edges := #[⟨0, 1, 238⟩, ⟨0, 2, 492⟩, ⟨1, 2, 14⟩], triples := #[] }
def er028_229 : Row := { vars := #[154, 463, 351], coeff := #[1, 1, 1], bound := 1, weight := 57631, edges := #[⟨0, 1, 236⟩, ⟨0, 2, 494⟩, ⟨1, 2, 14⟩], triples := #[] }
def er028_230 : Row := { vars := #[155, 361, 423, 364], coeff := #[1, 1, 1, 1], bound := 1, weight := 913114, edges := #[⟨0, 1, 492⟩, ⟨0, 2, 211⟩, ⟨0, 3, 493⟩, ⟨1, 2, 39⟩, ⟨1, 3, 326⟩, ⟨2, 3, 42⟩], triples := #[] }
def er028_231 : Row := { vars := #[156, 562, 230, 579], coeff := #[1, 1, 1, 1], bound := 1, weight := 217647, edges := #[⟨0, 1, 321⟩, ⟨0, 2, 366⟩, ⟨0, 3, 312⟩, ⟨1, 2, 34⟩, ⟨1, 3, 504⟩, ⟨2, 3, 24⟩], triples := #[] }
def er028_232 : Row := { vars := #[157, 280, 344], coeff := #[1, 1, 1], bound := 1, weight := 590643, edges := #[⟨0, 1, 391⟩, ⟨0, 2, 494⟩, ⟨1, 2, 217⟩], triples := #[] }
def er028_233 : Row := { vars := #[157, 547, 550, 231], coeff := #[1, 1, 1, 1], bound := 1, weight := 375566, edges := #[⟨0, 1, 332⟩, ⟨0, 2, 333⟩, ⟨0, 3, 367⟩, ⟨1, 2, 482⟩, ⟨1, 3, 47⟩, ⟨2, 3, 50⟩], triples := #[] }
def er028_234 : Row := { vars := #[162, 513, 308], coeff := #[1, 1, 1], bound := 1, weight := 123815, edges := #[⟨0, 1, 301⟩, ⟨0, 2, 393⟩, ⟨1, 2, 12⟩], triples := #[] }
def er028_235 : Row := { vars := #[164, 407, 424, 379], coeff := #[1, 1, 1, 1], bound := 1, weight := 368306, edges := #[⟨0, 1, 481⟩, ⟨0, 2, 222⟩, ⟨0, 3, 472⟩, ⟨1, 2, 31⟩, ⟨1, 3, 342⟩, ⟨2, 3, 21⟩], triples := #[] }
def er028_236 : Row := { vars := #[164, 543, 246], coeff := #[1, 1, 1], bound := 1, weight := 2139, edges := #[⟨0, 1, 332⟩, ⟨0, 2, 398⟩, ⟨1, 2, 34⟩], triples := #[] }
def er028_237 : Row := { vars := #[164, 452, 337], coeff := #[1, 1, 1], bound := 1, weight := 462717, edges := #[⟨0, 1, 236⟩, ⟨0, 2, 494⟩, ⟨1, 2, 34⟩], triples := #[] }
def er028_238 : Row := { vars := #[165, 528, 229, 539], coeff := #[1, 1, 1, 1], bound := 1, weight := 892009, edges := #[⟨0, 1, 334⟩, ⟨0, 2, 371⟩, ⟨0, 3, 333⟩, ⟨1, 2, 39⟩, ⟨1, 3, 486⟩, ⟨2, 3, 67⟩], triples := #[] }
def er028_239 : Row := { vars := #[166, 565, 576, 228], coeff := #[1, 1, 1, 1], bound := 1, weight := 641550, edges := #[⟨0, 1, 312⟩, ⟨0, 2, 311⟩, ⟨0, 3, 366⟩, ⟨1, 2, 504⟩, ⟨1, 3, 11⟩, ⟨2, 3, 34⟩], triples := #[] }
def er028_240 : Row := { vars := #[166, 565, 460], coeff := #[1, 1, 1], bound := 1, weight := 4410, edges := #[⟨0, 1, 312⟩, ⟨0, 2, 241⟩, ⟨1, 2, 365⟩], triples := #[] }
def er028_241 : Row := { vars := #[168, 495, 380], coeff := #[1, 1, 1], bound := 1, weight := 35212, edges := #[⟨0, 1, 218⟩, ⟨0, 2, 465⟩, ⟨1, 2, 58⟩], triples := #[] }
def er028_242 : Row := { vars := #[168, 178, 231, 423], coeff := #[1, 1, 1, 1], bound := 1, weight := 86887, edges := #[⟨0, 1, 176⟩, ⟨0, 2, 401⟩, ⟨0, 3, 241⟩, ⟨1, 2, 398⟩, ⟨1, 3, 238⟩, ⟨2, 3, 91⟩], triples := #[] }
def er028_243 : Row := { vars := #[168, 178, 204, 206], coeff := #[1, 1, 1, 1], bound := 1, weight := 186279, edges := #[⟨0, 1, 176⟩, ⟨0, 2, 165⟩, ⟨0, 3, 162⟩, ⟨1, 2, 155⟩, ⟨1, 3, 152⟩, ⟨2, 3, 186⟩], triples := #[] }
def er028_244 : Row := { vars := #[168, 500, 366], coeff := #[1, 1, 1], bound := 1, weight := 87258, edges := #[⟨0, 1, 210⟩, ⟨0, 2, 461⟩, ⟨1, 2, 61⟩], triples := #[] }
def er028_245 : Row := { vars := #[168, 184, 277, 483], coeff := #[1, 1, 1, 1], bound := 1, weight := 169532, edges := #[⟨0, 1, 174⟩, ⟨0, 2, 359⟩, ⟨0, 3, 215⟩, ⟨1, 2, 363⟩, ⟨1, 3, 195⟩, ⟨2, 3, 129⟩], triples := #[] }
def er028_246 : Row := { vars := #[169, 504, 235], coeff := #[1, 1, 1], bound := 1, weight := 219011, edges := #[⟨0, 1, 205⟩, ⟨0, 2, 387⟩, ⟨1, 2, 92⟩], triples := #[] }
def er028_247 : Row := { vars := #[169, 185, 290, 468], coeff := #[1, 1, 1, 1], bound := 1, weight := 234188, edges := #[⟨0, 1, 175⟩, ⟨0, 2, 372⟩, ⟨0, 3, 196⟩, ⟨1, 2, 352⟩, ⟨1, 3, 200⟩, ⟨2, 3, 128⟩], triples := #[] }
def er028_248 : Row := { vars := #[169, 185, 482, 276], coeff := #[1, 1, 1, 1], bound := 1, weight := 300753, edges := #[⟨0, 1, 175⟩, ⟨0, 2, 212⟩, ⟨0, 3, 356⟩, ⟨1, 2, 192⟩, ⟨1, 3, 360⟩, ⟨2, 3, 128⟩], triples := #[] }
def er028_249 : Row := { vars := #[170, 176, 421, 233], coeff := #[1, 1, 1, 1], bound := 1, weight := 513364, edges := #[⟨0, 1, 176⟩, ⟨0, 2, 236⟩, ⟨0, 3, 398⟩, ⟨1, 2, 241⟩, ⟨1, 3, 397⟩, ⟨2, 3, 91⟩], triples := #[] }
def er028_250 : Row := { vars := #[170, 311, 214], coeff := #[1, 1, 1], bound := 1, weight := 12093, edges := #[⟨0, 1, 370⟩, ⟨0, 2, 152⟩, ⟨1, 2, 401⟩], triples := #[] }
def er028_251 : Row := { vars := #[170, 186, 394, 586], coeff := #[1, 1, 1, 1], bound := 1, weight := 140102, edges := #[⟨0, 1, 174⟩, ⟨0, 2, 462⟩, ⟨0, 3, 302⟩, ⟨1, 2, 465⟩, ⟨1, 3, 305⟩, ⟨2, 3, 188⟩], triples := #[] }
def er028_252 : Row := { vars := #[170, 186, 497, 305], coeff := #[1, 1, 1, 1], bound := 1, weight := 130784, edges := #[⟨0, 1, 174⟩, ⟨0, 2, 203⟩, ⟨0, 3, 363⟩, ⟨1, 2, 215⟩, ⟨1, 3, 375⟩, ⟨2, 3, 129⟩], triples := #[] }
def er028_253 : Row := { vars := #[172, 271, 504], coeff := #[1, 1, 1], bound := 1, weight := 291766, edges := #[⟨0, 1, 388⟩, ⟨0, 2, 202⟩, ⟨1, 2, 106⟩], triples := #[] }
def er028_254 : Row := { vars := #[172, 438, 200], coeff := #[1, 1, 1], bound := 1, weight := 513656, edges := #[⟨0, 1, 226⟩, ⟨0, 2, 165⟩, ⟨1, 2, 219⟩], triples := #[] }
def er028_255 : Row := { vars := #[174, 306, 457], coeff := #[1, 1, 1], bound := 1, weight := 941870, edges := #[⟨0, 1, 362⟩, ⟨0, 2, 228⟩, ⟨1, 2, 103⟩], triples := #[] }
end HardyCapset20261020.Cert


