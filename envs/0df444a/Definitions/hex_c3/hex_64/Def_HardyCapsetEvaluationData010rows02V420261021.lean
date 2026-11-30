-- Prove2me | Definitions.hex_c3.hex_64.Def_HardyCapsetEvaluationData010rows02V420261021
-- name    : HardyCapsetEvaluationData010rows02V420261021
-- status  : Definition
-- author  : @Somehow
-- created : 2026-10-21T01:25:45.141208+00:00
-- url     : https://prove2.me/theorems/c364f2d1-03fa-4751-8569-a8affb0e947c
-- title:
--   HardyCapsetEvaluationData010rows02V420261021
-- statement:
--   Exact literal projections of the original certificate fields, for kernel-checked evaluation. Each use is linked to the original certificate by reflexivity; no new mathematical hypothesis is introduced.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace HardyCapset20261020.Cert
def er010_128 : Row := { vars := #[50, 271, 149, 565], coeff := #[1, 1, 1, 1], bound := 1, weight := 383879, edges := #[⟨0, 1, 477⟩, ⟨0, 2, 59⟩, ⟨0, 3, 243⟩, ⟨1, 2, 409⟩, ⟨1, 3, 102⟩, ⟨2, 3, 325⟩], triples := #[] }
def er010_129 : Row := { vars := #[50, 311, 329], coeff := #[1, 1, 1], bound := 1, weight := 281806, edges := #[⟨0, 1, 442⟩, ⟨0, 2, 431⟩, ⟨1, 2, 253⟩], triples := #[] }
def er010_130 : Row := { vars := #[51, 515, 533], coeff := #[1, 1, 1], bound := 1, weight := 163974, edges := #[⟨0, 1, 281⟩, ⟨0, 2, 269⟩, ⟨1, 2, 413⟩], triples := #[] }
def er010_131 : Row := { vars := #[51, 65, 300, 504], coeff := #[1, 1, 1, 1], bound := 1, weight := 355958, edges := #[⟨0, 1, 81⟩, ⟨0, 2, 454⟩, ⟨0, 3, 294⟩, ⟨1, 2, 444⟩, ⟨1, 3, 284⟩, ⟨2, 3, 109⟩], triples := #[] }
def er010_132 : Row := { vars := #[51, 451, 187, 247], coeff := #[1, 1, 1, 1], bound := 1, weight := 480069, edges := #[⟨0, 1, 350⟩, ⟨0, 2, 13⟩, ⟨0, 3, 510⟩, ⟨1, 2, 249⟩, ⟨1, 3, 7⟩, ⟨2, 3, 409⟩], triples := #[] }
def er010_133 : Row := { vars := #[52, 553, 151, 348], coeff := #[1, 1, 1, 1], bound := 1, weight := 616218, edges := #[⟨0, 1, 207⟩, ⟨0, 2, 56⟩, ⟨0, 3, 371⟩, ⟨1, 2, 335⟩, ⟨1, 3, 155⟩, ⟨2, 3, 499⟩], triples := #[] }
def er010_134 : Row := { vars := #[52, 66, 259, 467], coeff := #[1, 1, 1, 1], bound := 1, weight := 306522, edges := #[⟨0, 1, 72⟩, ⟨0, 2, 488⟩, ⟨0, 3, 324⟩, ⟨1, 2, 478⟩, ⟨1, 3, 314⟩, ⟨2, 3, 45⟩], triples := #[] }
def er010_135 : Row := { vars := #[52, 342, 501], coeff := #[1, 1, 1], bound := 1, weight := 77261, edges := #[⟨0, 1, 379⟩, ⟨0, 2, 294⟩, ⟨1, 2, 47⟩], triples := #[] }
def er010_136 : Row := { vars := #[54, 513, 528], coeff := #[1, 1, 1], bound := 1, weight := 222107, edges := #[⟨0, 1, 286⟩, ⟨0, 2, 271⟩, ⟨1, 2, 413⟩], triples := #[] }
def er010_137 : Row := { vars := #[54, 271, 145, 475], coeff := #[1, 1, 1, 1], bound := 1, weight := 39129, edges := #[⟨0, 1, 473⟩, ⟨0, 2, 59⟩, ⟨0, 3, 313⟩, ⟨1, 2, 410⟩, ⟨1, 3, 58⟩, ⟨2, 3, 250⟩], triples := #[] }
def er010_138 : Row := { vars := #[54, 271, 149, 474], coeff := #[1, 1, 1, 1], bound := 1, weight := 217172, edges := #[⟨0, 1, 473⟩, ⟨0, 2, 56⟩, ⟨0, 3, 317⟩, ⟨1, 2, 409⟩, ⟨1, 3, 61⟩, ⟨2, 3, 250⟩], triples := #[] }
def er010_139 : Row := { vars := #[54, 298, 525], coeff := #[1, 1, 1], bound := 1, weight := 251348, edges := #[⟨0, 1, 456⟩, ⟨0, 2, 268⟩, ⟨1, 2, 84⟩], triples := #[] }
def er010_140 : Row := { vars := #[54, 60, 544, 340], coeff := #[1, 1, 1, 1], bound := 1, weight := 172933, edges := #[⟨0, 1, 80⟩, ⟨0, 2, 218⟩, ⟨0, 3, 378⟩, ⟨1, 2, 210⟩, ⟨1, 3, 370⟩, ⟨2, 3, 132⟩], triples := #[] }
def er010_141 : Row := { vars := #[54, 64, 263, 463], coeff := #[1, 1, 1, 1], bound := 1, weight := 72343, edges := #[⟨0, 1, 72⟩, ⟨0, 2, 482⟩, ⟨0, 3, 326⟩, ⟨1, 2, 476⟩, ⟨1, 3, 320⟩, ⟨2, 3, 45⟩], triples := #[] }
def er010_142 : Row := { vars := #[55, 447, 187, 247], coeff := #[1, 1, 1, 1], bound := 1, weight := 49306, edges := #[⟨0, 1, 350⟩, ⟨0, 2, 5⟩, ⟨0, 3, 506⟩, ⟨1, 2, 250⟩, ⟨1, 3, 15⟩, ⟨2, 3, 409⟩], triples := #[] }
def er010_143 : Row := { vars := #[55, 65, 300, 499], coeff := #[1, 1, 1, 1], bound := 1, weight := 132157, edges := #[⟨0, 1, 73⟩, ⟨0, 2, 450⟩, ⟨0, 3, 294⟩, ⟨1, 2, 444⟩, ⟨1, 3, 288⟩, ⟨2, 3, 111⟩], triples := #[] }
def er010_144 : Row := { vars := #[55, 65, 449, 241], coeff := #[1, 1, 1, 1], bound := 1, weight := 114848, edges := #[⟨0, 1, 73⟩, ⟨0, 2, 344⟩, ⟨0, 3, 508⟩, ⟨1, 2, 338⟩, ⟨1, 3, 502⟩, ⟨2, 3, 9⟩], triples := #[] }
def er010_145 : Row := { vars := #[55, 451, 183, 247], coeff := #[1, 1, 1, 1], bound := 1, weight := 412469, edges := #[⟨0, 1, 346⟩, ⟨0, 2, 13⟩, ⟨0, 3, 506⟩, ⟨1, 2, 250⟩, ⟨1, 3, 7⟩, ⟨2, 3, 410⟩], triples := #[] }
def er010_146 : Row := { vars := #[55, 456, 173, 382], coeff := #[1, 1, 1, 1], bound := 1, weight := 291222, edges := #[⟨0, 1, 340⟩, ⟨0, 2, 20⟩, ⟨0, 3, 392⟩, ⟨1, 2, 250⟩, ⟨1, 3, 105⟩, ⟨2, 3, 505⟩], triples := #[] }
def er010_147 : Row := { vars := #[56, 513, 414], coeff := #[1, 1, 1], bound := 1, weight := 100714, edges := #[⟨0, 1, 284⟩, ⟨0, 2, 307⟩, ⟨1, 2, 505⟩], triples := #[] }
def er010_148 : Row := { vars := #[56, 552, 311], coeff := #[1, 1, 1], bound := 1, weight := 318154, edges := #[⟨0, 1, 207⟩, ⟨0, 2, 448⟩, ⟨1, 2, 57⟩], triples := #[] }
def er010_149 : Row := { vars := #[56, 311, 194], coeff := #[1, 1, 1], bound := 1, weight := 240208, edges := #[⟨0, 1, 448⟩, ⟨0, 2, 466⟩, ⟨1, 2, 345⟩], triples := #[] }
def er010_150 : Row := { vars := #[58, 269, 167, 465], coeff := #[1, 1, 1, 1], bound := 1, weight := 471297, edges := #[⟨0, 1, 487⟩, ⟨0, 2, 49⟩, ⟨0, 3, 323⟩, ⟨1, 2, 410⟩, ⟨1, 3, 43⟩, ⟨2, 3, 249⟩], triples := #[] }
def er010_151 : Row := { vars := #[58, 311, 520], coeff := #[1, 1, 1], bound := 1, weight := 52405, edges := #[⟨0, 1, 446⟩, ⟨0, 2, 268⟩, ⟨1, 2, 104⟩], triples := #[] }
def er010_152 : Row := { vars := #[59, 319, 455], coeff := #[1, 1, 1], bound := 1, weight := 462438, edges := #[⟨0, 1, 429⟩, ⟨0, 2, 350⟩, ⟨1, 2, 138⟩], triples := #[] }
def er010_153 : Row := { vars := #[59, 69, 305, 499], coeff := #[1, 1, 1, 1], bound := 1, weight := 356869, edges := #[⟨0, 1, 81⟩, ⟨0, 2, 454⟩, ⟨0, 3, 290⟩, ⟨1, 2, 448⟩, ⟨1, 3, 284⟩, ⟨2, 3, 109⟩], triples := #[] }
def er010_154 : Row := { vars := #[59, 330, 458], coeff := #[1, 1, 1], bound := 1, weight := 174102, edges := #[⟨0, 1, 419⟩, ⟨0, 2, 340⟩, ⟨1, 2, 153⟩], triples := #[] }
def er010_155 : Row := { vars := #[60, 518, 275], coeff := #[1, 1, 1], bound := 1, weight := 258566, edges := #[⟨0, 1, 292⟩, ⟨0, 2, 483⟩, ⟨1, 2, 167⟩], triples := #[] }
def er010_156 : Row := { vars := #[61, 257, 191, 461], coeff := #[1, 1, 1, 1], bound := 1, weight := 387011, edges := #[⟨0, 1, 506⟩, ⟨0, 2, 30⟩, ⟨0, 3, 346⟩, ⟨1, 2, 413⟩, ⟨1, 3, 35⟩, ⟨2, 3, 253⟩], triples := #[] }
def er010_157 : Row := { vars := #[61, 314, 328], coeff := #[1, 1, 1], bound := 1, weight := 612990, edges := #[⟨0, 1, 451⟩, ⟨0, 2, 419⟩, ⟨1, 2, 250⟩], triples := #[] }
def er010_158 : Row := { vars := #[62, 165, 557, 353], coeff := #[1, 1, 1, 1], bound := 1, weight := 379064, edges := #[⟨0, 1, 66⟩, ⟨0, 2, 219⟩, ⟨0, 3, 379⟩, ⟨1, 2, 349⟩, ⟨1, 3, 509⟩, ⟨2, 3, 165⟩], triples := #[] }
def er010_159 : Row := { vars := #[62, 556, 161, 322], coeff := #[1, 1, 1, 1], bound := 1, weight := 35682, edges := #[⟨0, 1, 223⟩, ⟨0, 2, 69⟩, ⟨0, 3, 424⟩, ⟨1, 2, 345⟩, ⟨1, 3, 22⟩, ⟨2, 3, 364⟩], triples := #[] }
def er010_160 : Row := { vars := #[62, 303, 234], coeff := #[1, 1, 1], bound := 1, weight := 548780, edges := #[⟨0, 1, 448⟩, ⟨0, 2, 467⟩, ⟨1, 2, 335⟩], triples := #[] }
def er010_161 : Row := { vars := #[62, 343, 526, 151], coeff := #[1, 1, 1, 1], bound := 1, weight := 36476, edges := #[⟨0, 1, 371⟩, ⟨0, 2, 264⟩, ⟨0, 3, 49⟩, ⟨1, 2, 4⟩, ⟨1, 3, 505⟩, ⟨2, 3, 216⟩], triples := #[] }
def er010_162 : Row := { vars := #[63, 533, 305], coeff := #[1, 1, 1], bound := 1, weight := 52018, edges := #[⟨0, 1, 262⟩, ⟨0, 2, 442⟩, ⟨1, 2, 83⟩], triples := #[] }
def er010_163 : Row := { vars := #[63, 538, 300], coeff := #[1, 1, 1], bound := 1, weight := 90777, edges := #[⟨0, 1, 272⟩, ⟨0, 2, 446⟩, ⟨1, 2, 93⟩], triples := #[] }
def er010_164 : Row := { vars := #[63, 551, 329], coeff := #[1, 1, 1], bound := 1, weight := 183041, edges := #[⟨0, 1, 206⟩, ⟨0, 2, 422⟩, ⟨1, 2, 14⟩], triples := #[] }
def er010_165 : Row := { vars := #[63, 556, 185, 352], coeff := #[1, 1, 1, 1], bound := 1, weight := 135347, edges := #[⟨0, 1, 222⟩, ⟨0, 2, 33⟩, ⟨0, 3, 382⟩, ⟨1, 2, 325⟩, ⟨1, 3, 162⟩, ⟨2, 3, 485⟩], triples := #[] }
def er010_166 : Row := { vars := #[63, 557, 189, 306], coeff := #[1, 1, 1, 1], bound := 1, weight := 71431, edges := #[⟨0, 1, 218⟩, ⟨0, 2, 30⟩, ⟨0, 3, 443⟩, ⟨1, 2, 329⟩, ⟨1, 3, 61⟩, ⟨2, 3, 368⟩], triples := #[] }
def er010_167 : Row := { vars := #[63, 305, 57, 509], coeff := #[1, 1, 1, 1], bound := 1, weight := 139488, edges := #[⟨0, 1, 442⟩, ⟨0, 2, 73⟩, ⟨0, 3, 282⟩, ⟨1, 2, 456⟩, ⟨1, 3, 111⟩, ⟨2, 3, 296⟩], triples := #[] }
def er010_168 : Row := { vars := #[63, 53, 449, 245], coeff := #[1, 1, 1, 1], bound := 1, weight := 70606, edges := #[⟨0, 1, 81⟩, ⟨0, 2, 341⟩, ⟨0, 3, 501⟩, ⟨1, 2, 347⟩, ⟨1, 3, 507⟩, ⟨2, 3, 1⟩], triples := #[] }
def er010_169 : Row := { vars := #[63, 334, 504], coeff := #[1, 1, 1], bound := 1, weight := 15760, edges := #[⟨0, 1, 432⟩, ⟨0, 2, 286⟩, ⟨1, 2, 93⟩], triples := #[] }
def er010_170 : Row := { vars := #[64, 264, 145, 468], coeff := #[1, 1, 1, 1], bound := 1, weight := 628262, edges := #[⟨0, 1, 473⟩, ⟨0, 2, 46⟩, ⟨0, 3, 313⟩, ⟨1, 2, 413⟩, ⟨1, 3, 40⟩, ⟨2, 3, 253⟩], triples := #[] }
def er010_171 : Row := { vars := #[64, 264, 149, 464], coeff := #[1, 1, 1, 1], bound := 1, weight := 105486, edges := #[⟨0, 1, 473⟩, ⟨0, 2, 38⟩, ⟨0, 3, 317⟩, ⟨1, 2, 412⟩, ⟨1, 3, 48⟩, ⟨2, 3, 253⟩], triples := #[] }
def er010_172 : Row := { vars := #[64, 538, 501], coeff := #[1, 1, 1], bound := 1, weight := 193912, edges := #[⟨0, 1, 271⟩, ⟨0, 2, 286⟩, ⟨1, 2, 410⟩], triples := #[] }
def er010_173 : Row := { vars := #[65, 446, 173, 382], coeff := #[1, 1, 1, 1], bound := 1, weight := 49434, edges := #[⟨0, 1, 340⟩, ⟨0, 2, 2⟩, ⟨0, 3, 389⟩, ⟨1, 2, 253⟩, ⟨1, 3, 85⟩, ⟨2, 3, 505⟩], triples := #[] }
def er010_174 : Row := { vars := #[65, 460, 187, 255], coeff := #[1, 1, 1, 1], bound := 1, weight := 347606, edges := #[⟨0, 1, 346⟩, ⟨0, 2, 30⟩, ⟨0, 3, 510⟩, ⟨1, 2, 252⟩, ⟨1, 3, 35⟩, ⟨2, 3, 413⟩], triples := #[] }
def er010_175 : Row := { vars := #[66, 517, 351], coeff := #[1, 1, 1], bound := 1, weight := 92002, edges := #[⟨0, 1, 290⟩, ⟨0, 2, 383⟩, ⟨1, 2, 70⟩], triples := #[] }
def er010_176 : Row := { vars := #[66, 438, 502], coeff := #[1, 1, 1], bound := 1, weight := 572843, edges := #[⟨0, 1, 306⟩, ⟨0, 2, 288⟩, ⟨1, 2, 499⟩], triples := #[] }
def er010_177 : Row := { vars := #[68, 275, 159, 479], coeff := #[1, 1, 1, 1], bound := 1, weight := 464847, edges := #[⟨0, 1, 487⟩, ⟨0, 2, 66⟩, ⟨0, 3, 327⟩, ⟨1, 2, 412⟩, ⟨1, 3, 71⟩, ⟨2, 3, 252⟩], triples := #[] }
def er010_178 : Row := { vars := #[68, 275, 167, 477], coeff := #[1, 1, 1, 1], bound := 1, weight := 75917, edges := #[⟨0, 1, 487⟩, ⟨0, 2, 69⟩, ⟨0, 3, 323⟩, ⟨1, 2, 413⟩, ⟨1, 3, 68⟩, ⟨2, 3, 252⟩], triples := #[] }
def er010_179 : Row := { vars := #[69, 446, 177, 250], coeff := #[1, 1, 1, 1], bound := 1, weight := 177353, edges := #[⟨0, 1, 336⟩, ⟨0, 2, 10⟩, ⟨0, 3, 500⟩, ⟨1, 2, 252⟩, ⟨1, 3, 4⟩, ⟨2, 3, 413⟩], triples := #[] }
def er010_180 : Row := { vars := #[69, 446, 177, 387], coeff := #[1, 1, 1, 1], bound := 1, weight := 465779, edges := #[⟨0, 1, 336⟩, ⟨0, 2, 10⟩, ⟨0, 3, 390⟩, ⟨1, 2, 252⟩, ⟨1, 3, 77⟩, ⟨2, 3, 509⟩], triples := #[] }
def er010_181 : Row := { vars := #[70, 512, 339], coeff := #[1, 1, 1], bound := 1, weight := 209887, edges := #[⟨0, 1, 288⟩, ⟨0, 2, 367⟩, ⟨1, 2, 42⟩], triples := #[] }
def er010_182 : Row := { vars := #[70, 551, 147, 347], coeff := #[1, 1, 1, 1], bound := 1, weight := 698844, edges := #[⟨0, 1, 211⟩, ⟨0, 2, 41⟩, ⟨0, 3, 371⟩, ⟨1, 2, 345⟩, ⟨1, 3, 145⟩, ⟨2, 3, 505⟩], triples := #[] }
def er010_183 : Row := { vars := #[70, 551, 155, 339], coeff := #[1, 1, 1, 1], bound := 1, weight := 62197, edges := #[⟨0, 1, 211⟩, ⟨0, 2, 49⟩, ⟨0, 3, 367⟩, ⟨1, 2, 349⟩, ⟨1, 3, 137⟩, ⟨2, 3, 505⟩], triples := #[] }
def er010_184 : Row := { vars := #[72, 553, 30, 349], coeff := #[1, 1, 1, 1], bound := 1, weight := 72852, edges := #[⟨0, 1, 240⟩, ⟨0, 2, 157⟩, ⟨0, 3, 400⟩, ⟨1, 2, 261⟩, ⟨1, 3, 152⟩, ⟨2, 3, 421⟩], triples := #[] }
def er010_185 : Row := { vars := #[72, 305, 509, 94], coeff := #[1, 1, 1, 1], bound := 1, weight := 53277, edges := #[⟨0, 1, 429⟩, ⟨0, 2, 269⟩, ⟨0, 3, 108⟩, ⟨1, 2, 111⟩, ⟨1, 3, 423⟩, ⟨2, 3, 263⟩], triples := #[] }
def er010_186 : Row := { vars := #[72, 453, 209], coeff := #[1, 1, 1], bound := 1, weight := 410054, edges := #[⟨0, 1, 324⟩, ⟨0, 2, 504⟩, ⟨1, 2, 50⟩], triples := #[] }
def er010_187 : Row := { vars := #[72, 90, 449, 245], coeff := #[1, 1, 1, 1], bound := 1, weight := 463819, edges := #[⟨0, 1, 110⟩, ⟨0, 2, 328⟩, ⟨0, 3, 488⟩, ⟨1, 2, 314⟩, ⟨1, 3, 474⟩, ⟨2, 3, 1⟩], triples := #[] }
def er010_188 : Row := { vars := #[73, 130, 272, 476], coeff := #[1, 1, 1, 1], bound := 1, weight := 492574, edges := #[⟨0, 1, 57⟩, ⟨0, 2, 463⟩, ⟨0, 3, 303⟩, ⟨1, 2, 424⟩, ⟨1, 3, 264⟩, ⟨2, 3, 61⟩], triples := #[] }
def er010_189 : Row := { vars := #[73, 285, 489, 95], coeff := #[1, 1, 1, 1], bound := 1, weight := 29198, edges := #[⟨0, 1, 452⟩, ⟨0, 2, 292⟩, ⟨0, 3, 109⟩, ⟨1, 2, 81⟩, ⟨1, 3, 446⟩, ⟨2, 3, 286⟩], triples := #[] }
def er010_190 : Row := { vars := #[73, 226, 489], coeff := #[1, 1, 1], bound := 1, weight := 320108, edges := #[⟨0, 1, 498⟩, ⟨0, 2, 292⟩, ⟨1, 2, 167⟩], triples := #[] }
def er010_191 : Row := { vars := #[74, 453, 249, 92], coeff := #[1, 1, 1, 1], bound := 1, weight := 589947, edges := #[⟨0, 1, 322⟩, ⟨0, 2, 482⟩, ⟨0, 3, 108⟩, ⟨1, 2, 9⟩, ⟨1, 3, 320⟩, ⟨2, 3, 480⟩], triples := #[] }
end HardyCapset20261020.Cert


