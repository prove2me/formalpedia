-- Prove2me | Definitions.hex_b6.hex_e8.Def_HardyCapsetEvaluationData145rows02V420261021
-- name    : HardyCapsetEvaluationData145rows02V420261021
-- status  : Definition
-- author  : @Somehow
-- created : 2026-10-21T02:54:09.63864+00:00
-- url     : https://prove2.me/theorems/b6e8c4d3-0029-4739-b6e8-dd3de75782cb
-- title:
--   HardyCapsetEvaluationData145rows02V420261021
-- statement:
--   Exact literal projections of the original certificate fields, for kernel-checked evaluation. Each use is linked to the original certificate by reflexivity; no new mathematical hypothesis is introduced.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace HardyCapset20261020.Cert
def er145_128 : Row := { vars := #[102], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_129 : Row := { vars := #[103], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_130 : Row := { vars := #[105], coeff := #[1], bound := 1, weight := 2, edges := #[], triples := #[] }
def er145_131 : Row := { vars := #[113], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_132 : Row := { vars := #[124], coeff := #[1], bound := 1, weight := 2, edges := #[], triples := #[] }
def er145_133 : Row := { vars := #[135], coeff := #[1], bound := 1, weight := 3, edges := #[], triples := #[] }
def er145_134 : Row := { vars := #[137], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_135 : Row := { vars := #[138], coeff := #[1], bound := 1, weight := 1, edges := #[], triples := #[] }
def er145_136 : Row := { vars := #[142], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_137 : Row := { vars := #[143], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_138 : Row := { vars := #[144], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_139 : Row := { vars := #[145], coeff := #[1], bound := 1, weight := 1, edges := #[], triples := #[] }
def er145_140 : Row := { vars := #[146], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_141 : Row := { vars := #[147], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_142 : Row := { vars := #[148], coeff := #[1], bound := 1, weight := 1, edges := #[], triples := #[] }
def er145_143 : Row := { vars := #[149], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_144 : Row := { vars := #[150], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_145 : Row := { vars := #[151], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_146 : Row := { vars := #[152], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_147 : Row := { vars := #[153], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_148 : Row := { vars := #[154], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_149 : Row := { vars := #[156], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_150 : Row := { vars := #[158], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_151 : Row := { vars := #[159], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_152 : Row := { vars := #[162], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_153 : Row := { vars := #[163], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_154 : Row := { vars := #[168], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_155 : Row := { vars := #[169], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_156 : Row := { vars := #[170], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_157 : Row := { vars := #[172], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_158 : Row := { vars := #[174], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_159 : Row := { vars := #[182], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_160 : Row := { vars := #[184], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_161 : Row := { vars := #[185], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_162 : Row := { vars := #[187], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_163 : Row := { vars := #[189], coeff := #[1], bound := 1, weight := 3, edges := #[], triples := #[] }
def er145_164 : Row := { vars := #[191], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_165 : Row := { vars := #[192], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_166 : Row := { vars := #[198], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_167 : Row := { vars := #[201], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_168 : Row := { vars := #[203], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_169 : Row := { vars := #[205], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_170 : Row := { vars := #[206], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_171 : Row := { vars := #[213], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_172 : Row := { vars := #[216], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_173 : Row := { vars := #[217], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_174 : Row := { vars := #[218], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_175 : Row := { vars := #[219], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_176 : Row := { vars := #[224], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_177 : Row := { vars := #[225], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_178 : Row := { vars := #[233], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_179 : Row := { vars := #[234], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_180 : Row := { vars := #[238], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_181 : Row := { vars := #[239], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_182 : Row := { vars := #[240], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_183 : Row := { vars := #[242], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_184 : Row := { vars := #[243], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_185 : Row := { vars := #[244], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_186 : Row := { vars := #[246], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_187 : Row := { vars := #[247], coeff := #[1], bound := 1, weight := 2, edges := #[], triples := #[] }
def er145_188 : Row := { vars := #[248], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_189 : Row := { vars := #[250], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_190 : Row := { vars := #[251], coeff := #[1], bound := 1, weight := 4, edges := #[], triples := #[] }
def er145_191 : Row := { vars := #[253], coeff := #[1], bound := 1, weight := 2, edges := #[], triples := #[] }
end HardyCapset20261020.Cert


