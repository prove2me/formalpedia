-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3_w16
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:36:15.297483+00:00
-- url     : https://prove2.me/submissions/0e33978f-7a36-4173-b874-53529a56dc36

import Theorems.hex_2d.hex_ad.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I3b_w32
import Theorems.hex_a9.hex_8b.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I3b_w33
import Theorems.hex_4b.hex_3d.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I3b_w34
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_07.hex_dc.Def_PinwheelDensity_ExactRange_Cert_m4F9I3_w16
namespace PinwheelDensity.ExactRange.Cover

private def selectChild (right : Bool) : BT → BT
  | .leaf w b => .leaf w b
  | .node l r => if right then r else l

private theorem child_valid (right : Bool) {t : BT} (h : btOK t = true) :
    btOK (selectChild right t) = true := by
  cases t with
  | leaf w b => exact h
  | node l r =>
    change (btOK l && btOK r) = true at h
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    cases right with
    | false => exact hl
    | true => exact hr

private abbrev CertifiedTree := {t : BT // btOK t = true}

private def certificateChild (right : Bool) (tree : CertifiedTree) : CertifiedTree :=
  ⟨selectChild right tree.1, child_valid right tree.2⟩

private def certificatePair (l r : CertifiedTree) : CertifiedTree :=
  ⟨nd l.1 r.1, Bool.and_eq_true_iff.mpr ⟨l.2, r.2⟩⟩

set_option maxRecDepth 8000 in
theorem _root_.solution :
    btOK certM4F9I3W16 = true := by
  let tree0 : CertifiedTree := ⟨certM4F9I3bW32, _root_.PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w32⟩
  let tree1 : CertifiedTree := certificateChild false tree0
  let tree2 : CertifiedTree := certificateChild false tree1
  let tree3 : CertifiedTree := certificateChild true tree2
  let tree4 : CertifiedTree := certificateChild false tree3
  let tree5 : CertifiedTree := certificateChild true tree3
  let tree6 : CertifiedTree := certificateChild false tree5
  let tree7 : CertifiedTree := certificateChild true tree5
  let tree8 : CertifiedTree := certificateChild false tree7
  let tree9 : CertifiedTree := certificateChild true tree7
  let tree10 : CertifiedTree := certificateChild false tree9
  let tree11 : CertifiedTree := certificatePair tree8 tree10
  let tree12 : CertifiedTree := certificatePair tree6 tree11
  let tree13 : CertifiedTree := certificatePair tree4 tree12
  let tree14 : CertifiedTree := certificateChild true tree9
  let tree15 : CertifiedTree := certificateChild true tree1
  let tree16 : CertifiedTree := certificateChild false tree15
  let tree17 : CertifiedTree := certificateChild false tree16
  let tree18 : CertifiedTree := certificateChild false tree17
  let tree19 : CertifiedTree := certificateChild false tree18
  let tree20 : CertifiedTree := certificatePair tree14 tree19
  let tree21 : CertifiedTree := certificateChild true tree18
  let tree22 : CertifiedTree := certificateChild true tree17
  let tree23 : CertifiedTree := certificateChild false tree22
  let tree24 : CertifiedTree := certificatePair tree21 tree23
  let tree25 : CertifiedTree := certificatePair tree20 tree24
  let tree26 : CertifiedTree := certificateChild true tree22
  let tree27 : CertifiedTree := certificateChild true tree16
  let tree28 : CertifiedTree := certificateChild false tree27
  let tree29 : CertifiedTree := certificateChild false tree28
  let tree30 : CertifiedTree := certificatePair tree26 tree29
  let tree31 : CertifiedTree := certificateChild true tree28
  let tree32 : CertifiedTree := certificateChild true tree27
  let tree33 : CertifiedTree := certificatePair tree31 tree32
  let tree34 : CertifiedTree := certificatePair tree30 tree33
  let tree35 : CertifiedTree := certificatePair tree25 tree34
  let tree36 : CertifiedTree := certificatePair tree13 tree35
  let tree37 : CertifiedTree := certificateChild true tree15
  let tree38 : CertifiedTree := certificateChild false tree37
  let tree39 : CertifiedTree := certificateChild true tree37
  let tree40 : CertifiedTree := certificateChild false tree39
  let tree41 : CertifiedTree := certificateChild true tree39
  let tree42 : CertifiedTree := certificateChild false tree41
  let tree43 : CertifiedTree := certificateChild true tree41
  let tree44 : CertifiedTree := certificateChild false tree43
  let tree45 : CertifiedTree := certificatePair tree42 tree44
  let tree46 : CertifiedTree := certificatePair tree40 tree45
  let tree47 : CertifiedTree := certificatePair tree38 tree46
  let tree48 : CertifiedTree := certificateChild true tree43
  let tree49 : CertifiedTree := certificateChild true tree0
  let tree50 : CertifiedTree := certificateChild false tree49
  let tree51 : CertifiedTree := certificateChild false tree50
  let tree52 : CertifiedTree := certificateChild false tree51
  let tree53 : CertifiedTree := certificateChild false tree52
  let tree54 : CertifiedTree := certificateChild false tree53
  let tree55 : CertifiedTree := certificatePair tree48 tree54
  let tree56 : CertifiedTree := certificateChild true tree53
  let tree57 : CertifiedTree := certificateChild true tree52
  let tree58 : CertifiedTree := certificateChild false tree57
  let tree59 : CertifiedTree := certificatePair tree56 tree58
  let tree60 : CertifiedTree := certificatePair tree55 tree59
  let tree61 : CertifiedTree := certificateChild true tree57
  let tree62 : CertifiedTree := certificateChild true tree51
  let tree63 : CertifiedTree := certificateChild false tree62
  let tree64 : CertifiedTree := certificateChild false tree63
  let tree65 : CertifiedTree := certificatePair tree61 tree64
  let tree66 : CertifiedTree := certificateChild true tree63
  let tree67 : CertifiedTree := certificateChild true tree62
  let tree68 : CertifiedTree := certificatePair tree66 tree67
  let tree69 : CertifiedTree := certificatePair tree65 tree68
  let tree70 : CertifiedTree := certificatePair tree60 tree69
  let tree71 : CertifiedTree := certificatePair tree47 tree70
  let tree72 : CertifiedTree := certificatePair tree36 tree71
  let tree73 : CertifiedTree := certificateChild true tree50
  let tree74 : CertifiedTree := certificateChild false tree73
  let tree75 : CertifiedTree := certificateChild true tree73
  let tree76 : CertifiedTree := certificateChild false tree75
  let tree77 : CertifiedTree := certificateChild true tree75
  let tree78 : CertifiedTree := certificateChild false tree77
  let tree79 : CertifiedTree := certificateChild true tree77
  let tree80 : CertifiedTree := certificateChild false tree79
  let tree81 : CertifiedTree := certificatePair tree78 tree80
  let tree82 : CertifiedTree := certificatePair tree76 tree81
  let tree83 : CertifiedTree := certificatePair tree74 tree82
  let tree84 : CertifiedTree := certificateChild true tree79
  let tree85 : CertifiedTree := certificateChild true tree49
  let tree86 : CertifiedTree := certificateChild false tree85
  let tree87 : CertifiedTree := certificateChild false tree86
  let tree88 : CertifiedTree := certificateChild false tree87
  let tree89 : CertifiedTree := certificateChild false tree88
  let tree90 : CertifiedTree := certificatePair tree84 tree89
  let tree91 : CertifiedTree := certificateChild true tree88
  let tree92 : CertifiedTree := certificateChild true tree87
  let tree93 : CertifiedTree := certificateChild false tree92
  let tree94 : CertifiedTree := certificatePair tree91 tree93
  let tree95 : CertifiedTree := certificatePair tree90 tree94
  let tree96 : CertifiedTree := certificateChild true tree92
  let tree97 : CertifiedTree := certificateChild true tree86
  let tree98 : CertifiedTree := certificateChild false tree97
  let tree99 : CertifiedTree := certificateChild false tree98
  let tree100 : CertifiedTree := certificatePair tree96 tree99
  let tree101 : CertifiedTree := certificateChild true tree98
  let tree102 : CertifiedTree := certificateChild true tree97
  let tree103 : CertifiedTree := certificatePair tree101 tree102
  let tree104 : CertifiedTree := certificatePair tree100 tree103
  let tree105 : CertifiedTree := certificatePair tree95 tree104
  let tree106 : CertifiedTree := certificatePair tree83 tree105
  let tree107 : CertifiedTree := certificateChild true tree85
  let tree108 : CertifiedTree := certificateChild false tree107
  let tree109 : CertifiedTree := certificateChild true tree107
  let tree110 : CertifiedTree := certificateChild false tree109
  let tree111 : CertifiedTree := certificateChild true tree109
  let tree112 : CertifiedTree := certificateChild false tree111
  let tree113 : CertifiedTree := certificateChild true tree111
  let tree114 : CertifiedTree := certificateChild false tree113
  let tree115 : CertifiedTree := certificatePair tree112 tree114
  let tree116 : CertifiedTree := certificatePair tree110 tree115
  let tree117 : CertifiedTree := certificatePair tree108 tree116
  let tree118 : CertifiedTree := certificateChild true tree113
  let tree119 : CertifiedTree := ⟨certM4F9I3bW33, _root_.PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w33⟩
  let tree120 : CertifiedTree := certificateChild false tree119
  let tree121 : CertifiedTree := certificateChild false tree120
  let tree122 : CertifiedTree := certificateChild false tree121
  let tree123 : CertifiedTree := certificateChild false tree122
  let tree124 : CertifiedTree := certificateChild false tree123
  let tree125 : CertifiedTree := certificateChild false tree124
  let tree126 : CertifiedTree := certificatePair tree118 tree125
  let tree127 : CertifiedTree := certificateChild true tree124
  let tree128 : CertifiedTree := certificateChild true tree123
  let tree129 : CertifiedTree := certificateChild false tree128
  let tree130 : CertifiedTree := certificatePair tree127 tree129
  let tree131 : CertifiedTree := certificatePair tree126 tree130
  let tree132 : CertifiedTree := certificateChild true tree128
  let tree133 : CertifiedTree := certificateChild true tree122
  let tree134 : CertifiedTree := certificateChild false tree133
  let tree135 : CertifiedTree := certificateChild false tree134
  let tree136 : CertifiedTree := certificatePair tree132 tree135
  let tree137 : CertifiedTree := certificateChild true tree134
  let tree138 : CertifiedTree := certificateChild true tree133
  let tree139 : CertifiedTree := certificatePair tree137 tree138
  let tree140 : CertifiedTree := certificatePair tree136 tree139
  let tree141 : CertifiedTree := certificatePair tree131 tree140
  let tree142 : CertifiedTree := certificatePair tree117 tree141
  let tree143 : CertifiedTree := certificatePair tree106 tree142
  let tree144 : CertifiedTree := certificatePair tree72 tree143
  let tree145 : CertifiedTree := certificateChild true tree121
  let tree146 : CertifiedTree := certificateChild true tree120
  let tree147 : CertifiedTree := certificateChild false tree146
  let tree148 : CertifiedTree := certificateChild false tree147
  let tree149 : CertifiedTree := certificateChild true tree147
  let tree150 : CertifiedTree := certificateChild false tree149
  let tree151 : CertifiedTree := certificateChild true tree149
  let tree152 : CertifiedTree := certificateChild false tree151
  let tree153 : CertifiedTree := certificateChild true tree151
  let tree154 : CertifiedTree := certificateChild true tree146
  let tree155 : CertifiedTree := certificateChild false tree154
  let tree156 : CertifiedTree := certificateChild false tree155
  let tree157 : CertifiedTree := certificateChild false tree156
  let tree158 : CertifiedTree := certificatePair tree153 tree157
  let tree159 : CertifiedTree := certificatePair tree152 tree158
  let tree160 : CertifiedTree := certificatePair tree150 tree159
  let tree161 : CertifiedTree := certificatePair tree148 tree160
  let tree162 : CertifiedTree := certificatePair tree145 tree161
  let tree163 : CertifiedTree := certificateChild true tree156
  let tree164 : CertifiedTree := certificateChild true tree155
  let tree165 : CertifiedTree := certificateChild false tree164
  let tree166 : CertifiedTree := certificatePair tree163 tree165
  let tree167 : CertifiedTree := certificateChild true tree164
  let tree168 : CertifiedTree := certificateChild true tree154
  let tree169 : CertifiedTree := certificateChild false tree168
  let tree170 : CertifiedTree := certificateChild false tree169
  let tree171 : CertifiedTree := certificatePair tree167 tree170
  let tree172 : CertifiedTree := certificatePair tree166 tree171
  let tree173 : CertifiedTree := certificateChild true tree169
  let tree174 : CertifiedTree := certificateChild true tree168
  let tree175 : CertifiedTree := certificateChild false tree174
  let tree176 : CertifiedTree := certificatePair tree173 tree175
  let tree177 : CertifiedTree := certificateChild true tree174
  let tree178 : CertifiedTree := certificatePair tree176 tree177
  let tree179 : CertifiedTree := certificatePair tree172 tree178
  let tree180 : CertifiedTree := certificateChild true tree119
  let tree181 : CertifiedTree := certificateChild false tree180
  let tree182 : CertifiedTree := certificateChild false tree181
  let tree183 : CertifiedTree := certificateChild false tree182
  let tree184 : CertifiedTree := certificateChild true tree182
  let tree185 : CertifiedTree := certificateChild false tree184
  let tree186 : CertifiedTree := certificateChild true tree184
  let tree187 : CertifiedTree := certificateChild false tree186
  let tree188 : CertifiedTree := certificateChild true tree186
  let tree189 : CertifiedTree := certificateChild true tree181
  let tree190 : CertifiedTree := certificateChild false tree189
  let tree191 : CertifiedTree := certificateChild false tree190
  let tree192 : CertifiedTree := certificateChild false tree191
  let tree193 : CertifiedTree := certificatePair tree188 tree192
  let tree194 : CertifiedTree := certificatePair tree187 tree193
  let tree195 : CertifiedTree := certificatePair tree185 tree194
  let tree196 : CertifiedTree := certificatePair tree183 tree195
  let tree197 : CertifiedTree := certificatePair tree179 tree196
  let tree198 : CertifiedTree := certificatePair tree162 tree197
  let tree199 : CertifiedTree := certificateChild true tree191
  let tree200 : CertifiedTree := certificateChild true tree190
  let tree201 : CertifiedTree := certificateChild false tree200
  let tree202 : CertifiedTree := certificatePair tree199 tree201
  let tree203 : CertifiedTree := certificateChild true tree200
  let tree204 : CertifiedTree := certificateChild true tree189
  let tree205 : CertifiedTree := certificateChild false tree204
  let tree206 : CertifiedTree := certificateChild false tree205
  let tree207 : CertifiedTree := certificatePair tree203 tree206
  let tree208 : CertifiedTree := certificatePair tree202 tree207
  let tree209 : CertifiedTree := certificateChild true tree205
  let tree210 : CertifiedTree := certificateChild true tree204
  let tree211 : CertifiedTree := certificateChild false tree210
  let tree212 : CertifiedTree := certificatePair tree209 tree211
  let tree213 : CertifiedTree := certificateChild true tree210
  let tree214 : CertifiedTree := certificateChild true tree180
  let tree215 : CertifiedTree := certificateChild false tree214
  let tree216 : CertifiedTree := certificateChild false tree215
  let tree217 : CertifiedTree := certificateChild false tree216
  let tree218 : CertifiedTree := certificateChild false tree217
  let tree219 : CertifiedTree := certificatePair tree213 tree218
  let tree220 : CertifiedTree := certificatePair tree212 tree219
  let tree221 : CertifiedTree := certificatePair tree208 tree220
  let tree222 : CertifiedTree := certificateChild true tree217
  let tree223 : CertifiedTree := certificateChild true tree216
  let tree224 : CertifiedTree := certificateChild false tree223
  let tree225 : CertifiedTree := certificatePair tree222 tree224
  let tree226 : CertifiedTree := certificateChild true tree223
  let tree227 : CertifiedTree := certificateChild true tree215
  let tree228 : CertifiedTree := certificateChild false tree227
  let tree229 : CertifiedTree := certificateChild false tree228
  let tree230 : CertifiedTree := certificatePair tree226 tree229
  let tree231 : CertifiedTree := certificatePair tree225 tree230
  let tree232 : CertifiedTree := certificateChild true tree228
  let tree233 : CertifiedTree := certificateChild true tree227
  let tree234 : CertifiedTree := certificateChild false tree233
  let tree235 : CertifiedTree := certificatePair tree232 tree234
  let tree236 : CertifiedTree := certificateChild true tree233
  let tree237 : CertifiedTree := certificateChild true tree214
  let tree238 : CertifiedTree := certificateChild false tree237
  let tree239 : CertifiedTree := certificateChild false tree238
  let tree240 : CertifiedTree := certificatePair tree236 tree239
  let tree241 : CertifiedTree := certificatePair tree235 tree240
  let tree242 : CertifiedTree := certificatePair tree231 tree241
  let tree243 : CertifiedTree := certificatePair tree221 tree242
  let tree244 : CertifiedTree := certificateChild true tree238
  let tree245 : CertifiedTree := certificateChild true tree237
  let tree246 : CertifiedTree := certificateChild false tree245
  let tree247 : CertifiedTree := certificatePair tree244 tree246
  let tree248 : CertifiedTree := certificateChild true tree245
  let tree249 : CertifiedTree := certificateChild false tree248
  let tree250 : CertifiedTree := certificateChild true tree248
  let tree251 : CertifiedTree := certificateChild false tree250
  let tree252 : CertifiedTree := certificatePair tree249 tree251
  let tree253 : CertifiedTree := certificateChild true tree250
  let tree254 : CertifiedTree := ⟨certM4F9I3bW34, _root_.PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w34⟩
  let tree255 : CertifiedTree := certificateChild false tree254
  let tree256 : CertifiedTree := certificateChild false tree255
  let tree257 : CertifiedTree := certificateChild false tree256
  let tree258 : CertifiedTree := certificateChild false tree257
  let tree259 : CertifiedTree := certificateChild false tree258
  let tree260 : CertifiedTree := certificateChild false tree259
  let tree261 : CertifiedTree := certificateChild true tree259
  let tree262 : CertifiedTree := certificateChild false tree261
  let tree263 : CertifiedTree := certificatePair tree260 tree262
  let tree264 : CertifiedTree := certificatePair tree253 tree263
  let tree265 : CertifiedTree := certificatePair tree252 tree264
  let tree266 : CertifiedTree := certificatePair tree247 tree265
  let tree267 : CertifiedTree := certificateChild true tree261
  let tree268 : CertifiedTree := certificateChild true tree258
  let tree269 : CertifiedTree := certificateChild false tree268
  let tree270 : CertifiedTree := certificatePair tree267 tree269
  let tree271 : CertifiedTree := certificateChild true tree268
  let tree272 : CertifiedTree := certificatePair tree270 tree271
  let tree273 : CertifiedTree := certificateChild true tree257
  let tree274 : CertifiedTree := certificateChild false tree273
  let tree275 : CertifiedTree := certificateChild false tree274
  let tree276 : CertifiedTree := certificateChild true tree274
  let tree277 : CertifiedTree := certificateChild false tree276
  let tree278 : CertifiedTree := certificatePair tree275 tree277
  let tree279 : CertifiedTree := certificateChild true tree276
  let tree280 : CertifiedTree := certificateChild true tree273
  let tree281 : CertifiedTree := certificateChild false tree280
  let tree282 : CertifiedTree := certificateChild true tree280
  let tree283 : CertifiedTree := certificateChild false tree282
  let tree284 : CertifiedTree := certificatePair tree281 tree283
  let tree285 : CertifiedTree := certificatePair tree279 tree284
  let tree286 : CertifiedTree := certificatePair tree278 tree285
  let tree287 : CertifiedTree := certificatePair tree272 tree286
  let tree288 : CertifiedTree := certificatePair tree266 tree287
  let tree289 : CertifiedTree := certificatePair tree243 tree288
  let tree290 : CertifiedTree := certificatePair tree198 tree289
  let tree291 : CertifiedTree := certificatePair tree144 tree290
  have htree : certM4F9I3W16 = tree291.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree291.2

end PinwheelDensity.ExactRange.Cover
