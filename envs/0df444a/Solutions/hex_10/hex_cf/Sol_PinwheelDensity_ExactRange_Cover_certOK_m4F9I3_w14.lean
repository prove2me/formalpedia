-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3_w14
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:35:51.64952+00:00
-- url     : https://prove2.me/submissions/c8bd6aef-3fc3-425c-9813-37e481c8e226

import Theorems.hex_ed.hex_15.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I3b_w28
import Theorems.hex_91.hex_66.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I3b_w29
import Theorems.hex_65.hex_85.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I3b_w30
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_5e.hex_21.Def_PinwheelDensity_ExactRange_Cert_m4F9I3_w14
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
    btOK certM4F9I3W14 = true := by
  let tree0 : CertifiedTree := ⟨certM4F9I3bW28, _root_.PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w28⟩
  let tree1 : CertifiedTree := certificateChild false tree0
  let tree2 : CertifiedTree := certificateChild false tree1
  let tree3 : CertifiedTree := certificateChild false tree2
  let tree4 : CertifiedTree := certificateChild true tree3
  let tree5 : CertifiedTree := certificateChild true tree4
  let tree6 : CertifiedTree := certificateChild true tree5
  let tree7 : CertifiedTree := certificateChild true tree2
  let tree8 : CertifiedTree := certificateChild false tree7
  let tree9 : CertifiedTree := certificatePair tree6 tree8
  let tree10 : CertifiedTree := certificateChild true tree7
  let tree11 : CertifiedTree := certificateChild false tree10
  let tree12 : CertifiedTree := certificateChild true tree10
  let tree13 : CertifiedTree := certificateChild false tree12
  let tree14 : CertifiedTree := certificatePair tree11 tree13
  let tree15 : CertifiedTree := certificateChild true tree12
  let tree16 : CertifiedTree := certificateChild true tree1
  let tree17 : CertifiedTree := certificateChild false tree16
  let tree18 : CertifiedTree := certificateChild false tree17
  let tree19 : CertifiedTree := certificateChild false tree18
  let tree20 : CertifiedTree := certificatePair tree15 tree19
  let tree21 : CertifiedTree := certificatePair tree14 tree20
  let tree22 : CertifiedTree := certificatePair tree9 tree21
  let tree23 : CertifiedTree := certificateChild true tree18
  let tree24 : CertifiedTree := certificateChild true tree17
  let tree25 : CertifiedTree := certificateChild false tree24
  let tree26 : CertifiedTree := certificateChild true tree24
  let tree27 : CertifiedTree := certificateChild false tree26
  let tree28 : CertifiedTree := certificatePair tree25 tree27
  let tree29 : CertifiedTree := certificatePair tree23 tree28
  let tree30 : CertifiedTree := certificateChild true tree26
  let tree31 : CertifiedTree := certificateChild true tree16
  let tree32 : CertifiedTree := certificateChild false tree31
  let tree33 : CertifiedTree := certificateChild false tree32
  let tree34 : CertifiedTree := certificatePair tree30 tree33
  let tree35 : CertifiedTree := certificateChild true tree32
  let tree36 : CertifiedTree := certificateChild true tree31
  let tree37 : CertifiedTree := certificateChild false tree36
  let tree38 : CertifiedTree := certificatePair tree35 tree37
  let tree39 : CertifiedTree := certificatePair tree34 tree38
  let tree40 : CertifiedTree := certificatePair tree29 tree39
  let tree41 : CertifiedTree := certificatePair tree22 tree40
  let tree42 : CertifiedTree := certificateChild true tree36
  let tree43 : CertifiedTree := certificateChild false tree42
  let tree44 : CertifiedTree := certificateChild true tree42
  let tree45 : CertifiedTree := certificateChild true tree0
  let tree46 : CertifiedTree := certificateChild false tree45
  let tree47 : CertifiedTree := certificateChild false tree46
  let tree48 : CertifiedTree := certificateChild false tree47
  let tree49 : CertifiedTree := certificateChild false tree48
  let tree50 : CertifiedTree := certificatePair tree44 tree49
  let tree51 : CertifiedTree := certificatePair tree43 tree50
  let tree52 : CertifiedTree := certificateChild true tree48
  let tree53 : CertifiedTree := certificateChild true tree47
  let tree54 : CertifiedTree := certificateChild false tree53
  let tree55 : CertifiedTree := certificatePair tree52 tree54
  let tree56 : CertifiedTree := certificateChild true tree53
  let tree57 : CertifiedTree := certificatePair tree55 tree56
  let tree58 : CertifiedTree := certificatePair tree51 tree57
  let tree59 : CertifiedTree := certificateChild true tree46
  let tree60 : CertifiedTree := certificateChild false tree59
  let tree61 : CertifiedTree := certificateChild false tree60
  let tree62 : CertifiedTree := certificateChild true tree60
  let tree63 : CertifiedTree := certificateChild true tree59
  let tree64 : CertifiedTree := certificateChild false tree63
  let tree65 : CertifiedTree := certificatePair tree62 tree64
  let tree66 : CertifiedTree := certificatePair tree61 tree65
  let tree67 : CertifiedTree := certificateChild true tree63
  let tree68 : CertifiedTree := certificateChild true tree45
  let tree69 : CertifiedTree := certificateChild false tree68
  let tree70 : CertifiedTree := certificateChild false tree69
  let tree71 : CertifiedTree := certificatePair tree67 tree70
  let tree72 : CertifiedTree := certificatePair tree66 tree71
  let tree73 : CertifiedTree := certificatePair tree58 tree72
  let tree74 : CertifiedTree := certificatePair tree41 tree73
  let tree75 : CertifiedTree := certificateChild true tree69
  let tree76 : CertifiedTree := certificateChild true tree68
  let tree77 : CertifiedTree := certificateChild false tree76
  let tree78 : CertifiedTree := certificateChild false tree77
  let tree79 : CertifiedTree := certificateChild true tree77
  let tree80 : CertifiedTree := certificateChild false tree79
  let tree81 : CertifiedTree := certificatePair tree78 tree80
  let tree82 : CertifiedTree := certificateChild true tree79
  let tree83 : CertifiedTree := certificateChild true tree76
  let tree84 : CertifiedTree := certificateChild false tree83
  let tree85 : CertifiedTree := certificatePair tree82 tree84
  let tree86 : CertifiedTree := certificatePair tree81 tree85
  let tree87 : CertifiedTree := certificatePair tree75 tree86
  let tree88 : CertifiedTree := certificateChild true tree83
  let tree89 : CertifiedTree := certificateChild false tree88
  let tree90 : CertifiedTree := certificateChild true tree88
  let tree91 : CertifiedTree := ⟨certM4F9I3bW29, _root_.PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w29⟩
  let tree92 : CertifiedTree := certificateChild false tree91
  let tree93 : CertifiedTree := certificateChild false tree92
  let tree94 : CertifiedTree := certificateChild false tree93
  let tree95 : CertifiedTree := certificateChild false tree94
  let tree96 : CertifiedTree := certificateChild false tree95
  let tree97 : CertifiedTree := certificateChild false tree96
  let tree98 : CertifiedTree := certificatePair tree90 tree97
  let tree99 : CertifiedTree := certificatePair tree89 tree98
  let tree100 : CertifiedTree := certificateChild true tree96
  let tree101 : CertifiedTree := certificateChild true tree95
  let tree102 : CertifiedTree := certificateChild false tree101
  let tree103 : CertifiedTree := certificatePair tree100 tree102
  let tree104 : CertifiedTree := certificateChild true tree101
  let tree105 : CertifiedTree := certificateChild true tree94
  let tree106 : CertifiedTree := certificateChild false tree105
  let tree107 : CertifiedTree := certificateChild false tree106
  let tree108 : CertifiedTree := certificatePair tree104 tree107
  let tree109 : CertifiedTree := certificatePair tree103 tree108
  let tree110 : CertifiedTree := certificatePair tree99 tree109
  let tree111 : CertifiedTree := certificatePair tree87 tree110
  let tree112 : CertifiedTree := certificateChild true tree106
  let tree113 : CertifiedTree := certificateChild true tree105
  let tree114 : CertifiedTree := certificateChild false tree113
  let tree115 : CertifiedTree := certificateChild true tree113
  let tree116 : CertifiedTree := certificateChild false tree115
  let tree117 : CertifiedTree := certificatePair tree114 tree116
  let tree118 : CertifiedTree := certificatePair tree112 tree117
  let tree119 : CertifiedTree := certificateChild true tree115
  let tree120 : CertifiedTree := certificateChild true tree93
  let tree121 : CertifiedTree := certificateChild false tree120
  let tree122 : CertifiedTree := certificateChild false tree121
  let tree123 : CertifiedTree := certificateChild false tree122
  let tree124 : CertifiedTree := certificatePair tree119 tree123
  let tree125 : CertifiedTree := certificateChild true tree122
  let tree126 : CertifiedTree := certificateChild true tree121
  let tree127 : CertifiedTree := certificateChild false tree126
  let tree128 : CertifiedTree := certificatePair tree125 tree127
  let tree129 : CertifiedTree := certificatePair tree124 tree128
  let tree130 : CertifiedTree := certificatePair tree118 tree129
  let tree131 : CertifiedTree := certificateChild true tree126
  let tree132 : CertifiedTree := certificateChild true tree120
  let tree133 : CertifiedTree := certificateChild false tree132
  let tree134 : CertifiedTree := certificateChild false tree133
  let tree135 : CertifiedTree := certificatePair tree131 tree134
  let tree136 : CertifiedTree := certificateChild true tree133
  let tree137 : CertifiedTree := certificateChild true tree132
  let tree138 : CertifiedTree := certificateChild false tree137
  let tree139 : CertifiedTree := certificatePair tree136 tree138
  let tree140 : CertifiedTree := certificatePair tree135 tree139
  let tree141 : CertifiedTree := certificateChild true tree137
  let tree142 : CertifiedTree := certificateChild true tree92
  let tree143 : CertifiedTree := certificateChild false tree142
  let tree144 : CertifiedTree := certificateChild false tree143
  let tree145 : CertifiedTree := certificateChild false tree144
  let tree146 : CertifiedTree := certificatePair tree141 tree145
  let tree147 : CertifiedTree := certificatePair tree140 tree146
  let tree148 : CertifiedTree := certificatePair tree130 tree147
  let tree149 : CertifiedTree := certificatePair tree111 tree148
  let tree150 : CertifiedTree := certificatePair tree74 tree149
  let tree151 : CertifiedTree := certificateChild true tree144
  let tree152 : CertifiedTree := certificateChild false tree151
  let tree153 : CertifiedTree := certificateChild true tree151
  let tree154 : CertifiedTree := certificateChild true tree143
  let tree155 : CertifiedTree := certificateChild false tree154
  let tree156 : CertifiedTree := certificateChild false tree155
  let tree157 : CertifiedTree := certificatePair tree153 tree156
  let tree158 : CertifiedTree := certificatePair tree152 tree157
  let tree159 : CertifiedTree := certificateChild true tree155
  let tree160 : CertifiedTree := certificateChild true tree154
  let tree161 : CertifiedTree := certificateChild false tree160
  let tree162 : CertifiedTree := certificatePair tree159 tree161
  let tree163 : CertifiedTree := certificateChild true tree160
  let tree164 : CertifiedTree := certificatePair tree162 tree163
  let tree165 : CertifiedTree := certificatePair tree158 tree164
  let tree166 : CertifiedTree := certificateChild true tree142
  let tree167 : CertifiedTree := certificateChild false tree166
  let tree168 : CertifiedTree := certificateChild false tree167
  let tree169 : CertifiedTree := certificateChild false tree168
  let tree170 : CertifiedTree := certificateChild true tree168
  let tree171 : CertifiedTree := certificateChild true tree167
  let tree172 : CertifiedTree := certificateChild false tree171
  let tree173 : CertifiedTree := certificatePair tree170 tree172
  let tree174 : CertifiedTree := certificatePair tree169 tree173
  let tree175 : CertifiedTree := certificateChild true tree171
  let tree176 : CertifiedTree := certificateChild true tree166
  let tree177 : CertifiedTree := certificateChild false tree176
  let tree178 : CertifiedTree := certificatePair tree175 tree177
  let tree179 : CertifiedTree := certificatePair tree174 tree178
  let tree180 : CertifiedTree := certificatePair tree165 tree179
  let tree181 : CertifiedTree := certificateChild true tree176
  let tree182 : CertifiedTree := certificateChild true tree91
  let tree183 : CertifiedTree := certificateChild false tree182
  let tree184 : CertifiedTree := certificateChild false tree183
  let tree185 : CertifiedTree := certificateChild false tree184
  let tree186 : CertifiedTree := certificatePair tree181 tree185
  let tree187 : CertifiedTree := certificateChild true tree184
  let tree188 : CertifiedTree := certificateChild false tree187
  let tree189 : CertifiedTree := certificateChild true tree187
  let tree190 : CertifiedTree := certificateChild false tree189
  let tree191 : CertifiedTree := certificateChild true tree189
  let tree192 : CertifiedTree := certificateChild false tree191
  let tree193 : CertifiedTree := certificatePair tree190 tree192
  let tree194 : CertifiedTree := certificatePair tree188 tree193
  let tree195 : CertifiedTree := certificateChild true tree191
  let tree196 : CertifiedTree := certificateChild true tree183
  let tree197 : CertifiedTree := certificateChild false tree196
  let tree198 : CertifiedTree := certificateChild false tree197
  let tree199 : CertifiedTree := certificateChild false tree198
  let tree200 : CertifiedTree := certificatePair tree195 tree199
  let tree201 : CertifiedTree := certificateChild true tree198
  let tree202 : CertifiedTree := certificateChild true tree197
  let tree203 : CertifiedTree := certificateChild false tree202
  let tree204 : CertifiedTree := certificatePair tree201 tree203
  let tree205 : CertifiedTree := certificatePair tree200 tree204
  let tree206 : CertifiedTree := certificatePair tree194 tree205
  let tree207 : CertifiedTree := certificatePair tree186 tree206
  let tree208 : CertifiedTree := certificatePair tree180 tree207
  let tree209 : CertifiedTree := certificateChild true tree202
  let tree210 : CertifiedTree := certificateChild true tree196
  let tree211 : CertifiedTree := certificateChild false tree210
  let tree212 : CertifiedTree := certificatePair tree209 tree211
  let tree213 : CertifiedTree := certificateChild true tree210
  let tree214 : CertifiedTree := certificateChild false tree213
  let tree215 : CertifiedTree := certificateChild true tree213
  let tree216 : CertifiedTree := certificateChild false tree215
  let tree217 : CertifiedTree := certificatePair tree214 tree216
  let tree218 : CertifiedTree := certificateChild true tree215
  let tree219 : CertifiedTree := certificateChild true tree182
  let tree220 : CertifiedTree := certificateChild false tree219
  let tree221 : CertifiedTree := certificateChild false tree220
  let tree222 : CertifiedTree := certificateChild false tree221
  let tree223 : CertifiedTree := certificateChild false tree222
  let tree224 : CertifiedTree := certificatePair tree218 tree223
  let tree225 : CertifiedTree := certificatePair tree217 tree224
  let tree226 : CertifiedTree := certificatePair tree212 tree225
  let tree227 : CertifiedTree := certificateChild true tree222
  let tree228 : CertifiedTree := certificateChild true tree221
  let tree229 : CertifiedTree := certificatePair tree227 tree228
  let tree230 : CertifiedTree := certificateChild true tree220
  let tree231 : CertifiedTree := certificateChild false tree230
  let tree232 : CertifiedTree := certificateChild true tree230
  let tree233 : CertifiedTree := certificateChild false tree232
  let tree234 : CertifiedTree := certificateChild true tree232
  let tree235 : CertifiedTree := certificateChild false tree234
  let tree236 : CertifiedTree := certificatePair tree233 tree235
  let tree237 : CertifiedTree := certificatePair tree231 tree236
  let tree238 : CertifiedTree := certificatePair tree229 tree237
  let tree239 : CertifiedTree := certificatePair tree226 tree238
  let tree240 : CertifiedTree := certificateChild true tree234
  let tree241 : CertifiedTree := certificateChild true tree219
  let tree242 : CertifiedTree := certificateChild false tree241
  let tree243 : CertifiedTree := certificateChild false tree242
  let tree244 : CertifiedTree := certificatePair tree240 tree243
  let tree245 : CertifiedTree := certificateChild true tree242
  let tree246 : CertifiedTree := certificateChild false tree245
  let tree247 : CertifiedTree := certificateChild true tree245
  let tree248 : CertifiedTree := certificateChild false tree247
  let tree249 : CertifiedTree := certificatePair tree246 tree248
  let tree250 : CertifiedTree := certificateChild true tree247
  let tree251 : CertifiedTree := certificateChild true tree241
  let tree252 : CertifiedTree := certificateChild false tree251
  let tree253 : CertifiedTree := certificateChild false tree252
  let tree254 : CertifiedTree := certificatePair tree250 tree253
  let tree255 : CertifiedTree := certificatePair tree249 tree254
  let tree256 : CertifiedTree := certificatePair tree244 tree255
  let tree257 : CertifiedTree := certificateChild true tree252
  let tree258 : CertifiedTree := certificateChild true tree251
  let tree259 : CertifiedTree := certificateChild false tree258
  let tree260 : CertifiedTree := certificatePair tree257 tree259
  let tree261 : CertifiedTree := certificateChild true tree258
  let tree262 : CertifiedTree := certificatePair tree260 tree261
  let tree263 : CertifiedTree := ⟨certM4F9I3bW30, _root_.PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w30⟩
  let tree264 : CertifiedTree := certificateChild false tree263
  let tree265 : CertifiedTree := certificateChild false tree264
  let tree266 : CertifiedTree := certificateChild false tree265
  let tree267 : CertifiedTree := certificateChild false tree266
  let tree268 : CertifiedTree := certificateChild true tree266
  let tree269 : CertifiedTree := certificateChild false tree268
  let tree270 : CertifiedTree := certificateChild true tree268
  let tree271 : CertifiedTree := certificateChild false tree270
  let tree272 : CertifiedTree := certificatePair tree269 tree271
  let tree273 : CertifiedTree := certificatePair tree267 tree272
  let tree274 : CertifiedTree := certificatePair tree262 tree273
  let tree275 : CertifiedTree := certificatePair tree256 tree274
  let tree276 : CertifiedTree := certificatePair tree239 tree275
  let tree277 : CertifiedTree := certificatePair tree208 tree276
  let tree278 : CertifiedTree := certificatePair tree150 tree277
  have htree : certM4F9I3W14 = tree278.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree278.2

end PinwheelDensity.ExactRange.Cover
