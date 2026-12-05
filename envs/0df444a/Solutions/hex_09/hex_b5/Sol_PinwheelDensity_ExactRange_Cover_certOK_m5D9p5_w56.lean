-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w56
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:37:29.023316+00:00
-- url     : https://prove2.me/submissions/f18c6a95-4c27-455f-96ad-e0fcb0218895

import Theorems.hex_f0.hex_1d.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w152
import Theorems.hex_5d.hex_a5.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w153
import Theorems.hex_60.hex_b2.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w154
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_00.hex_d1.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w56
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
    btOK certM5D9p5W56 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW152, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w152⟩
  let tree1 : CertifiedTree := certificateChild false tree0
  let tree2 : CertifiedTree := certificateChild false tree1
  let tree3 : CertifiedTree := certificateChild false tree2
  let tree4 : CertifiedTree := certificateChild true tree3
  let tree5 : CertifiedTree := certificateChild false tree4
  let tree6 : CertifiedTree := certificateChild true tree4
  let tree7 : CertifiedTree := certificateChild true tree2
  let tree8 : CertifiedTree := certificateChild false tree7
  let tree9 : CertifiedTree := certificateChild false tree8
  let tree10 : CertifiedTree := certificatePair tree6 tree9
  let tree11 : CertifiedTree := certificatePair tree5 tree10
  let tree12 : CertifiedTree := certificateChild true tree8
  let tree13 : CertifiedTree := certificateChild true tree7
  let tree14 : CertifiedTree := certificateChild false tree13
  let tree15 : CertifiedTree := certificatePair tree12 tree14
  let tree16 : CertifiedTree := certificateChild true tree13
  let tree17 : CertifiedTree := certificateChild true tree1
  let tree18 : CertifiedTree := certificateChild false tree17
  let tree19 : CertifiedTree := certificateChild false tree18
  let tree20 : CertifiedTree := certificateChild false tree19
  let tree21 : CertifiedTree := certificatePair tree16 tree20
  let tree22 : CertifiedTree := certificatePair tree15 tree21
  let tree23 : CertifiedTree := certificatePair tree11 tree22
  let tree24 : CertifiedTree := certificateChild true tree19
  let tree25 : CertifiedTree := certificateChild true tree18
  let tree26 : CertifiedTree := certificatePair tree24 tree25
  let tree27 : CertifiedTree := certificateChild true tree17
  let tree28 : CertifiedTree := certificatePair tree26 tree27
  let tree29 : CertifiedTree := certificatePair tree23 tree28
  let tree30 : CertifiedTree := certificateChild true tree0
  let tree31 : CertifiedTree := certificateChild false tree30
  let tree32 : CertifiedTree := certificateChild false tree31
  let tree33 : CertifiedTree := certificateChild false tree32
  let tree34 : CertifiedTree := certificateChild false tree33
  let tree35 : CertifiedTree := certificateChild true tree33
  let tree36 : CertifiedTree := certificateChild true tree32
  let tree37 : CertifiedTree := certificateChild false tree36
  let tree38 : CertifiedTree := certificatePair tree35 tree37
  let tree39 : CertifiedTree := certificatePair tree34 tree38
  let tree40 : CertifiedTree := certificateChild true tree36
  let tree41 : CertifiedTree := certificateChild true tree31
  let tree42 : CertifiedTree := certificateChild false tree41
  let tree43 : CertifiedTree := certificateChild false tree42
  let tree44 : CertifiedTree := certificatePair tree40 tree43
  let tree45 : CertifiedTree := certificateChild true tree42
  let tree46 : CertifiedTree := certificateChild true tree41
  let tree47 : CertifiedTree := certificateChild false tree46
  let tree48 : CertifiedTree := certificatePair tree45 tree47
  let tree49 : CertifiedTree := certificatePair tree44 tree48
  let tree50 : CertifiedTree := certificatePair tree39 tree49
  let tree51 : CertifiedTree := certificateChild true tree46
  let tree52 : CertifiedTree := certificateChild true tree30
  let tree53 : CertifiedTree := certificateChild false tree52
  let tree54 : CertifiedTree := certificateChild false tree53
  let tree55 : CertifiedTree := certificatePair tree51 tree54
  let tree56 : CertifiedTree := certificateChild true tree53
  let tree57 : CertifiedTree := certificateChild true tree52
  let tree58 : CertifiedTree := certificateChild false tree57
  let tree59 : CertifiedTree := certificatePair tree56 tree58
  let tree60 : CertifiedTree := certificatePair tree55 tree59
  let tree61 : CertifiedTree := certificatePair tree50 tree60
  let tree62 : CertifiedTree := certificatePair tree29 tree61
  let tree63 : CertifiedTree := certificateChild true tree57
  let tree64 : CertifiedTree := ⟨certM5D9p5bW153, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w153⟩
  let tree65 : CertifiedTree := certificateChild false tree64
  let tree66 : CertifiedTree := certificateChild false tree65
  let tree67 : CertifiedTree := certificateChild false tree66
  let tree68 : CertifiedTree := certificateChild false tree67
  let tree69 : CertifiedTree := certificateChild true tree67
  let tree70 : CertifiedTree := certificateChild false tree69
  let tree71 : CertifiedTree := certificateChild true tree69
  let tree72 : CertifiedTree := certificateChild false tree71
  let tree73 : CertifiedTree := certificatePair tree70 tree72
  let tree74 : CertifiedTree := certificatePair tree68 tree73
  let tree75 : CertifiedTree := certificatePair tree63 tree74
  let tree76 : CertifiedTree := certificateChild true tree71
  let tree77 : CertifiedTree := certificateChild true tree66
  let tree78 : CertifiedTree := certificateChild false tree77
  let tree79 : CertifiedTree := certificateChild false tree78
  let tree80 : CertifiedTree := certificateChild true tree78
  let tree81 : CertifiedTree := certificateChild false tree80
  let tree82 : CertifiedTree := certificatePair tree79 tree81
  let tree83 : CertifiedTree := certificatePair tree76 tree82
  let tree84 : CertifiedTree := certificateChild true tree80
  let tree85 : CertifiedTree := certificateChild true tree77
  let tree86 : CertifiedTree := certificateChild false tree85
  let tree87 : CertifiedTree := certificatePair tree84 tree86
  let tree88 : CertifiedTree := certificateChild true tree85
  let tree89 : CertifiedTree := certificatePair tree87 tree88
  let tree90 : CertifiedTree := certificatePair tree83 tree89
  let tree91 : CertifiedTree := certificatePair tree75 tree90
  let tree92 : CertifiedTree := certificateChild true tree65
  let tree93 : CertifiedTree := certificateChild false tree92
  let tree94 : CertifiedTree := certificateChild false tree93
  let tree95 : CertifiedTree := certificateChild false tree94
  let tree96 : CertifiedTree := certificateChild true tree94
  let tree97 : CertifiedTree := certificateChild true tree93
  let tree98 : CertifiedTree := certificateChild false tree97
  let tree99 : CertifiedTree := certificatePair tree96 tree98
  let tree100 : CertifiedTree := certificatePair tree95 tree99
  let tree101 : CertifiedTree := certificateChild true tree97
  let tree102 : CertifiedTree := certificateChild true tree92
  let tree103 : CertifiedTree := certificateChild false tree102
  let tree104 : CertifiedTree := certificateChild false tree103
  let tree105 : CertifiedTree := certificateChild true tree103
  let tree106 : CertifiedTree := certificateChild false tree105
  let tree107 : CertifiedTree := certificatePair tree104 tree106
  let tree108 : CertifiedTree := certificatePair tree101 tree107
  let tree109 : CertifiedTree := certificatePair tree100 tree108
  let tree110 : CertifiedTree := certificateChild true tree105
  let tree111 : CertifiedTree := certificateChild true tree102
  let tree112 : CertifiedTree := certificateChild false tree111
  let tree113 : CertifiedTree := certificateChild true tree111
  let tree114 : CertifiedTree := certificateChild false tree113
  let tree115 : CertifiedTree := certificatePair tree112 tree114
  let tree116 : CertifiedTree := certificatePair tree110 tree115
  let tree117 : CertifiedTree := certificateChild true tree113
  let tree118 : CertifiedTree := certificateChild true tree64
  let tree119 : CertifiedTree := certificateChild false tree118
  let tree120 : CertifiedTree := certificateChild false tree119
  let tree121 : CertifiedTree := certificateChild false tree120
  let tree122 : CertifiedTree := certificateChild false tree121
  let tree123 : CertifiedTree := certificatePair tree117 tree122
  let tree124 : CertifiedTree := certificateChild true tree121
  let tree125 : CertifiedTree := certificateChild true tree120
  let tree126 : CertifiedTree := certificateChild false tree125
  let tree127 : CertifiedTree := certificatePair tree124 tree126
  let tree128 : CertifiedTree := certificatePair tree123 tree127
  let tree129 : CertifiedTree := certificatePair tree116 tree128
  let tree130 : CertifiedTree := certificatePair tree109 tree129
  let tree131 : CertifiedTree := certificatePair tree91 tree130
  let tree132 : CertifiedTree := certificatePair tree62 tree131
  let tree133 : CertifiedTree := certificateChild true tree125
  let tree134 : CertifiedTree := certificateChild false tree133
  let tree135 : CertifiedTree := certificateChild true tree133
  let tree136 : CertifiedTree := certificateChild true tree119
  let tree137 : CertifiedTree := certificateChild false tree136
  let tree138 : CertifiedTree := certificateChild false tree137
  let tree139 : CertifiedTree := certificatePair tree135 tree138
  let tree140 : CertifiedTree := certificatePair tree134 tree139
  let tree141 : CertifiedTree := certificateChild true tree137
  let tree142 : CertifiedTree := certificateChild true tree136
  let tree143 : CertifiedTree := certificateChild false tree142
  let tree144 : CertifiedTree := certificateChild true tree142
  let tree145 : CertifiedTree := certificateChild false tree144
  let tree146 : CertifiedTree := certificatePair tree143 tree145
  let tree147 : CertifiedTree := certificatePair tree141 tree146
  let tree148 : CertifiedTree := certificatePair tree140 tree147
  let tree149 : CertifiedTree := certificateChild true tree144
  let tree150 : CertifiedTree := certificateChild true tree118
  let tree151 : CertifiedTree := certificateChild false tree150
  let tree152 : CertifiedTree := certificateChild false tree151
  let tree153 : CertifiedTree := certificateChild false tree152
  let tree154 : CertifiedTree := certificateChild true tree152
  let tree155 : CertifiedTree := certificateChild false tree154
  let tree156 : CertifiedTree := certificatePair tree153 tree155
  let tree157 : CertifiedTree := certificatePair tree149 tree156
  let tree158 : CertifiedTree := certificateChild true tree154
  let tree159 : CertifiedTree := certificateChild true tree151
  let tree160 : CertifiedTree := certificateChild false tree159
  let tree161 : CertifiedTree := certificatePair tree158 tree160
  let tree162 : CertifiedTree := certificateChild true tree159
  let tree163 : CertifiedTree := certificatePair tree161 tree162
  let tree164 : CertifiedTree := certificatePair tree157 tree163
  let tree165 : CertifiedTree := certificatePair tree148 tree164
  let tree166 : CertifiedTree := certificateChild true tree150
  let tree167 : CertifiedTree := certificateChild false tree166
  let tree168 : CertifiedTree := certificateChild true tree166
  let tree169 : CertifiedTree := certificateChild false tree168
  let tree170 : CertifiedTree := certificateChild true tree168
  let tree171 : CertifiedTree := certificateChild false tree170
  let tree172 : CertifiedTree := certificatePair tree169 tree171
  let tree173 : CertifiedTree := certificateChild true tree170
  let tree174 : CertifiedTree := ⟨certM5D9p5bW154, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w154⟩
  let tree175 : CertifiedTree := certificateChild false tree174
  let tree176 : CertifiedTree := certificateChild false tree175
  let tree177 : CertifiedTree := certificateChild false tree176
  let tree178 : CertifiedTree := certificateChild false tree177
  let tree179 : CertifiedTree := certificateChild false tree178
  let tree180 : CertifiedTree := certificatePair tree173 tree179
  let tree181 : CertifiedTree := certificatePair tree172 tree180
  let tree182 : CertifiedTree := certificatePair tree167 tree181
  let tree183 : CertifiedTree := certificateChild true tree178
  let tree184 : CertifiedTree := certificateChild true tree177
  let tree185 : CertifiedTree := certificatePair tree183 tree184
  let tree186 : CertifiedTree := certificateChild true tree176
  let tree187 : CertifiedTree := certificateChild false tree186
  let tree188 : CertifiedTree := certificateChild true tree186
  let tree189 : CertifiedTree := certificateChild false tree188
  let tree190 : CertifiedTree := certificateChild true tree188
  let tree191 : CertifiedTree := certificateChild false tree190
  let tree192 : CertifiedTree := certificatePair tree189 tree191
  let tree193 : CertifiedTree := certificatePair tree187 tree192
  let tree194 : CertifiedTree := certificatePair tree185 tree193
  let tree195 : CertifiedTree := certificatePair tree182 tree194
  let tree196 : CertifiedTree := certificatePair tree165 tree195
  let tree197 : CertifiedTree := certificateChild true tree190
  let tree198 : CertifiedTree := certificateChild true tree175
  let tree199 : CertifiedTree := certificateChild false tree198
  let tree200 : CertifiedTree := certificateChild false tree199
  let tree201 : CertifiedTree := certificatePair tree197 tree200
  let tree202 : CertifiedTree := certificateChild true tree199
  let tree203 : CertifiedTree := certificateChild false tree202
  let tree204 : CertifiedTree := certificateChild true tree202
  let tree205 : CertifiedTree := certificateChild false tree204
  let tree206 : CertifiedTree := certificatePair tree203 tree205
  let tree207 : CertifiedTree := certificateChild true tree204
  let tree208 : CertifiedTree := certificateChild true tree198
  let tree209 : CertifiedTree := certificateChild false tree208
  let tree210 : CertifiedTree := certificateChild false tree209
  let tree211 : CertifiedTree := certificatePair tree207 tree210
  let tree212 : CertifiedTree := certificatePair tree206 tree211
  let tree213 : CertifiedTree := certificatePair tree201 tree212
  let tree214 : CertifiedTree := certificateChild true tree209
  let tree215 : CertifiedTree := certificateChild true tree208
  let tree216 : CertifiedTree := certificateChild false tree215
  let tree217 : CertifiedTree := certificateChild true tree215
  let tree218 : CertifiedTree := certificateChild false tree217
  let tree219 : CertifiedTree := certificatePair tree216 tree218
  let tree220 : CertifiedTree := certificatePair tree214 tree219
  let tree221 : CertifiedTree := certificateChild true tree217
  let tree222 : CertifiedTree := certificateChild true tree174
  let tree223 : CertifiedTree := certificateChild false tree222
  let tree224 : CertifiedTree := certificateChild false tree223
  let tree225 : CertifiedTree := certificateChild false tree224
  let tree226 : CertifiedTree := certificateChild false tree225
  let tree227 : CertifiedTree := certificatePair tree221 tree226
  let tree228 : CertifiedTree := certificateChild true tree225
  let tree229 : CertifiedTree := certificateChild true tree224
  let tree230 : CertifiedTree := certificateChild false tree229
  let tree231 : CertifiedTree := certificatePair tree228 tree230
  let tree232 : CertifiedTree := certificatePair tree227 tree231
  let tree233 : CertifiedTree := certificatePair tree220 tree232
  let tree234 : CertifiedTree := certificatePair tree213 tree233
  let tree235 : CertifiedTree := certificateChild true tree229
  let tree236 : CertifiedTree := certificateChild false tree235
  let tree237 : CertifiedTree := certificateChild true tree235
  let tree238 : CertifiedTree := certificateChild true tree223
  let tree239 : CertifiedTree := certificateChild false tree238
  let tree240 : CertifiedTree := certificateChild false tree239
  let tree241 : CertifiedTree := certificatePair tree237 tree240
  let tree242 : CertifiedTree := certificatePair tree236 tree241
  let tree243 : CertifiedTree := certificateChild true tree239
  let tree244 : CertifiedTree := certificateChild true tree238
  let tree245 : CertifiedTree := certificateChild false tree244
  let tree246 : CertifiedTree := certificatePair tree243 tree245
  let tree247 : CertifiedTree := certificateChild true tree244
  let tree248 : CertifiedTree := certificatePair tree246 tree247
  let tree249 : CertifiedTree := certificatePair tree242 tree248
  let tree250 : CertifiedTree := certificateChild true tree222
  let tree251 : CertifiedTree := certificateChild false tree250
  let tree252 : CertifiedTree := certificateChild false tree251
  let tree253 : CertifiedTree := certificateChild false tree252
  let tree254 : CertifiedTree := certificateChild true tree252
  let tree255 : CertifiedTree := certificateChild true tree251
  let tree256 : CertifiedTree := certificateChild false tree255
  let tree257 : CertifiedTree := certificatePair tree254 tree256
  let tree258 : CertifiedTree := certificatePair tree253 tree257
  let tree259 : CertifiedTree := certificateChild true tree255
  let tree260 : CertifiedTree := certificateChild true tree250
  let tree261 : CertifiedTree := certificateChild false tree260
  let tree262 : CertifiedTree := certificatePair tree259 tree261
  let tree263 : CertifiedTree := certificatePair tree258 tree262
  let tree264 : CertifiedTree := certificatePair tree249 tree263
  let tree265 : CertifiedTree := certificatePair tree234 tree264
  let tree266 : CertifiedTree := certificatePair tree196 tree265
  let tree267 : CertifiedTree := certificatePair tree132 tree266
  have htree : certM5D9p5W56 = tree267.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree267.2

end PinwheelDensity.ExactRange.Cover
