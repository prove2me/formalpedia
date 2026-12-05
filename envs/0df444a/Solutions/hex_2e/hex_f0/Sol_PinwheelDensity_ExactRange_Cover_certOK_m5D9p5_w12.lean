-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w12
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:36:22.448143+00:00
-- url     : https://prove2.me/submissions/8484c7c3-4269-47f0-bb28-98a85296f0ae

import Theorems.hex_da.hex_c4.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w32
import Theorems.hex_ad.hex_1f.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w33
import Theorems.hex_94.hex_f6.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w34
import Theorems.hex_16.hex_46.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w35
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_74.hex_a7.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w12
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
    btOK certM5D9p5W12 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW32, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w32⟩
  let tree1 : CertifiedTree := certificateChild true tree0
  let tree2 : CertifiedTree := certificateChild true tree1
  let tree3 : CertifiedTree := certificateChild false tree2
  let tree4 : CertifiedTree := certificateChild true tree3
  let tree5 : CertifiedTree := certificateChild true tree4
  let tree6 : CertifiedTree := certificateChild true tree2
  let tree7 : CertifiedTree := certificateChild false tree6
  let tree8 : CertifiedTree := certificatePair tree5 tree7
  let tree9 : CertifiedTree := certificateChild true tree6
  let tree10 : CertifiedTree := certificatePair tree8 tree9
  let tree11 : CertifiedTree := ⟨certM5D9p5bW33, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w33⟩
  let tree12 : CertifiedTree := certificateChild false tree11
  let tree13 : CertifiedTree := certificateChild false tree12
  let tree14 : CertifiedTree := certificateChild false tree13
  let tree15 : CertifiedTree := certificateChild false tree14
  let tree16 : CertifiedTree := certificateChild false tree15
  let tree17 : CertifiedTree := certificateChild true tree15
  let tree18 : CertifiedTree := certificateChild true tree14
  let tree19 : CertifiedTree := certificateChild false tree18
  let tree20 : CertifiedTree := certificatePair tree17 tree19
  let tree21 : CertifiedTree := certificatePair tree16 tree20
  let tree22 : CertifiedTree := certificateChild true tree18
  let tree23 : CertifiedTree := certificateChild true tree13
  let tree24 : CertifiedTree := certificateChild false tree23
  let tree25 : CertifiedTree := certificatePair tree22 tree24
  let tree26 : CertifiedTree := certificatePair tree21 tree25
  let tree27 : CertifiedTree := certificatePair tree10 tree26
  let tree28 : CertifiedTree := certificateChild true tree23
  let tree29 : CertifiedTree := certificateChild true tree12
  let tree30 : CertifiedTree := certificateChild false tree29
  let tree31 : CertifiedTree := certificateChild false tree30
  let tree32 : CertifiedTree := certificateChild true tree30
  let tree33 : CertifiedTree := certificateChild false tree32
  let tree34 : CertifiedTree := certificateChild true tree32
  let tree35 : CertifiedTree := certificateChild false tree34
  let tree36 : CertifiedTree := certificatePair tree33 tree35
  let tree37 : CertifiedTree := certificatePair tree31 tree36
  let tree38 : CertifiedTree := certificatePair tree28 tree37
  let tree39 : CertifiedTree := certificateChild true tree34
  let tree40 : CertifiedTree := certificateChild true tree29
  let tree41 : CertifiedTree := certificateChild false tree40
  let tree42 : CertifiedTree := certificatePair tree39 tree41
  let tree43 : CertifiedTree := certificateChild true tree40
  let tree44 : CertifiedTree := certificateChild false tree43
  let tree45 : CertifiedTree := certificateChild true tree43
  let tree46 : CertifiedTree := certificateChild false tree45
  let tree47 : CertifiedTree := certificatePair tree44 tree46
  let tree48 : CertifiedTree := certificateChild true tree45
  let tree49 : CertifiedTree := certificateChild true tree11
  let tree50 : CertifiedTree := certificateChild false tree49
  let tree51 : CertifiedTree := certificateChild false tree50
  let tree52 : CertifiedTree := certificateChild false tree51
  let tree53 : CertifiedTree := certificateChild false tree52
  let tree54 : CertifiedTree := certificatePair tree48 tree53
  let tree55 : CertifiedTree := certificatePair tree47 tree54
  let tree56 : CertifiedTree := certificatePair tree42 tree55
  let tree57 : CertifiedTree := certificatePair tree38 tree56
  let tree58 : CertifiedTree := certificatePair tree27 tree57
  let tree59 : CertifiedTree := certificateChild true tree52
  let tree60 : CertifiedTree := certificateChild true tree51
  let tree61 : CertifiedTree := certificateChild false tree60
  let tree62 : CertifiedTree := certificateChild true tree60
  let tree63 : CertifiedTree := certificateChild false tree62
  let tree64 : CertifiedTree := certificatePair tree61 tree63
  let tree65 : CertifiedTree := certificatePair tree59 tree64
  let tree66 : CertifiedTree := certificateChild true tree62
  let tree67 : CertifiedTree := certificateChild true tree50
  let tree68 : CertifiedTree := certificateChild false tree67
  let tree69 : CertifiedTree := certificateChild false tree68
  let tree70 : CertifiedTree := certificatePair tree66 tree69
  let tree71 : CertifiedTree := certificateChild true tree68
  let tree72 : CertifiedTree := certificateChild true tree67
  let tree73 : CertifiedTree := certificateChild false tree72
  let tree74 : CertifiedTree := certificatePair tree71 tree73
  let tree75 : CertifiedTree := certificatePair tree70 tree74
  let tree76 : CertifiedTree := certificatePair tree65 tree75
  let tree77 : CertifiedTree := certificateChild true tree72
  let tree78 : CertifiedTree := certificateChild false tree77
  let tree79 : CertifiedTree := certificateChild true tree77
  let tree80 : CertifiedTree := certificateChild true tree49
  let tree81 : CertifiedTree := certificateChild false tree80
  let tree82 : CertifiedTree := certificateChild false tree81
  let tree83 : CertifiedTree := certificateChild false tree82
  let tree84 : CertifiedTree := certificatePair tree79 tree83
  let tree85 : CertifiedTree := certificatePair tree78 tree84
  let tree86 : CertifiedTree := certificateChild true tree82
  let tree87 : CertifiedTree := certificateChild true tree81
  let tree88 : CertifiedTree := certificateChild false tree87
  let tree89 : CertifiedTree := certificatePair tree86 tree88
  let tree90 : CertifiedTree := certificateChild true tree87
  let tree91 : CertifiedTree := certificatePair tree89 tree90
  let tree92 : CertifiedTree := certificatePair tree85 tree91
  let tree93 : CertifiedTree := certificatePair tree76 tree92
  let tree94 : CertifiedTree := certificateChild true tree80
  let tree95 : CertifiedTree := certificateChild false tree94
  let tree96 : CertifiedTree := certificateChild true tree94
  let tree97 : CertifiedTree := certificateChild false tree96
  let tree98 : CertifiedTree := certificateChild true tree96
  let tree99 : CertifiedTree := certificateChild false tree98
  let tree100 : CertifiedTree := certificatePair tree97 tree99
  let tree101 : CertifiedTree := certificateChild true tree98
  let tree102 : CertifiedTree := ⟨certM5D9p5bW34, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w34⟩
  let tree103 : CertifiedTree := certificateChild false tree102
  let tree104 : CertifiedTree := certificateChild false tree103
  let tree105 : CertifiedTree := certificateChild false tree104
  let tree106 : CertifiedTree := certificateChild false tree105
  let tree107 : CertifiedTree := certificateChild false tree106
  let tree108 : CertifiedTree := certificatePair tree101 tree107
  let tree109 : CertifiedTree := certificatePair tree100 tree108
  let tree110 : CertifiedTree := certificatePair tree95 tree109
  let tree111 : CertifiedTree := certificateChild true tree106
  let tree112 : CertifiedTree := certificateChild false tree111
  let tree113 : CertifiedTree := certificateChild true tree111
  let tree114 : CertifiedTree := certificateChild true tree105
  let tree115 : CertifiedTree := certificateChild false tree114
  let tree116 : CertifiedTree := certificatePair tree113 tree115
  let tree117 : CertifiedTree := certificatePair tree112 tree116
  let tree118 : CertifiedTree := certificateChild true tree114
  let tree119 : CertifiedTree := certificateChild true tree104
  let tree120 : CertifiedTree := certificateChild false tree119
  let tree121 : CertifiedTree := certificateChild false tree120
  let tree122 : CertifiedTree := certificateChild true tree120
  let tree123 : CertifiedTree := certificateChild false tree122
  let tree124 : CertifiedTree := certificatePair tree121 tree123
  let tree125 : CertifiedTree := certificatePair tree118 tree124
  let tree126 : CertifiedTree := certificatePair tree117 tree125
  let tree127 : CertifiedTree := certificatePair tree110 tree126
  let tree128 : CertifiedTree := certificatePair tree93 tree127
  let tree129 : CertifiedTree := certificatePair tree58 tree128
  let tree130 : CertifiedTree := certificateChild true tree122
  let tree131 : CertifiedTree := certificateChild true tree119
  let tree132 : CertifiedTree := certificateChild false tree131
  let tree133 : CertifiedTree := certificateChild true tree131
  let tree134 : CertifiedTree := certificateChild false tree133
  let tree135 : CertifiedTree := certificatePair tree132 tree134
  let tree136 : CertifiedTree := certificatePair tree130 tree135
  let tree137 : CertifiedTree := certificateChild true tree133
  let tree138 : CertifiedTree := certificateChild true tree103
  let tree139 : CertifiedTree := certificateChild false tree138
  let tree140 : CertifiedTree := certificateChild false tree139
  let tree141 : CertifiedTree := certificateChild false tree140
  let tree142 : CertifiedTree := certificatePair tree137 tree141
  let tree143 : CertifiedTree := certificateChild true tree140
  let tree144 : CertifiedTree := certificatePair tree142 tree143
  let tree145 : CertifiedTree := certificatePair tree136 tree144
  let tree146 : CertifiedTree := certificateChild true tree139
  let tree147 : CertifiedTree := certificateChild true tree138
  let tree148 : CertifiedTree := certificateChild false tree147
  let tree149 : CertifiedTree := certificateChild false tree148
  let tree150 : CertifiedTree := certificateChild true tree148
  let tree151 : CertifiedTree := certificateChild false tree150
  let tree152 : CertifiedTree := certificatePair tree149 tree151
  let tree153 : CertifiedTree := certificateChild true tree150
  let tree154 : CertifiedTree := certificateChild true tree147
  let tree155 : CertifiedTree := certificateChild false tree154
  let tree156 : CertifiedTree := certificatePair tree153 tree155
  let tree157 : CertifiedTree := certificatePair tree152 tree156
  let tree158 : CertifiedTree := certificatePair tree146 tree157
  let tree159 : CertifiedTree := certificatePair tree145 tree158
  let tree160 : CertifiedTree := certificateChild true tree154
  let tree161 : CertifiedTree := certificateChild false tree160
  let tree162 : CertifiedTree := certificateChild true tree160
  let tree163 : CertifiedTree := certificateChild true tree102
  let tree164 : CertifiedTree := certificateChild false tree163
  let tree165 : CertifiedTree := certificateChild false tree164
  let tree166 : CertifiedTree := certificateChild false tree165
  let tree167 : CertifiedTree := certificateChild false tree166
  let tree168 : CertifiedTree := certificatePair tree162 tree167
  let tree169 : CertifiedTree := certificatePair tree161 tree168
  let tree170 : CertifiedTree := certificateChild true tree166
  let tree171 : CertifiedTree := certificateChild true tree165
  let tree172 : CertifiedTree := certificateChild false tree171
  let tree173 : CertifiedTree := certificateChild true tree171
  let tree174 : CertifiedTree := certificateChild false tree173
  let tree175 : CertifiedTree := certificatePair tree172 tree174
  let tree176 : CertifiedTree := certificatePair tree170 tree175
  let tree177 : CertifiedTree := certificatePair tree169 tree176
  let tree178 : CertifiedTree := certificateChild true tree173
  let tree179 : CertifiedTree := certificateChild true tree164
  let tree180 : CertifiedTree := certificateChild false tree179
  let tree181 : CertifiedTree := certificateChild false tree180
  let tree182 : CertifiedTree := certificateChild true tree180
  let tree183 : CertifiedTree := certificateChild false tree182
  let tree184 : CertifiedTree := certificatePair tree181 tree183
  let tree185 : CertifiedTree := certificatePair tree178 tree184
  let tree186 : CertifiedTree := certificateChild true tree182
  let tree187 : CertifiedTree := certificateChild true tree179
  let tree188 : CertifiedTree := certificateChild false tree187
  let tree189 : CertifiedTree := certificatePair tree186 tree188
  let tree190 : CertifiedTree := certificateChild true tree187
  let tree191 : CertifiedTree := certificatePair tree189 tree190
  let tree192 : CertifiedTree := certificatePair tree185 tree191
  let tree193 : CertifiedTree := certificatePair tree177 tree192
  let tree194 : CertifiedTree := certificatePair tree159 tree193
  let tree195 : CertifiedTree := certificateChild true tree163
  let tree196 : CertifiedTree := certificateChild false tree195
  let tree197 : CertifiedTree := certificateChild false tree196
  let tree198 : CertifiedTree := certificateChild true tree196
  let tree199 : CertifiedTree := certificateChild false tree198
  let tree200 : CertifiedTree := certificateChild true tree198
  let tree201 : CertifiedTree := certificateChild false tree200
  let tree202 : CertifiedTree := certificatePair tree199 tree201
  let tree203 : CertifiedTree := certificateChild true tree200
  let tree204 : CertifiedTree := certificateChild true tree195
  let tree205 : CertifiedTree := certificateChild false tree204
  let tree206 : CertifiedTree := certificateChild false tree205
  let tree207 : CertifiedTree := certificatePair tree203 tree206
  let tree208 : CertifiedTree := certificatePair tree202 tree207
  let tree209 : CertifiedTree := certificatePair tree197 tree208
  let tree210 : CertifiedTree := certificateChild true tree205
  let tree211 : CertifiedTree := certificateChild false tree210
  let tree212 : CertifiedTree := certificateChild true tree210
  let tree213 : CertifiedTree := certificateChild true tree204
  let tree214 : CertifiedTree := certificateChild false tree213
  let tree215 : CertifiedTree := certificateChild false tree214
  let tree216 : CertifiedTree := certificatePair tree212 tree215
  let tree217 : CertifiedTree := certificatePair tree211 tree216
  let tree218 : CertifiedTree := certificateChild true tree214
  let tree219 : CertifiedTree := certificateChild true tree213
  let tree220 : CertifiedTree := certificateChild false tree219
  let tree221 : CertifiedTree := certificatePair tree218 tree220
  let tree222 : CertifiedTree := certificateChild true tree219
  let tree223 : CertifiedTree := ⟨certM5D9p5bW35, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w35⟩
  let tree224 : CertifiedTree := certificateChild false tree223
  let tree225 : CertifiedTree := certificateChild false tree224
  let tree226 : CertifiedTree := certificateChild false tree225
  let tree227 : CertifiedTree := certificateChild false tree226
  let tree228 : CertifiedTree := certificateChild false tree227
  let tree229 : CertifiedTree := certificatePair tree222 tree228
  let tree230 : CertifiedTree := certificatePair tree221 tree229
  let tree231 : CertifiedTree := certificatePair tree217 tree230
  let tree232 : CertifiedTree := certificatePair tree209 tree231
  let tree233 : CertifiedTree := certificateChild true tree227
  let tree234 : CertifiedTree := certificateChild false tree233
  let tree235 : CertifiedTree := certificateChild true tree233
  let tree236 : CertifiedTree := certificateChild true tree226
  let tree237 : CertifiedTree := certificateChild false tree236
  let tree238 : CertifiedTree := certificateChild false tree237
  let tree239 : CertifiedTree := certificatePair tree235 tree238
  let tree240 : CertifiedTree := certificatePair tree234 tree239
  let tree241 : CertifiedTree := certificateChild true tree237
  let tree242 : CertifiedTree := certificateChild true tree236
  let tree243 : CertifiedTree := certificateChild false tree242
  let tree244 : CertifiedTree := certificatePair tree241 tree243
  let tree245 : CertifiedTree := certificateChild true tree242
  let tree246 : CertifiedTree := certificateChild true tree225
  let tree247 : CertifiedTree := certificateChild false tree246
  let tree248 : CertifiedTree := certificateChild false tree247
  let tree249 : CertifiedTree := certificateChild false tree248
  let tree250 : CertifiedTree := certificatePair tree245 tree249
  let tree251 : CertifiedTree := certificatePair tree244 tree250
  let tree252 : CertifiedTree := certificatePair tree240 tree251
  let tree253 : CertifiedTree := certificateChild true tree248
  let tree254 : CertifiedTree := certificateChild true tree247
  let tree255 : CertifiedTree := certificatePair tree253 tree254
  let tree256 : CertifiedTree := certificateChild true tree246
  let tree257 : CertifiedTree := certificatePair tree255 tree256
  let tree258 : CertifiedTree := certificatePair tree252 tree257
  let tree259 : CertifiedTree := certificatePair tree232 tree258
  let tree260 : CertifiedTree := certificatePair tree194 tree259
  let tree261 : CertifiedTree := certificatePair tree129 tree260
  have htree : certM5D9p5W12 = tree261.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree261.2

end PinwheelDensity.ExactRange.Cover
