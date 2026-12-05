-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3_w18
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:35:46.260222+00:00
-- url     : https://prove2.me/submissions/3268b649-2808-4f07-8798-c525888d9b62

import Theorems.hex_0e.hex_3a.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I3b_w36
import Theorems.hex_ef.hex_81.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I3b_w37
import Theorems.hex_f8.hex_3e.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I3b_w38
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_0f.hex_db.Def_PinwheelDensity_ExactRange_Cert_m4F9I3_w18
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
    btOK certM4F9I3W18 = true := by
  let tree0 : CertifiedTree := ⟨certM4F9I3bW36, _root_.PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w36⟩
  let tree1 : CertifiedTree := certificateChild false tree0
  let tree2 : CertifiedTree := certificateChild false tree1
  let tree3 : CertifiedTree := certificateChild true tree2
  let tree4 : CertifiedTree := certificateChild false tree3
  let tree5 : CertifiedTree := certificateChild true tree4
  let tree6 : CertifiedTree := certificateChild true tree5
  let tree7 : CertifiedTree := certificateChild true tree3
  let tree8 : CertifiedTree := certificateChild false tree7
  let tree9 : CertifiedTree := certificatePair tree6 tree8
  let tree10 : CertifiedTree := certificateChild true tree7
  let tree11 : CertifiedTree := certificateChild true tree1
  let tree12 : CertifiedTree := certificateChild false tree11
  let tree13 : CertifiedTree := certificateChild false tree12
  let tree14 : CertifiedTree := certificateChild false tree13
  let tree15 : CertifiedTree := certificateChild true tree13
  let tree16 : CertifiedTree := certificateChild false tree15
  let tree17 : CertifiedTree := certificatePair tree14 tree16
  let tree18 : CertifiedTree := certificatePair tree10 tree17
  let tree19 : CertifiedTree := certificatePair tree9 tree18
  let tree20 : CertifiedTree := certificateChild true tree15
  let tree21 : CertifiedTree := certificateChild true tree12
  let tree22 : CertifiedTree := certificateChild false tree21
  let tree23 : CertifiedTree := certificatePair tree20 tree22
  let tree24 : CertifiedTree := certificateChild true tree21
  let tree25 : CertifiedTree := certificateChild true tree11
  let tree26 : CertifiedTree := certificateChild false tree25
  let tree27 : CertifiedTree := certificateChild false tree26
  let tree28 : CertifiedTree := certificateChild true tree26
  let tree29 : CertifiedTree := certificateChild false tree28
  let tree30 : CertifiedTree := certificatePair tree27 tree29
  let tree31 : CertifiedTree := certificatePair tree24 tree30
  let tree32 : CertifiedTree := certificatePair tree23 tree31
  let tree33 : CertifiedTree := certificatePair tree19 tree32
  let tree34 : CertifiedTree := certificateChild true tree28
  let tree35 : CertifiedTree := certificateChild true tree25
  let tree36 : CertifiedTree := certificateChild false tree35
  let tree37 : CertifiedTree := certificatePair tree34 tree36
  let tree38 : CertifiedTree := certificateChild true tree35
  let tree39 : CertifiedTree := certificateChild true tree0
  let tree40 : CertifiedTree := certificateChild false tree39
  let tree41 : CertifiedTree := certificateChild false tree40
  let tree42 : CertifiedTree := certificateChild false tree41
  let tree43 : CertifiedTree := certificateChild false tree42
  let tree44 : CertifiedTree := certificateChild true tree42
  let tree45 : CertifiedTree := certificateChild false tree44
  let tree46 : CertifiedTree := certificatePair tree43 tree45
  let tree47 : CertifiedTree := certificatePair tree38 tree46
  let tree48 : CertifiedTree := certificatePair tree37 tree47
  let tree49 : CertifiedTree := certificateChild true tree44
  let tree50 : CertifiedTree := certificateChild true tree41
  let tree51 : CertifiedTree := certificateChild false tree50
  let tree52 : CertifiedTree := certificateChild false tree51
  let tree53 : CertifiedTree := certificatePair tree49 tree52
  let tree54 : CertifiedTree := certificateChild true tree51
  let tree55 : CertifiedTree := certificateChild true tree50
  let tree56 : CertifiedTree := certificateChild false tree55
  let tree57 : CertifiedTree := certificatePair tree54 tree56
  let tree58 : CertifiedTree := certificatePair tree53 tree57
  let tree59 : CertifiedTree := certificateChild true tree55
  let tree60 : CertifiedTree := certificateChild true tree40
  let tree61 : CertifiedTree := certificateChild false tree60
  let tree62 : CertifiedTree := certificateChild false tree61
  let tree63 : CertifiedTree := certificatePair tree59 tree62
  let tree64 : CertifiedTree := certificateChild true tree61
  let tree65 : CertifiedTree := certificatePair tree63 tree64
  let tree66 : CertifiedTree := certificatePair tree58 tree65
  let tree67 : CertifiedTree := certificatePair tree48 tree66
  let tree68 : CertifiedTree := certificatePair tree33 tree67
  let tree69 : CertifiedTree := certificateChild true tree60
  let tree70 : CertifiedTree := certificateChild false tree69
  let tree71 : CertifiedTree := certificateChild false tree70
  let tree72 : CertifiedTree := certificateChild true tree70
  let tree73 : CertifiedTree := certificateChild true tree69
  let tree74 : CertifiedTree := certificateChild false tree73
  let tree75 : CertifiedTree := certificatePair tree72 tree74
  let tree76 : CertifiedTree := certificatePair tree71 tree75
  let tree77 : CertifiedTree := certificateChild true tree73
  let tree78 : CertifiedTree := certificateChild true tree39
  let tree79 : CertifiedTree := certificateChild false tree78
  let tree80 : CertifiedTree := certificateChild false tree79
  let tree81 : CertifiedTree := certificateChild false tree80
  let tree82 : CertifiedTree := certificatePair tree77 tree81
  let tree83 : CertifiedTree := certificateChild true tree80
  let tree84 : CertifiedTree := certificatePair tree82 tree83
  let tree85 : CertifiedTree := certificatePair tree76 tree84
  let tree86 : CertifiedTree := certificateChild true tree79
  let tree87 : CertifiedTree := certificateChild true tree78
  let tree88 : CertifiedTree := certificateChild false tree87
  let tree89 : CertifiedTree := certificateChild false tree88
  let tree90 : CertifiedTree := certificateChild true tree88
  let tree91 : CertifiedTree := certificateChild false tree90
  let tree92 : CertifiedTree := certificatePair tree89 tree91
  let tree93 : CertifiedTree := certificateChild true tree90
  let tree94 : CertifiedTree := certificateChild true tree87
  let tree95 : CertifiedTree := certificateChild false tree94
  let tree96 : CertifiedTree := certificateChild false tree95
  let tree97 : CertifiedTree := certificatePair tree93 tree96
  let tree98 : CertifiedTree := certificatePair tree92 tree97
  let tree99 : CertifiedTree := certificatePair tree86 tree98
  let tree100 : CertifiedTree := certificatePair tree85 tree99
  let tree101 : CertifiedTree := certificateChild true tree95
  let tree102 : CertifiedTree := certificateChild true tree94
  let tree103 : CertifiedTree := certificatePair tree101 tree102
  let tree104 : CertifiedTree := ⟨certM4F9I3bW37, _root_.PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w37⟩
  let tree105 : CertifiedTree := certificateChild false tree104
  let tree106 : CertifiedTree := certificateChild false tree105
  let tree107 : CertifiedTree := certificateChild false tree106
  let tree108 : CertifiedTree := certificateChild false tree107
  let tree109 : CertifiedTree := certificateChild false tree108
  let tree110 : CertifiedTree := certificateChild true tree108
  let tree111 : CertifiedTree := certificateChild false tree110
  let tree112 : CertifiedTree := certificatePair tree109 tree111
  let tree113 : CertifiedTree := certificateChild true tree110
  let tree114 : CertifiedTree := certificateChild true tree107
  let tree115 : CertifiedTree := certificateChild false tree114
  let tree116 : CertifiedTree := certificateChild false tree115
  let tree117 : CertifiedTree := certificatePair tree113 tree116
  let tree118 : CertifiedTree := certificatePair tree112 tree117
  let tree119 : CertifiedTree := certificatePair tree103 tree118
  let tree120 : CertifiedTree := certificateChild true tree115
  let tree121 : CertifiedTree := certificateChild true tree114
  let tree122 : CertifiedTree := certificateChild false tree121
  let tree123 : CertifiedTree := certificatePair tree120 tree122
  let tree124 : CertifiedTree := certificateChild true tree121
  let tree125 : CertifiedTree := certificateChild true tree106
  let tree126 : CertifiedTree := certificateChild false tree125
  let tree127 : CertifiedTree := certificateChild false tree126
  let tree128 : CertifiedTree := certificatePair tree124 tree127
  let tree129 : CertifiedTree := certificatePair tree123 tree128
  let tree130 : CertifiedTree := certificateChild true tree126
  let tree131 : CertifiedTree := certificateChild true tree125
  let tree132 : CertifiedTree := certificateChild false tree131
  let tree133 : CertifiedTree := certificatePair tree130 tree132
  let tree134 : CertifiedTree := certificatePair tree129 tree133
  let tree135 : CertifiedTree := certificatePair tree119 tree134
  let tree136 : CertifiedTree := certificatePair tree100 tree135
  let tree137 : CertifiedTree := certificatePair tree68 tree136
  let tree138 : CertifiedTree := certificateChild true tree131
  let tree139 : CertifiedTree := certificateChild false tree138
  let tree140 : CertifiedTree := certificateChild true tree138
  let tree141 : CertifiedTree := certificateChild true tree105
  let tree142 : CertifiedTree := certificateChild false tree141
  let tree143 : CertifiedTree := certificateChild false tree142
  let tree144 : CertifiedTree := certificateChild false tree143
  let tree145 : CertifiedTree := certificatePair tree140 tree144
  let tree146 : CertifiedTree := certificatePair tree139 tree145
  let tree147 : CertifiedTree := certificateChild true tree143
  let tree148 : CertifiedTree := certificateChild true tree142
  let tree149 : CertifiedTree := certificateChild false tree148
  let tree150 : CertifiedTree := certificatePair tree147 tree149
  let tree151 : CertifiedTree := certificatePair tree146 tree150
  let tree152 : CertifiedTree := certificateChild true tree148
  let tree153 : CertifiedTree := certificateChild false tree152
  let tree154 : CertifiedTree := certificateChild true tree152
  let tree155 : CertifiedTree := certificateChild true tree141
  let tree156 : CertifiedTree := certificateChild false tree155
  let tree157 : CertifiedTree := certificateChild false tree156
  let tree158 : CertifiedTree := certificateChild false tree157
  let tree159 : CertifiedTree := certificatePair tree154 tree158
  let tree160 : CertifiedTree := certificatePair tree153 tree159
  let tree161 : CertifiedTree := certificateChild true tree157
  let tree162 : CertifiedTree := certificateChild true tree156
  let tree163 : CertifiedTree := certificateChild false tree162
  let tree164 : CertifiedTree := certificatePair tree161 tree163
  let tree165 : CertifiedTree := certificateChild true tree162
  let tree166 : CertifiedTree := certificateChild true tree155
  let tree167 : CertifiedTree := certificateChild false tree166
  let tree168 : CertifiedTree := certificateChild false tree167
  let tree169 : CertifiedTree := certificatePair tree165 tree168
  let tree170 : CertifiedTree := certificatePair tree164 tree169
  let tree171 : CertifiedTree := certificatePair tree160 tree170
  let tree172 : CertifiedTree := certificatePair tree151 tree171
  let tree173 : CertifiedTree := certificateChild true tree167
  let tree174 : CertifiedTree := certificateChild true tree166
  let tree175 : CertifiedTree := certificatePair tree173 tree174
  let tree176 : CertifiedTree := certificateChild true tree104
  let tree177 : CertifiedTree := certificateChild false tree176
  let tree178 : CertifiedTree := certificateChild false tree177
  let tree179 : CertifiedTree := certificateChild false tree178
  let tree180 : CertifiedTree := certificateChild false tree179
  let tree181 : CertifiedTree := certificateChild true tree179
  let tree182 : CertifiedTree := certificateChild false tree181
  let tree183 : CertifiedTree := certificatePair tree180 tree182
  let tree184 : CertifiedTree := certificateChild true tree181
  let tree185 : CertifiedTree := certificateChild true tree178
  let tree186 : CertifiedTree := certificateChild false tree185
  let tree187 : CertifiedTree := certificateChild false tree186
  let tree188 : CertifiedTree := certificatePair tree184 tree187
  let tree189 : CertifiedTree := certificatePair tree183 tree188
  let tree190 : CertifiedTree := certificatePair tree175 tree189
  let tree191 : CertifiedTree := certificateChild true tree186
  let tree192 : CertifiedTree := certificateChild true tree185
  let tree193 : CertifiedTree := certificateChild false tree192
  let tree194 : CertifiedTree := certificatePair tree191 tree193
  let tree195 : CertifiedTree := certificateChild true tree192
  let tree196 : CertifiedTree := certificateChild true tree177
  let tree197 : CertifiedTree := certificateChild false tree196
  let tree198 : CertifiedTree := certificateChild false tree197
  let tree199 : CertifiedTree := certificatePair tree195 tree198
  let tree200 : CertifiedTree := certificatePair tree194 tree199
  let tree201 : CertifiedTree := certificateChild true tree197
  let tree202 : CertifiedTree := certificateChild true tree196
  let tree203 : CertifiedTree := certificateChild false tree202
  let tree204 : CertifiedTree := certificatePair tree201 tree203
  let tree205 : CertifiedTree := certificatePair tree200 tree204
  let tree206 : CertifiedTree := certificatePair tree190 tree205
  let tree207 : CertifiedTree := certificatePair tree172 tree206
  let tree208 : CertifiedTree := certificateChild true tree202
  let tree209 : CertifiedTree := certificateChild false tree208
  let tree210 : CertifiedTree := certificateChild true tree208
  let tree211 : CertifiedTree := certificateChild true tree176
  let tree212 : CertifiedTree := certificateChild false tree211
  let tree213 : CertifiedTree := certificateChild false tree212
  let tree214 : CertifiedTree := certificateChild false tree213
  let tree215 : CertifiedTree := certificatePair tree210 tree214
  let tree216 : CertifiedTree := certificatePair tree209 tree215
  let tree217 : CertifiedTree := certificateChild true tree213
  let tree218 : CertifiedTree := certificateChild true tree212
  let tree219 : CertifiedTree := certificateChild false tree218
  let tree220 : CertifiedTree := certificatePair tree217 tree219
  let tree221 : CertifiedTree := certificatePair tree216 tree220
  let tree222 : CertifiedTree := certificateChild true tree218
  let tree223 : CertifiedTree := certificateChild true tree211
  let tree224 : CertifiedTree := certificateChild false tree223
  let tree225 : CertifiedTree := certificateChild false tree224
  let tree226 : CertifiedTree := certificatePair tree222 tree225
  let tree227 : CertifiedTree := certificateChild true tree224
  let tree228 : CertifiedTree := certificateChild true tree223
  let tree229 : CertifiedTree := certificateChild false tree228
  let tree230 : CertifiedTree := certificatePair tree227 tree229
  let tree231 : CertifiedTree := certificatePair tree226 tree230
  let tree232 : CertifiedTree := certificatePair tree221 tree231
  let tree233 : CertifiedTree := certificateChild true tree228
  let tree234 : CertifiedTree := certificateChild false tree233
  let tree235 : CertifiedTree := certificateChild true tree233
  let tree236 : CertifiedTree := ⟨certM4F9I3bW38, _root_.PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w38⟩
  let tree237 : CertifiedTree := certificateChild false tree236
  let tree238 : CertifiedTree := certificateChild false tree237
  let tree239 : CertifiedTree := certificateChild false tree238
  let tree240 : CertifiedTree := certificateChild false tree239
  let tree241 : CertifiedTree := certificateChild false tree240
  let tree242 : CertifiedTree := certificatePair tree235 tree241
  let tree243 : CertifiedTree := certificatePair tree234 tree242
  let tree244 : CertifiedTree := certificateChild true tree240
  let tree245 : CertifiedTree := certificateChild true tree239
  let tree246 : CertifiedTree := certificateChild false tree245
  let tree247 : CertifiedTree := certificatePair tree244 tree246
  let tree248 : CertifiedTree := certificatePair tree243 tree247
  let tree249 : CertifiedTree := certificateChild true tree245
  let tree250 : CertifiedTree := certificateChild true tree238
  let tree251 : CertifiedTree := certificateChild false tree250
  let tree252 : CertifiedTree := certificateChild false tree251
  let tree253 : CertifiedTree := certificatePair tree249 tree252
  let tree254 : CertifiedTree := certificateChild true tree251
  let tree255 : CertifiedTree := certificateChild true tree250
  let tree256 : CertifiedTree := certificateChild false tree255
  let tree257 : CertifiedTree := certificatePair tree254 tree256
  let tree258 : CertifiedTree := certificatePair tree253 tree257
  let tree259 : CertifiedTree := certificatePair tree248 tree258
  let tree260 : CertifiedTree := certificatePair tree232 tree259
  let tree261 : CertifiedTree := certificatePair tree207 tree260
  let tree262 : CertifiedTree := certificatePair tree137 tree261
  have htree : certM4F9I3W18 = tree262.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree262.2

end PinwheelDensity.ExactRange.Cover
